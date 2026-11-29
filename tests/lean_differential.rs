//! Differential test against the Lean model in `lean/`.
//!
//! The theorems in `lean/Cedarwood` are about an executable model of the trie, not about this
//! crate's code. This test ties the two together. It replays deterministic pseudo-random operation
//! traces through the real [`Cedar`] and through `cedar-model` (the Lean model compiled to a native
//! executable) and requires the two to agree, line by line, on
//!
//! * the result of every mutation and query, including iteration order, and
//! * after every mutation, the entry count and a 64-bit FNV-1a digest of the complete v1
//!   serialization: every node, node-info, block, reject value, list head and size field.
//!
//! At the end of each trace the complete serializations must also be byte-identical, so a single
//! diverging allocator decision, sibling link or free-list pointer fails the test.
//!
//! Build the model first:
//!
//! ```text
//! (cd lean && lake build)
//! cargo test --release --test lean_differential
//! cargo test --release --test lean_differential --features reduced-trie
//! ```
//!
//! Without the executable the test is skipped (it passes with a notice), unless
//! `CEDARWOOD_REQUIRE_LEAN_MODEL=1` is set. `CEDARWOOD_LEAN_MODEL` may point to the executable.
#![cfg(feature = "std")]

use cedarwood::{Cedar, CedarError, MAX_VALUE};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn model_path() -> Option<PathBuf> {
    // Miri can neither inspect the file system under isolation nor spawn the model.
    if cfg!(miri) {
        eprintln!("SKIPPED: the differential test does not run under Miri");
        return None;
    }
    let path = match std::env::var_os("CEDARWOOD_LEAN_MODEL") {
        Some(path) => PathBuf::from(path),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/.lake/build/bin/cedar-model"),
    };
    if path.is_file() {
        return Some(path);
    }
    if std::env::var_os("CEDARWOOD_REQUIRE_LEAN_MODEL").is_some() {
        panic!("Lean model executable not found at {}", path.display());
    }
    eprintln!(
        "SKIPPED: Lean model executable not found at {} (run `lake build` in lean/)",
        path.display()
    );
    None
}

/// SplitMix64: a small deterministic generator, so traces do not depend on `rand` versions.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, numerator: u64, denominator: u64) -> bool {
        self.below(denominator) < numerator
    }
}

fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |acc, byte| {
        (acc ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn serialize(cedar: &Cedar) -> Vec<u8> {
    let mut bytes = Vec::new();
    cedar.save_to_writer(&mut bytes).unwrap();
    bytes
}

fn status(cedar: &Cedar) -> String {
    format!("{} {}", cedar.len(), fnv1a(&serialize(cedar)))
}

fn hex(key: &[u8]) -> String {
    if key.is_empty() {
        return "-".to_owned();
    }
    key.iter().fold(String::with_capacity(key.len() * 2), |mut out, byte| {
        write!(out, "{byte:02x}").unwrap();
        out
    })
}

fn show_error(error: &CedarError) -> String {
    match error {
        CedarError::EmptyKey => "empty".to_owned(),
        CedarError::NulByte { position } => format!("nul:{position}"),
        CedarError::InvalidValue { value } => format!("value:{value}"),
        CedarError::DuplicateKey { index } => format!("duplicate:{index}"),
        CedarError::KeysNotSorted { index } => format!("unsorted:{index}"),
        other => panic!("unexpected error {other:?}"),
    }
}

fn show_pairs(pairs: &[(i32, usize)]) -> String {
    if pairs.is_empty() {
        return "-".to_owned();
    }
    pairs
        .iter()
        .map(|(value, n)| format!("{value}:{n}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// What a group of traces covered.
#[derive(Default)]
struct Stats {
    traces: usize,
    operations: usize,
    lines: usize,
    max_node_capacity: usize,
}

impl Stats {
    fn add(&mut self, (operations, lines, capacity): (usize, usize, usize)) {
        self.traces += 1;
        self.operations += operations;
        self.lines += lines;
        self.max_node_capacity = self.max_node_capacity.max(capacity);
    }

    fn report(&self, what: &str) {
        eprintln!(
            "{what}: {} traces, {} operations, {} output lines identical, node capacity up to {}",
            self.traces, self.operations, self.lines, self.max_node_capacity
        );
    }
}

/// One trace: the text given to the model, and the output the Rust implementation produced.
struct Trace {
    text: String,
    expected: String,
    cedar: Cedar,
}

impl Trace {
    fn new(ordered: bool, max_trial: i32) -> Self {
        let cedar = Cedar::builder().ordered(ordered).max_trial(max_trial).unwrap().build();
        let layout = serialize(&cedar)[13];
        Self {
            text: format!("cedar {layout} {} {max_trial}\n", u8::from(ordered)),
            expected: String::new(),
            cedar,
        }
    }

    fn sorted(&mut self, ordered: bool, max_trial: i32, entries: &[(Vec<u8>, i32)]) {
        writeln!(self.text, "sorted {}", entries.len()).unwrap();
        for (key, value) in entries {
            writeln!(self.text, "{} {value}", hex(key)).unwrap();
        }
        let borrowed: Vec<_> = entries.iter().map(|(key, value)| (key.as_slice(), *value)).collect();
        let builder = Cedar::builder().ordered(ordered).max_trial(max_trial).unwrap();
        match builder.from_sorted_bytes(&borrowed) {
            Ok(cedar) => {
                self.cedar = cedar;
                writeln!(self.expected, "ok {}", status(&self.cedar)).unwrap();
            }
            Err(error) => writeln!(self.expected, "err {}", show_error(&error)).unwrap(),
        }
    }

    fn update(&mut self, key: &[u8], value: i32) {
        writeln!(self.text, "u {} {value}", hex(key)).unwrap();
        match self.cedar.update_bytes(key, value) {
            Ok(()) => writeln!(self.expected, "ok {}", status(&self.cedar)).unwrap(),
            Err(error) => writeln!(self.expected, "err {}", show_error(&error)).unwrap(),
        }
    }

    fn erase(&mut self, key: &[u8]) {
        writeln!(self.text, "e {}", hex(key)).unwrap();
        let removed = self.cedar.erase_bytes(key);
        writeln!(self.expected, "{} {}", u8::from(removed), status(&self.cedar)).unwrap();
    }

    fn exact(&mut self, key: &[u8]) {
        writeln!(self.text, "x {}", hex(key)).unwrap();
        match self.cedar.exact_match_search_bytes(key) {
            Some((value, length)) => writeln!(self.expected, "{value}:{length}").unwrap(),
            None => writeln!(self.expected, "-").unwrap(),
        }
    }

    fn prefix(&mut self, key: &[u8]) {
        writeln!(self.text, "p {}", hex(key)).unwrap();
        let result = show_pairs(&self.cedar.common_prefix_search_bytes(key));
        writeln!(self.expected, "{result}").unwrap();
    }

    fn predict(&mut self, key: &[u8]) {
        writeln!(self.text, "r {}", hex(key)).unwrap();
        let result = show_pairs(&self.cedar.common_prefix_predict_bytes(key));
        writeln!(self.expected, "{result}").unwrap();
    }

    fn entries(&mut self) {
        writeln!(self.text, "n").unwrap();
        let entries: Vec<_> = self
            .cedar
            .entries()
            .map(|(key, value)| format!("{}:{value}", hex(&key)))
            .collect();
        if entries.is_empty() {
            writeln!(self.expected, "-").unwrap();
        } else {
            writeln!(self.expected, "{}", entries.join(",")).unwrap();
        }
    }

    /// Runs the model on the trace and compares its output with the Rust output. Returns the
    /// number of operations, the number of compared output lines and the final node capacity.
    fn check(mut self, model: &Path, name: &str) -> (usize, usize, usize) {
        writeln!(self.expected, "final {}", hex(&serialize(&self.cedar))).unwrap();
        let path = std::env::temp_dir().join(format!("cedarwood-lean-{}-{name}.trace", std::process::id()));
        std::fs::write(&path, &self.text).unwrap();
        let output = Command::new(model)
            .arg(&path)
            .output()
            .expect("failed to run the Lean model");
        std::fs::remove_file(&path).unwrap();
        assert!(
            output.status.success(),
            "{name}: model failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let actual = String::from_utf8(output.stdout).unwrap();
        let operations: Vec<_> = self.text.lines().skip(1).filter(|line| !line.is_empty()).collect();
        let mut operation = 0;
        for (index, (expected, actual)) in self.expected.lines().zip(actual.lines()).enumerate() {
            // `sorted <n>` consumes n entry lines of the trace.
            let op = operations.get(operation).copied().unwrap_or("final");
            assert_eq!(expected, actual, "{name}: line {index} diverges at operation `{op}`");
            operation += 1;
            if let Some(n) = op.strip_prefix("sorted ") {
                operation += n.parse::<usize>().unwrap();
            }
        }
        assert_eq!(
            self.expected.lines().count(),
            actual.lines().count(),
            "{name}: different number of output lines"
        );
        let lines = self.expected.lines().count();
        // Every output line but the final dump answers one operation.
        (lines - 1, lines, self.cedar.node_capacity())
    }
}

/// How keys are drawn in one trace.
#[derive(Clone, Copy)]
enum Keys {
    /// Short keys over a four-letter alphabet: shared prefixes, prefix keys, frequent repeats.
    Small,
    /// Keys over all nonzero bytes: wide sibling sets, a full root block, many relocations.
    Wide,
    /// Long keys sharing long prefixes: deep chains, deep erase cascades.
    Deep,
    /// Two-byte keys under a few parents: dense sibling sets that force `find_places` and
    /// conflicts between large sets.
    Dense,
}

fn random_key(rng: &mut Rng, keys: Keys) -> Vec<u8> {
    match keys {
        Keys::Small => {
            let length = 1 + rng.below(6) as usize;
            (0..length).map(|_| b"abcd"[rng.below(4) as usize]).collect()
        }
        Keys::Wide => {
            let length = 1 + rng.below(4) as usize;
            (0..length).map(|_| 1 + rng.below(255) as u8).collect()
        }
        Keys::Deep => {
            let stem = b"cedarwood-double-array-trie";
            let length = rng.below(stem.len() as u64 + 1) as usize;
            let mut key = stem[..length].to_vec();
            for _ in 0..rng.below(4) {
                key.push(b"xyz"[rng.below(3) as usize]);
            }
            if key.is_empty() {
                key.push(b'c');
            }
            key
        }
        Keys::Dense => vec![1 + rng.below(3) as u8 * 85, 1 + rng.below(255) as u8],
    }
}

fn random_value(rng: &mut Rng) -> i32 {
    match rng.below(16) {
        0 => 0,
        1 => MAX_VALUE,
        2 => -1,
        3 if rng.chance(1, 4) => [i32::MIN, -2, MAX_VALUE + 1, i32::MAX][rng.below(4) as usize],
        _ => rng.below(1 << 20) as i32,
    }
}

/// A query key: usually one that may be stored, sometimes with a NUL byte, an extension or empty.
fn query_key(rng: &mut Rng, keys: Keys) -> Vec<u8> {
    let mut key = random_key(rng, keys);
    match rng.below(8) {
        0 => key.clear(),
        1 => key.truncate(1),
        2 => key.extend_from_slice(b"zz"),
        3 => key.insert(rng.below(key.len() as u64 + 1) as usize, 0),
        _ => {}
    }
    key
}

fn invalid_key(rng: &mut Rng) -> Vec<u8> {
    if rng.chance(1, 2) {
        Vec::new()
    } else {
        vec![b'a', 0, b'b']
    }
}

struct Shape {
    keys: Keys,
    ordered: bool,
    max_trial: i32,
    operations: usize,
    /// Percent of mutations that erase.
    erase_percent: u64,
    /// Start from `from_sorted_bytes` with this many random keys.
    sorted_start: usize,
}

fn make_trace(shape: &Shape, seed: u64) -> Trace {
    let mut rng = Rng(seed);
    let mut trace = Trace::new(shape.ordered, shape.max_trial);
    if shape.sorted_start > 0 {
        let mut entries: Vec<_> = (0..shape.sorted_start)
            .map(|_| (random_key(&mut rng, shape.keys), rng.below(1 << 16) as i32))
            .collect();
        entries.sort();
        entries.dedup_by(|a, b| a.0 == b.0);
        trace.sorted(shape.ordered, shape.max_trial, &entries);
    }
    let mut stored: Vec<Vec<u8>> = Vec::new();
    for step in 0..shape.operations {
        match rng.below(20) {
            0..=10 => {
                if rng.below(100) < shape.erase_percent {
                    let key = if !stored.is_empty() && rng.chance(3, 4) {
                        stored.swap_remove(rng.below(stored.len() as u64) as usize)
                    } else {
                        query_key(&mut rng, shape.keys)
                    };
                    trace.erase(&key);
                } else if rng.chance(1, 40) {
                    trace.update(&invalid_key(&mut rng), 1);
                } else {
                    let key = random_key(&mut rng, shape.keys);
                    trace.update(&key, random_value(&mut rng));
                    stored.push(key);
                }
            }
            11..=13 => trace.exact(&query_key(&mut rng, shape.keys)),
            14..=16 => trace.prefix(&query_key(&mut rng, shape.keys)),
            17..=18 => trace.predict(&query_key(&mut rng, shape.keys)),
            _ => {
                if step % 7 == 0 {
                    trace.entries();
                } else {
                    trace.predict(&[]);
                }
            }
        }
    }
    trace.entries();
    trace
}

fn shapes() -> Vec<Shape> {
    let mut shapes = Vec::new();
    for (keys, operations, erase_percent, sorted_start) in [
        (Keys::Small, 600, 30, 0),
        (Keys::Small, 600, 50, 40),
        (Keys::Wide, 1500, 20, 0),
        (Keys::Wide, 1200, 45, 300),
        (Keys::Deep, 500, 40, 0),
        (Keys::Deep, 500, 25, 30),
        (Keys::Dense, 1500, 25, 0),
        (Keys::Dense, 1200, 50, 200),
    ] {
        for (ordered, max_trial) in [(true, 1), (false, 1), (true, 3), (false, 2)] {
            shapes.push(Shape {
                keys,
                ordered,
                max_trial,
                operations,
                erase_percent,
                sorted_start,
            });
        }
    }
    shapes
}

#[test]
fn rust_and_lean_model_agree_on_random_traces() {
    let Some(model) = model_path() else { return };
    let mut stats = Stats::default();
    for (index, shape) in shapes().iter().enumerate() {
        for seed in 0..6 {
            let seed = 0x2026_1129_0000_0000 ^ ((index as u64) << 8) ^ seed;
            stats.add(make_trace(shape, seed).check(&model, &format!("shape{index}-seed{seed:x}")));
        }
    }
    stats.report("random traces");
}

/// A trie that grows to 64 Ki slots: repeated capacity doubling, hundreds of blocks moving between
/// the Open, Closed and Full lists, and `find_places` scans over long block lists. Two of the
/// traces erase most keys again, so blocks drain back from Full to Open.
#[test]
fn rust_and_lean_model_agree_on_a_large_trie() {
    let Some(model) = model_path() else { return };
    let mut stats = Stats::default();
    for (ordered, max_trial, erase_percent) in [(true, 1, 15), (false, 2, 15), (true, 3, 60), (false, 1, 60)] {
        let shape = Shape {
            keys: Keys::Wide,
            ordered,
            max_trial,
            operations: 2000,
            erase_percent,
            sorted_start: 12_000,
        };
        let seed = 0x2026_1129_1a26_0000 ^ u64::from(ordered) ^ (erase_percent << 4);
        let name = format!("large-{ordered}-{erase_percent}");
        stats.add(make_trace(&shape, seed).check(&model, &name));
    }
    stats.report("large trie");
}

/// Fills all 255 root labels, then erases and reinserts them: the block-zero accounting fixed in
/// 0.6.1, the Full/Closed/Open transitions of a full block and `find_places` over 255 siblings.
#[test]
fn rust_and_lean_model_agree_on_full_sibling_sets() {
    let Some(model) = model_path() else { return };
    let mut stats = Stats::default();
    for (ordered, max_trial) in [(true, 1), (false, 1), (true, 4)] {
        let mut trace = Trace::new(ordered, max_trial);
        for label in 1..=255_u8 {
            trace.update(&[label], i32::from(label));
            trace.update(&[b'a', label], i32::from(label) + 1000);
        }
        trace.entries();
        for label in (1..=255_u8).step_by(3) {
            trace.erase(&[label]);
            trace.erase(&[b'a', label]);
        }
        trace.predict(b"a");
        for label in (1..=255_u8).rev().step_by(2) {
            trace.update(&[label, label], 7);
            trace.update(&[label], MAX_VALUE);
        }
        for label in 1..=255_u8 {
            trace.erase(&[label]);
            trace.erase(&[label, label]);
            trace.erase(&[b'a', label]);
        }
        trace.update(&[255], 500);
        trace.entries();
        stats.add(trace.check(&model, &format!("full-{ordered}-{max_trial}")));
    }
    stats.report("full sibling sets");
}

/// Sorted construction errors and edge cases.
#[test]
fn rust_and_lean_model_agree_on_sorted_construction() {
    let Some(model) = model_path() else { return };
    let cases: Vec<Vec<(Vec<u8>, i32)>> = vec![
        vec![],
        vec![(b"a".to_vec(), 1), (b"a".to_vec(), 2)],
        vec![(b"b".to_vec(), 1), (b"a".to_vec(), 2)],
        vec![(Vec::new(), 1)],
        vec![(b"a\0".to_vec(), 1)],
        vec![(b"a".to_vec(), -1)],
        (1..=255_u8).map(|label| (vec![label], i32::from(label))).collect(),
        std::iter::once((vec![b'a'], 0))
            .chain((1..=255_u8).map(|label| (vec![b'a', label], i32::from(label))))
            .collect(),
    ];
    let mut stats = Stats::default();
    for (index, entries) in cases.iter().enumerate() {
        for ordered in [true, false] {
            let mut trace = Trace::new(ordered, 1);
            trace.sorted(ordered, 1, entries);
            trace.entries();
            trace.update(b"after", 9);
            trace.erase(b"a");
            trace.predict(&[]);
            stats.add(trace.check(&model, &format!("sorted{index}-{ordered}")));
        }
    }
    stats.report("sorted construction");
}
