# cedarwood

Efficiently-updatable double-array trie in Rust, ported from the C++ [cedar](http://www.tkl.iis.u-tokyo.ac.jp/~ynaga/cedar/) library by Naoki Yoshinaga.

[![CI](https://github.com/MnO2/cedarwood/actions/workflows/CI.yml/badge.svg)](https://github.com/MnO2/cedarwood/actions/workflows/CI.yml)
[![Crates.io](https://img.shields.io/crates/v/cedarwood.svg)](https://crates.io/crates/cedarwood)
[![docs.rs](https://docs.rs/cedarwood/badge.svg)](https://docs.rs/cedarwood/)

The minimum supported Rust version is 1.62.0. CI verifies that exact toolchain for every combination
of the `std` and `reduced-trie` features.

## Features

- **Fast lookups** -- double-array tries offer O(k) lookup time where k is the length of the key, with excellent cache locality compared to pointer-based tries.
- **Dynamic updates** -- keys can be inserted and deleted after the initial build, unlike many static trie implementations.
- **Common-prefix search** -- find all keys that are prefixes of a given query string, useful for tokenization and morphological analysis.
- **Predictive search** -- find all keys that share a given prefix, useful for autocomplete.
- **UTF-8 and byte keys** -- supports CJK characters, supplementary planes (SIP), combining characters, and non-UTF-8 bytes. Keys must be nonempty and cannot contain NUL (`0x00`).
- **Reduced-trie mode** -- optional `reduced-trie` feature flag stores leaf values more compactly, with the same public API and key/value limits.
- **Versioned persistence** -- save and fully validate mutable tries with a stable little-endian binary format.
- **`no_std + alloc` support** -- disable default features when stream/file persistence is not needed.
- **Verified model** -- a Lean 4 model of the trie with machine-checked proofs, tied to the Rust code by
  a differential test that compares complete internal states after every operation.

## Installation

Add it to your `Cargo.toml`:

```toml
[dependencies]
cedarwood = "0.6"
```

To enable the reduced-trie optimization:

```toml
[dependencies]
cedarwood = { version = "0.6", features = ["reduced-trie"] }
```

For `no_std + alloc` without persistence:

```toml
[dependencies]
cedarwood = { version = "0.6", default-features = false }
```

## Quick Start

```rust
use cedarwood::Cedar;

fn main() -> Result<(), cedarwood::CedarError> {
    let dict = vec![
        "a", "ab", "abc",
        "网", "网球", "网球拍",
        "中", "中华", "中华人民", "中华人民共和国",
    ];
    let key_values: Vec<(&str, i32)> = dict
        .into_iter()
        .enumerate()
        .map(|(k, s)| (s, k as i32))
        .collect();

    let mut cedar = Cedar::new();
    cedar.build(&key_values)?;

    // Exact match
    let result = cedar.exact_match_search("中华人民");
    assert!(result.is_some());

    // Common prefix search: finds "网", "网球", "网球拍"
    let result: Vec<i32> = cedar
        .common_prefix_search("网球拍卖会")
        .iter()
        .map(|x| x.0)
        .collect();
    assert_eq!(vec![3, 4, 5], result);

    // Predictive search: finds all keys starting with "中"
    let result: Vec<i32> = cedar
        .common_prefix_predict("中")
        .iter()
        .map(|x| x.0)
        .collect();
    assert_eq!(vec![6, 7, 8, 9], result);
    Ok(())
}
```

## API Overview

| Method | Description |
|--------|-------------|
| `Cedar::new()` | Create an empty trie |
| `Cedar::from_sorted(...)` / `from_sorted_bytes(...)` | Directly build a mutable trie from sorted unique input |
| `build(&key_values)` / `build_bytes(...)` | Validate and insert key-value pairs |
| `update(key, value)` / `update_bytes(...)` | Insert or update one key, returning a typed error for invalid input |
| `erase(key)` / `erase_bytes(...)` | Delete a key and report whether it existed |
| `exact_match_search(key)` | Look up an exact key, returns `Option<(value, length)>` |
| `common_prefix_search(key)` | Find all dictionary keys that are prefixes of `key` |
| `common_prefix_iter(key)` | Iterator version of `common_prefix_search` |
| `common_prefix_predict(key)` | Find all dictionary keys that start with `key` |
| `common_prefix_predict_iter(key)` | Iterator version of `common_prefix_predict` |
| `entries()` / `entries_str()` | Iterate reconstructed byte keys or checked UTF-8 keys |
| `len()` / `is_empty()` | Report the logical entry count |
| `memory_stats()` | Report occupied slots, node capacity, reserved bytes, and load factor |
| `save_to_writer(...)` / `load_from_reader(...)` | Persist and validate a mutable trie |

The `std` feature is enabled by default and provides persistence plus standard error integration.
Stream and path persistence APIs are not available when default features are disabled.

The byte APIs accept arbitrary nonempty byte strings except those containing `0x00`, which cedar
reserves as its terminal label. Values have one layout-independent contract:
`0..=cedarwood::MAX_VALUE` (`i32::MAX - 2`). Invalid keys and values return `CedarError`; exact and
predictive queries containing `0x00` behave as misses, while common-prefix traversal stops at the
reserved byte. `Cedar::builder()` exposes sibling ordering and the
validated `max_trial` tuning parameter while preserving the historical defaults.
For large static inputs that are already strictly byte-sorted and unique, `Cedar::from_sorted` (or
`from_sorted_bytes`) allocates complete sibling sets directly and avoids incremental conflict
resolution. The returned trie remains fully mutable.
Use the corresponding `CedarBuilder` methods when later mutations need nondefault `ordered` or
`max_trial` settings.

All lengths and positions are measured in **bytes**. Exact lookup returns the matched byte length;
common-prefix search returns the zero-based position of the match's last byte; prediction returns
the number of bytes beyond the supplied prefix. String matching is byte-exact and does not apply
Unicode normalization or case folding. See the [API reference](docs/api-reference.md) for examples
and byte-key interoperability details.

For detailed API documentation, see [docs.rs](https://docs.rs/cedarwood/) or the [docs/](docs/) folder.

## Use Cases

- **Text segmentation / tokenization** -- common-prefix search is the core operation for dictionary-based Chinese/Japanese word segmentation.
- **Autocomplete / suggest** -- predictive search returns all completions for a typed prefix.
- **Morphological analysis** -- fast dictionary lookup for NLP pipelines.
- **Hierarchical identifiers** -- prefix matching on nonempty identifiers encoded without NUL bytes.
- **Keyword filtering** -- scan text for occurrences of any keyword in a large dictionary.

## Verification

The trie is modelled in Lean 4 in [`lean/`](lean/), one definition per function of `src/lib.rs`,
for both layouts. Proved there for the default layout, without `sorry` and with an axiom audit in
every build:

- exact match and common-prefix search return exactly the stored map, on every state;
- `update_bytes` and `erase_bytes` are map insertion and deletion: inserting a new key (including
  `find_places`, `add_block` and `resolve`'s relocation of a sibling set), overwriting a stored one
  and deleting one change exactly that key, keep `len` exact, and preserve both the trie invariant
  (every sibling chain lists exactly its node's children) and the complete allocator invariant (one
  cyclic free list per block with exact counts, and the Open/Closed/Full block lists, including the
  full-root-block case fixed in 0.6.1);
- hence every trie built from `Cedar::new()` by updates and erases is well-formed, and on every
  such trie entry iteration and predictive search report exactly the stored map (each key once)
  and every unchecked array access of the key lookup and of predictive search is in bounds;
- erase reports exactly whether a key was stored, and invalid input changes nothing.

The Rust implementation is tied to the model by a
[differential test](tests/lean_differential.rs): 215 traces and about 196,000 operations per layout,
including tries of 65,536 slots. After every mutation the digests of the two complete serialized
states must agree, and every query must return the same result. Direct sorted construction,
loading and the `reduced-trie` layout are covered by this test, the stateful property tests and
fuzzing, but are not yet proved. See
[docs/verification.md](docs/verification.md) for the exact statements and their limits.

```bash
./scripts/verify.sh   # Lean proofs, axiom audit, differential test (both layouts), Rust tests
```

## Benchmarks

```bash
cargo bench
```

The Criterion suite uses the sorted, deduplicated 349,045-entry dictionary in
`benches/macro-benchmark/dict.txt`.
See [benches/README.md](benches/README.md) for workload definitions, shorter smoke-test
commands, reduced-trie instructions, and the local Criterion baseline workflow used to investigate
regressions. A legacy C++ cedar benchmark is retained in
`benches/cpp/`, but it does not yet implement the shared comparison schema below.

### Implementation comparison

These results are comparative, not universal. They are from one run on 2026-11-29 UTC using an
Apple M4 Pro, macOS 27.0.1, and rustc 1.97.0. Lower is better for construction time and owned heap;
higher is better for throughput. The cedarwood row measures the current worktree, which differs
from the 0.6.1 release in documentation, verification files, and a behaviour-preserving loop
rewrite in load validation; the query and mutation code is that of 0.6.1. Historical 0.5, 0.6.0, 0.6.1-release, and earlier pre-release worktree runs remain checked
in separately and are not mixed into this table.

| Implementation | Mutable | Build (ms) | Exact hit (M/s) | Exact miss (M/s) | Prefix scan (MiB/s) | Owned heap (MiB) |
|---|:---:|---:|---:|---:|---:|---:|
| cedarwood 0.6.1 | yes | 30.250 | 57.248 | 58.056 | 267.55 | 20.157 |
| fst 0.4.7 | no | 52.046 | 10.272 | 10.108 | unsupported | 5.000 |
| daachorse 3.0.2 | no | 155.833 | 42.289 | 19.427 | 338.42 | 19.729 |
| crawdad 0.4.0 | no | 1151.446 | 90.775 | 106.409 | 335.35 | 8.250 |
| yada 0.7.0 | no | 309.253 | 63.113 | 47.676 | 379.56 | 5.908 |
| `std::collections::HashMap` | yes | 7.317 | 61.451 | 102.797 | unsupported | 19.407 |
| C++ cedar | yes | not measured | not measured | not measured | not measured | not measured |

The static implementations do not provide cedarwood's incremental update/erase capability.
Daachorse exact lookup is emulated as an anchored full-span Aho-Corasick match, while its prefix
throughput uses its native overlapping scan. `fst` and `HashMap` have no native tokenizer-style prefix
operation and are marked unsupported. C++ cedar was not measured because the shared-schema adapter
is not implemented and `cedarpp.h` was not installed locally.

Every measured number is preserved in the
[current raw output](benches/comparison/results/2026-11-29-apple-m4-pro-unreleased.txt).
The historical [0.6.1 release output](benches/comparison/results/2026-09-07-apple-m4-pro-cedarwood-0.6.1.txt),
[0.6.0 raw output](benches/comparison/results/2026-07-11-apple-m4-pro-cedarwood-0.6.0.txt),
[0.5 raw output](benches/comparison/results/2026-07-11-apple-m4-pro.txt), and
[2026-09-05 pre-release worktree output](benches/comparison/results/2026-09-05-apple-m4-pro-unreleased.txt)
are retained unchanged.
See the
[comparison harness documentation](benches/comparison/README.md) for the exact workload, memory
method, pinned dependencies, and single-command reproduction instructions.

## Documentation

- [Architecture & Design](docs/architecture.md) -- how the double-array trie works
- [API Reference](docs/api-reference.md) -- detailed method documentation
- [Internal Implementation](docs/internals.md) -- block management, conflict resolution, and memory layout
- [Binary Serialization Format](docs/serialization.md) -- stable encoding, validation, limits, and compatibility
- [Verification](docs/verification.md) -- the Lean model, what is proved, what is tested, and how they connect
- [Lean model](lean/README.md) -- file map of the proofs and the `cedar-model` trace format
- [Benchmarks](benches/README.md) -- workloads, regression workflow, and recorded results
- [Changelog](CHANGELOG.md) -- breaking changes and 0.5-to-0.6 migration notes
- [Roadmap to 1.0](docs/roadmap-to-1.0.md) -- remaining stabilization gates and deferred work

## License

This work is released under the BSD-2-Clause license, following the original license of C++ cedar. A copy of the license is provided in the [LICENSE](LICENSE) file.

## Reference

- [cedar -- C++ implementation of efficiently-updatable double-array trie](http://www.tkl.iis.u-tokyo.ac.jp/~ynaga/cedar/) by Naoki Yoshinaga
- Aoe, J. (1989). [An efficient implementation of trie structures](https://dl.acm.org/citation.cfm?id=146691). *Software: Practice and Experience*.
