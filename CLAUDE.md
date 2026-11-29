# cedarwood

Efficiently-updatable double-array trie in Rust, ported from C++ cedar.

## Build & Test

```bash
cargo build                              # debug build
cargo build --release                    # release build
cargo test                               # run all tests
cargo test --features reduced-trie       # test with reduced-trie feature
cargo test --no-default-features --lib   # no_std + alloc core
cargo test --no-default-features --features reduced-trie --lib
cargo clippy --all-targets --all-features -- -D warnings
cargo bench                              # run criterion benchmarks
cargo doc --open                         # generate and view rustdoc
(cd lean && lake build)                  # check the Lean proofs and axiom audit, build cedar-model
CEDARWOOD_REQUIRE_LEAN_MODEL=1 cargo test --release --test lean_differential  # Rust vs. Lean model
./scripts/verify.sh                      # everything above that verifies, both layouts
```

## Project Structure

```
src/lib.rs          -- library: data structures, Cedar impl, unit tests
tests/              -- public API, stateful regression, and Lean differential tests
test-support/       -- shared reference model for property tests and fuzzing
fuzz/               -- cargo-fuzz targets
lean/               -- Lean 4 model of src/lib.rs, proofs, axiom audit, cedar-model executable
scripts/verify.sh   -- runs the Lean build and the differential test in both layouts
benches/
  cedarwood_benchmark.rs   -- criterion micro-benchmarks
  macro-benchmark/dict.txt -- shared real-dictionary benchmark corpus
  comparison/              -- standalone cross-library comparison harness
  cpp/                     -- C++ cedar benchmark for comparison
docs/                      -- architecture, internals, serialization, verification, roadmap
```

## Code Conventions

- Single-file library (`src/lib.rs`). Public types, implementation, and unit tests live here;
  integration tests and shared fuzz/property-test support live in their own directories.
- Internal structs (`NInfo`, `Node`, `Block`) are private. The public surface includes `Cedar`,
  `CedarBuilder`, `CedarError`, `CedarPersistenceError`, query/entry iterators, `MemoryStats`, and
  the shared value and persistence-load bounds.
- Stored keys are nonempty byte strings without `0x00`; values are `0..=i32::MAX - 2` in both
  layouts. String APIs are thin wrappers around byte APIs.
- Feature flag `reduced-trie` enables a more compact trie representation via `#[cfg(feature = "reduced-trie")]` blocks throughout the code.
- The default `std` feature owns persistence and `std::error::Error`; disabling default features
  builds the query/mutation core with `core` plus `alloc`. Keep `reduced-trie` orthogonal to `std`.
- Uses `smallvec` for stack-allocated child collection during conflict resolution (avoids heap allocation for up to 256 children).
- Widening casts use `i32::from(u8_val)` instead of `as i32` (clippy compliance).
- Edition 2021, formatted with `rustfmt` (config in `rustfmt.toml`).
- MSRV is Rust 1.62.0. Keep `Cargo.lock` at format version 3 so the exact MSRV CI job can consume
  it, and test all four `std`/`reduced-trie` combinations before raising the declaration.
- Criterion regressions use same-machine saved baselines from `benches/README.md`; comparison table
  rows must pass the harness's mechanical README verifier.
- `lean/Cedarwood/Model.lean` mirrors `src/lib.rs` function by function (same reads and writes in the
  same order, both layouts). Any behavioural change to the trie must be made in both, and
  `scripts/verify.sh` must pass; the differential test compares complete serialized states after
  every operation. `lean/` builds with zero warnings and no `sorry`; `Cedarwood/Audit.lean` fails the
  build if a headline theorem uses a non-standard axiom. Core Lean only, no Mathlib.
- Changing `src/lib.rs` or `Cargo.toml` (even comments) invalidates the comparison provenance; rerun
  the harness and check in a new results file before pushing (see `benches/comparison/README.md`).

## Key Implementation Notes

- The double-array stores `base` and `check` in `Node`. Negative values in `base`/`check` indicate free slots forming a doubly-linked free list.
- Non-root blocks are 256-element chunks classified as Open (>1 free and trial < max_trial),
  Closed (1 free or trial == max_trial), or Full (0 free), managed as cyclic doubly-linked lists.
  Block 0 never joins these lists; its `num` includes one reserved-root slot, so actual free slots
  are `num - 1`. Preserve this convention when updating free lists and persistence validation.
- Conflict resolution (`resolve`) relocates the smaller sibling set to minimize work.
- The `reject` heuristic searches a block only when it has enough free slots and the requested
  sibling count is strictly below its rejection threshold. The threshold is a speed/space
  heuristic, not a proof that a different set of labels cannot fit.
- `Cedar::from_sorted` and `from_sorted_bytes` validate strict byte order and uniqueness, then
  allocate each complete sibling set through the existing block/free-list machinery. They must not
  regress mutation-after-build invariants in either layout.
- Stream/file persistence and its wire DTOs are available only with `std`; the core trie must keep
  compiling against `core + alloc`. Deserialized state is never queryable until structural
  validation completes.
