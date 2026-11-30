# Changelog

All notable changes to cedarwood are documented here. The project follows semantic versioning.

## [0.6.2] - 2026-11-30

Version 0.6.2 changes no public API and no runtime behaviour. It adds a machine-checked Lean 4
model of the trie, a differential test that ties the Rust implementation to that model, and
documentation of the internal invariants.

### Verification

- Added a Lean 4 model of the trie (`lean/`), one definition per function of `src/lib.rs` for both
  layouts, with machine-checked proofs (core Lean, no `sorry`, axiom audit in every build):
  exact-match and common-prefix search compute the stored map on every state; `update_bytes` and
  `erase_bytes` are map insertion and deletion that preserve the complete allocator invariant and
  the trie invariant (every sibling chain lists exactly its node's children), including
  `find_places`, `add_block`, `resolve`'s relocation of a sibling set and the full-root-block case
  fixed in 0.6.1; every trie built from `new()` by these mutations is well-formed; on every
  well-formed trie entry iteration and predictive search report exactly the stored map, and the
  unchecked indexing of key lookups and of predictive search is in bounds; invalid input is
  rejected without change. See `docs/verification.md`.
- Added a differential test (`tests/lean_differential.rs`) that replays 215 traces (about 196,000
  operations per layout, tries up to 65,536 slots) through the Rust trie and the Lean model and
  requires byte-identical serialized states after every operation. CI runs it in both layouts, and
  `scripts/verify.sh` reruns everything locally.

### Documentation

- Documented the internal `Node`, `NInfo`, `Block`, `BlockType` and `Cedar` fields precisely, and
  linked the `SAFETY:` and allocator comments to the corresponding Lean theorems.
- Refreshed the implementation comparison on the release machine.

### Continuous integration

- Load validation iterates inactive blocks with an iterator instead of an index range, satisfying
  the `needless_range_loop` lint of Rust 1.100's Clippy. Behaviour is unchanged.
- The published-Markdown example check takes the library and dependency locations from Cargo's
  JSON report instead of assuming `target/debug/deps`, so it works with the build-directory layout
  introduced in Cargo 1.100. All Rustdoc matrix entries now run to completion.

### Maintenance

- Updated three development-only lock entries flagged by security advisories: `bumpalo` 3.11.1,
  `rand` 0.8.6 and `crossbeam-epoch` 0.9.20. The runtime dependency `smallvec` is unchanged.

## [0.6.1] - 2026-09-07

### Fixed

- Deleting and reinserting keys after all 255 root-block byte labels are occupied no longer
  corrupts the root block's free list. Block 0's reserved-root counting convention is preserved.
- Persistence rejects reachable leaf nodes containing an internal "no value" sentinel, preventing
  a loaded trie from returning reserved values or following a sentinel as a node index.
- Loading retries interrupted reads while checking for trailing data instead of reporting a
  transient `Interrupted` I/O error.
- The comparison harness rejects debug measurements instead of labeling their timings as a
  release-profile run.

### Performance

- Updating a key determines whether it is new during insertion, removing the separate exact
  lookup that previously traversed the key again.
- Entry iteration reuses a traversal key buffer instead of cloning each intermediate prefix,
  avoiding quadratic prefix copying on long branches.
- Path persistence helpers buffer file I/O and report buffered write errors on flush, avoiding
  one system call per encoded integer field.
- Added entry-iteration benchmarks covering the real dictionary and 8 KiB/32 KiB single keys.

### Documentation and validation

- Clarified byte positions, Unicode matching, binary-key restrictions, incremental `build`
  semantics, retained capacity after deletion, buffered stream usage, and actual allocator and
  complexity behavior.
- Expanded byte-key and persistence regression coverage. CI now runs every integration test,
  rustdoc example, and applicable README/API Markdown example in all four feature configurations,
  plus comparison harness format and provenance tests.

## [0.6.0] - 2026-07-12

Version 0.6 is a breaking release. It makes invalid input explicit, adds a byte-oriented API and
safe persistence, and replaces synthetic performance claims with reproducible measurements.

### Added

- Direct construction from strictly sorted unique input with `Cedar::from_sorted`,
  `Cedar::from_sorted_bytes`, and matching `CedarBuilder` methods.
- Byte-slice construction, mutation, lookup, common-prefix, and predictive-search APIs.
- `CedarBuilder` configuration for sibling ordering and `max_trial`.
- `len`, `is_empty`, byte-key and checked UTF-8 entry iterators, and public memory statistics.
- A versioned, explicitly encoded persistence format. Stream and file APIs fully validate loaded
  allocator and trie state before returning a queryable `Cedar`.
- `no_std + alloc` support through `default-features = false`; persistence remains behind the
  default `std` feature.
- Stateful property tests, two-layout Miri coverage, bounded fuzz smoke tests, representative
  Criterion workloads, and a pinned cross-implementation comparison harness.

### Changed

- `build` and `update` now return `Result<_, CedarError>` instead of accepting invalid input or
  panicking. `build` validates its complete input before mutating the trie.
- Stored keys must be nonempty and cannot contain byte `0x00`. Values must be in
  `MIN_VALUE..=MAX_VALUE` (`0..=i32::MAX - 2`) in both layouts.
- Allocating `common_prefix_search` and `common_prefix_predict` return an empty `Vec` when there are
  no matches instead of `None`. Their iterator counterparts remain allocation-free.
- Exact lookup returns only `(value, matched_byte_length)`; internal double-array slots are no
  longer exposed.
- `erase` and `erase_bytes` return `bool` to report whether an entry existed.
- The crate now declares and verifies Rust 1.62.0 as its minimum supported Rust version (MSRV).
- `reduced-trie` remains optional and orthogonal to `std`; measurements did not justify changing
  the default layout.

### Fixed

- Negative and reserved values can no longer be silently confused with internal sentinels.
- Empty insertion keys return a typed error instead of panicking.
- Exhausting predictive iteration from an empty prefix no longer restarts traversal indefinitely.
- Persistence rejects incompatible layouts, unknown versions, oversized or truncated input,
  trailing bytes, and malformed node, sibling, free-list, or block-list relationships.

### Migration from 0.5

1. Propagate or handle `CedarError` from `build`, `update`, and their byte variants.
2. Replace `if let Some(matches) = cedar.common_prefix_search(...)` with direct iteration over the
   returned `Vec`; no matches are represented by an empty vector.
3. Destructure exact matches as `(value, byte_length)` and stop depending on internal node slots.
4. Use the boolean returned by `erase` when callers need to distinguish deletion from a miss.
5. Validate or remap existing negative values before insertion. `-1` and all other negative values
   are outside the 0.6 contract.
6. Enable the default `std` feature when using persistence. Embedded users can disable default
   features and provide an allocator.

[0.6.2]: https://github.com/MnO2/cedarwood/compare/v0.6.1...v0.6.2
[0.6.1]: https://github.com/MnO2/cedarwood/compare/v0.6.0...v0.6.1
[0.6.0]: https://github.com/MnO2/cedarwood/compare/0.5.0...v0.6.0
