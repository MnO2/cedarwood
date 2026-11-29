#!/bin/sh
# Rebuilds and re-checks everything:
#   1. the Lean proofs, the axiom audit and the executable model (lean/),
#   2. the differential test of the Rust trie against the Lean model, in both layouts,
#   3. the Rust unit and integration tests in all four std/reduced-trie combinations.
# Requirements: a Rust toolchain and elan (https://github.com/leanprover/elan).
set -eu
cd "$(dirname "$0")/.."

echo "== Lean: proofs, axiom audit, model executable"
(cd lean && lake build)

for features in "" "--features reduced-trie"; do
  echo "== Differential test against the Lean model ${features:-(default layout)}"
  # shellcheck disable=SC2086 # word splitting of the feature flags is intended
  CEDARWOOD_REQUIRE_LEAN_MODEL=1 cargo test --release --locked --test lean_differential $features
done

# The debug builds below run the differential test again, with debug assertions and overflow checks.
for features in "" "--features reduced-trie" "--no-default-features" "--no-default-features --features reduced-trie"; do
  echo "== Rust tests ${features:-(default features)}"
  # shellcheck disable=SC2086
  cargo test --locked --lib --tests $features
done

echo "== OK"
