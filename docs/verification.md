# Verification

This document says precisely what is proved about cedarwood, what is only tested, and how the two
are connected. The short version:

* An **executable Lean 4 model** of the trie (`lean/Cedarwood/Model.lean`) mirrors `src/lib.rs`
  function by function, for both layouts.
* The **Rust code is tied to the model by differential testing**: after every mutation of 215
  randomized and adversarial traces the two must produce byte-identical serializations of their
  *complete* state, and identical results for every query. This runs for the default and the
  `reduced-trie` layout.
* **Machine-checked proofs** about the model (default layout) cover the query semantics on every
  state, the complete allocator invariant for the allocator primitives, the bounds behind the
  `unsafe` indexing of lookups, the non-restructuring mutations, and the empty trie.
* The remaining correctness claims — that inserting a new key (including conflict resolution) and
  deleting a stored key implement map insertion and deletion — are **tested, not proved**. Section
  5 lists every such gap.

This is the approach known as verification-guided development, used for example by AWS Cedar: a
proved model plus differential testing of the production implementation against it.

Contents:

1. [Reproducing everything](#1-reproducing-everything)
2. [The model](#2-the-model)
3. [What is proved](#3-what-is-proved)
4. [Axioms](#4-axioms)
5. [What is not proved](#5-what-is-not-proved)
6. [Differential testing](#6-differential-testing)
7. [Keeping model and code in sync](#7-keeping-model-and-code-in-sync)

## 1. Reproducing everything

```bash
./scripts/verify.sh
```

This runs `lake build` in `lean/` (checks every proof, runs the axiom audit, builds the
`cedar-model` executable), then the Rust tests with the differential test required rather than
optional, in both layouts.

Requirements: a Rust toolchain and [elan](https://github.com/leanprover/elan), which fetches the
Lean version pinned in `lean/lean-toolchain`. The Lean project uses core Lean only — no Mathlib,
no network dependencies — and builds from scratch in about ten seconds. The differential test takes
about thirty seconds per layout in release mode.

## 2. The model

`lean/Cedarwood/Model.lean` is a purely functional transcription of `src/lib.rs`: one definition per
Rust function (`popENode` is `pop_e_node`, `resolve` is `resolve`, `prefixLoop` is
`PrefixIter::next`, …), performing the same reads and writes in the same order. Both layouts are in
one model: `Cedar.reduced` selects the code paths that Rust selects with
`#[cfg(feature = "reduced-trie")]`.

| Rust | Model |
| --- | --- |
| `Node { base_: i32, check: i32 }` | `Node { base check : Int }` |
| `NInfo { sibling: u8, child: u8 }` | `NInfo { sibling child : Nat }` |
| `Block { prev, next, num, reject, trial, e_head }` | `Block`, all fields `Int` |
| `Cedar` | `Cedar`, plus the compile-time layout as the field `reduced` |
| `i32 ^ i32` | `ixor`, two's-complement XOR on unbounded integers |
| `x as usize`, `x as u8` | `Int.toNat`, `toU8` |
| `vec[i]` | `getD` (a default outside the array) |
| `loop`, `while` over a linked structure | structural recursion with an explicit fuel bound |

These conventions are sound for the following reasons.

* **Integers.** All `i32`/`i16` values the algorithm computes are slot indices bounded by the
  capacity, block counters in `0..=257`, or user values in `0..=i32::MAX - 2`, so no Rust operation
  overflows. The model's unbounded `Int` arithmetic therefore agrees with Rust's, and the
  differential test confirms it on every step.
* **Indexing.** Rust would panic (checked indexing) or have undefined behaviour (`get_unchecked`)
  where the model reads a default value. `find_safe` (section 3.4) proves that this cannot happen
  in the unchecked lookups on states satisfying the lookup invariant, and the differential test
  observes no divergence elsewhere.
* **Fuel.** Each loop over a sibling chain gets fuel 257 (a chain has at most 256 labels), each walk
  along parent links gets `size + 1`, each walk over the block lists gets `blocks.size + 1`. On a
  well-formed state the fuel is never exhausted; a model that ran out of fuel would produce a
  different state and fail the differential test.

### The abstract view

Everything about queries and mutations is stated in terms of one partial map, defined by the
double-array transition of Aoe's paper and nothing else:

```lean
/-- One transition: `t = base[n] ^ c`, valid iff `check[t] = n`. -/
def child (s : Cedar) (n c : Nat) : Option Nat :=
  if (s.node (ixor (s.baseOf n) c).toNat).check = n then some (ixor (s.baseOf n) c).toNat else none

/-- The value held by the terminal child (label 0) of `n`, as `find` reads it. -/
def termValue (s : Cedar) (n : Nat) : Option Int := …

/-- The key/value map represented by a state. Keys are nonempty and free of 0x00. -/
def contents (s : Cedar) (key : List Nat) : Option Int :=
  if ValidKey key then (s.walk 0 key).bind s.termValue else none
```

### The invariants

`AllocOK s` (`lean/Cedarwood/Alloc.lean`) is the allocator invariant. It is exactly the allocator
part of what `validate_loaded_state` checks when a trie is loaded:

* the free slots of every active block form **one** cyclic doubly linked list through negated
  `base`/`check` (`IsCycle`), its length is the block's free count (`num`, minus the reserved root
  in block 0), and `e_head` is its first element whenever it is nonempty;
* every active non-root block is in exactly the Open, Closed or Full list that its counters
  classify it into, each list is a cyclic doubly linked list through `Block::prev`/`next`, and the
  Full list runs through block 0 as a sentinel (`ListsOK s s.classify`);
* the counters are in range, inactive blocks and slots are pristine, and the root's `check` is `-1`.

`SafeInv s` (`lean/Cedarwood/Safety.lean`) is what the unchecked lookups need: every node reached
from the root by a byte key without `0x00` has a base in `0 .. size`, and the arrays have the
expected shape. `validate_trie_graph` checks this for every reachable branch ("base is outside
active nodes").

## 3. What is proved

All theorems are about the default layout (`reduced = false`).

### 3.1 Queries, on every state

These hold for **every** state, well-formed or not:

```lean
/-- Exact match returns the stored value and the key's byte length, and nothing else. -/
theorem exactMatch_eq (hr : s.reduced = false) (key : List Nat) :
    s.exactMatch key = (s.contents key).map (·, key.length)

/-- Common-prefix search returns, in order of length, (value, position of the last byte) for
every stored key that is a prefix of the query — and nothing else. -/
theorem commonPrefixSearch_eq (hr : s.reduced = false) (q : List Nat) :
    s.commonPrefixSearch q =
      (List.range q.length).filterMap fun j => (s.contents (q.take (j + 1))).map (·, j)

/-- A node determines its key: walks from the root are injective. -/
theorem walk_inj (hroot : (s.node 0).check = -1) :
    s.walk 0 p = some t → s.walk 0 q = some t → p = q
```

In particular common-prefix search never misses a stored prefix, never reports a key that is not
stored, reports positions exactly, and stops correctly at a `0x00` in the query.

### 3.2 Cyclic doubly linked lists

`lean/Cedarwood/Cycle.lean` proves, once, the three list operations the allocator performs, for
any `next`/`prev` functions: unlinking an element at any position (`IsCycle.remove`), linking a
new element after the first (`IsCycle.insertAfterHead`) and before the first
(`IsCycle.insertFront`). Each lemma only assumes what the new links are at the touched elements.

### 3.3 The allocator

| Theorem | Statement |
| --- | --- |
| `transferBlock_spec` | Moving a block from one list to another (`pop_block` then `push_block`, including the cases where a list becomes empty or was empty, and the Full list's block-0 sentinel) re-establishes `ListsOK` with the block reassigned, and changes nothing but block links and list heads. |
| `unlinkAt_spec` | Taking a free slot out of its block's free list: the list loses exactly that slot, `num` drops by one, `e_head` moves if it pointed at the slot, the block moves Open → Closed or Closed → Full exactly when its counters say so, and no occupied slot changes. |
| `popENode_spec` | **`pop_e_node(base, label, from)`** for a free slot `base ^ label`: the slot becomes the child of `from` (`base = -1`, or `0` for a terminal), every other occupied slot is unchanged, the free set loses exactly that slot, and `AllocOK` is preserved. (`popAt_spec` covers a slot chosen by `find_place` too.) |
| `pushENode_spec` | **`push_e_node(e)`** for an occupied slot: the free set gains exactly `e`, its node info is cleared, no other occupied slot changes, the block moves Full → Closed or Closed → Open exactly when its counters say so, and `AllocOK` is preserved. |
| `findPlace_spec` | When the Closed or Open list is nonempty, `find_place` returns a free slot outside block 0 and changes nothing. |

`pushENode_spec` covers, in particular, the block-0 accounting fixed in 0.6.1: a block whose free
list is empty — including block 0 when every root label is in use — gets the singleton list `[e]`
and never follows its stale `e_head`.

### 3.4 Unchecked indexing

```lean
/-- Every `get_unchecked` of `find` along a byte key without 0x00 is in bounds, and every
`i32 → usize` conversion is of a nonnegative value. -/
theorem find_safe (h : s.SafeInv) (hk : 0 ∉ key) (hb : Bytes key) : s.FindSafe key 0
```

`find` is the lookup behind `exact_match_search`, `erase` and the prefix step of
`common_prefix_predict`. The theorem is the formal content of the `SAFETY:` comment on
`Cedar::find` and `Cedar::node_unchecked`.

### 3.5 Mutations that do not restructure the trie

| Theorem | Statement |
| --- | --- |
| `updateBytes_overwrite` | Updating a stored key: `contents` becomes the old map with that key's value replaced, `len` is unchanged, and `AllocOK` is preserved (nothing is allocated or freed). |
| `eraseBytes_result` | `erase_bytes` returns `true` exactly when the key is stored. |
| `eraseBytes_absent` | Erasing a key that is not stored leaves the state unchanged. |
| `updateBytes_invalid` | An empty key, a key containing `0x00`, or a value outside `0..=MAX_VALUE` is rejected and nothing changes. |

### 3.6 The empty trie

`empty_allocOK` and `empty_safeInv`: `Cedar::new()` (any `ordered`, any positive `max_trial`)
satisfies both invariants — block 0's free list is the cycle `1 → 2 → … → 255 → 1` and all three
block lists are empty.

## 4. Axioms

`lean/Cedarwood/Audit.lean` runs as part of `lake build` and fails the build if any headline theorem
depends on anything other than Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound` — in particular on `sorry`. The audit covers every theorem named in section 3. There
is no `sorry`, `axiom`, `native_decide` or `bv_decide` anywhere in the development.

## 5. What is not proved

* **That the Rust code implements the model.** There is no mechanical translation from Rust to
  Lean. The link is the differential test of section 6: strong evidence, not proof.
* **Insertion of a new key and the deletion cascade.** The theorems do not show that inserting a
  new key — `follow`, `push_sibling`, `find_places`, `add_block` and `resolve`'s relocation of a
  sibling set — or deleting a stored key — `erase__`'s walk up the parent links with
  `pop_sibling` — transforms `contents` into the updated map and preserves the invariants. Their
  allocator steps are covered by `popENode_spec` and `pushENode_spec`; the trie-level argument
  needs an additional invariant on the `NInfo` sibling chains (each chain lists exactly the node's
  children) and is future work. These operations are covered by the differential test, the
  stateful property tests and the fuzz target.
* **`find_places` and `add_block`.** Their contracts (the returned base makes every requested slot
  free; growing the array keeps `AllocOK`) are tested, not proved. `findPlace_spec` does not cover
  the case where `find_place` has to grow the array.
* **Predictive search and entry iteration.** `common_prefix_predict` (`begin`/`next`) and `entries`
  traverse the sibling chains, so their correctness and the bounds of the unchecked indexing in
  `begin`/`next` depend on the same chain invariant. They are tested, not proved.
* **That `SafeInv` is preserved by mutations.** It holds for the empty trie, is preserved by
  overwrites, and is checked when a trie is loaded; preservation by insertion and deletion is
  tested.
* **The `reduced-trie` layout.** It is modelled and differentially tested exactly like the default
  layout, but the theorems assume `reduced = false`.
* **Direct sorted construction, persistence validation and the binary decoder.** Modelled
  (`fromSorted`, `serialize`) and tested; no theorems.
* **Performance.** Nothing about time or space is proved.

## 6. Differential testing

`lean/Main.lean` builds `cedar-model`, which replays a trace through `fromSorted`, `updateBytes`,
`eraseBytes`, `exactMatch`, `commonPrefixSearch`, `commonPrefixPredict` and `entryList` — the very
definitions the theorems are about, not a second copy. `tests/lean_differential.rs` generates
traces, runs them through the real `Cedar`, and compares the executable's output with its own, line
by line. The trace format is documented in [`lean/README.md`](../lean/README.md).

After every mutation both sides print the entry count and the 64-bit FNV-1a digest of the complete
v1 serialization (`save_to_writer` in Rust, `Cedar.serialize` in Lean): every node, node-info,
block, reject value, list head and size field. At the end of each trace the complete serializations
must be byte-identical. Any divergence in a result, in a single sibling link, free-list pointer or
block-list decision shows up on the line where it happens.

The traces are built to reach the interesting paths:

| Test | Traces | Operations | What it exercises |
| --- | ---: | ---: | --- |
| random traces | 192 | 182 688 | Four key distributions (short keys over `abcd`, all nonzero bytes, long shared prefixes, dense two-byte sibling sets), ordered and unordered siblings, `max_trial` 1–3, starts from `new()` or `from_sorted_bytes`, 20–50 % erases, invalid keys and values, all queries. |
| large trie | 4 | 8 008 | Tries grown to 65 536 slots: repeated capacity doubling, hundreds of blocks on the block lists, long `find_places` scans; two traces erase most keys so blocks drain from Full back to Open. |
| full sibling sets | 3 | 5 115 | All 255 root labels and a 255-child node: the full root block fixed in 0.6.1, Full/Closed/Open transitions, relocation of 255-element sibling sets. |
| sorted construction | 16 | 80 | Every `from_sorted_bytes` error and edge case, followed by mutations. |

The suite runs once per layout and compares 196 106 output lines (195 891 operations) in each. The
test skips itself (with a notice) when the model executable is missing, unless
`CEDARWOOD_REQUIRE_LEAN_MODEL=1` is set, as it is in CI and in `scripts/verify.sh`. Both also run it
as a debug build, so the traces exercise the implementation's `debug_assert!`s and overflow checks
as well.

A deliberately planted one-token bug in the model (`trial == max_trial + 1` in `find_places`) is
detected by the random, large and full-sibling-set tests, each within its first trace.

## 7. Keeping model and code in sync

A change to the algorithm has to be made in two places, in this order:

1. `src/lib.rs` — the implementation (`cargo test` compares it with the reference map model in
   `test-support/`, and the persistence validator checks the invariants on reload);
2. `lean/Cedarwood/Model.lean` — and whatever proofs break.

`./scripts/verify.sh` fails until both agree. Changes that do not affect behaviour (memory layout,
inlining, unchecked indexing) need no change to the model, but they must keep the differential
test green. A change to the serialization format needs the matching change in
`lean/Cedarwood/Serialize.lean`.
