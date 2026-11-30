# Lean 4 model and proofs

Core Lean only (no Mathlib, no network dependencies). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain); [elan](https://github.com/leanprover/elan) installs it.

What is proved, what is only tested, and how the Rust implementation is tied to this model is
explained in [`docs/verification.md`](../docs/verification.md).

```bash
lake build                         # checks every proof, runs the axiom audit, builds cedar-model
.lake/build/bin/cedar-model trace.txt
```

A clean build takes about twenty seconds once the toolchain is installed.

| File | Contents |
| --- | --- |
| `Cedarwood/Model.lean` | The executable model: one definition per function of `src/lib.rs`, same reads and writes in the same order, both layouts (`Cedar.reduced`). Construction, block lists, `pop_e_node`/`push_e_node`, `find_place(s)`, sibling chains, `resolve`, `follow`, `update`, `find`, `erase`, every query and iterator, and direct sorted construction. |
| `Cedarwood/Serialize.lean` | `save_to_writer`'s v1 byte format, so complete states can be compared with Rust. |
| `Cedarwood/Basic.lean` | Reads after writes for every accessor; two's-complement XOR (`ixor`); XOR with a byte stays inside its 256-slot block (`xor_div`, `xor_lt_size`). |
| `Cedarwood/Cycle.lean` | Cyclic doubly linked lists: `IsCycle.remove`, `IsCycle.insertAfterHead`, `IsCycle.insertFront`, `IsCycle.next_ne`. |
| `Cedarwood/Semantics.lean` | What a state means: `child`, `walk`, `termValue`, `contents`; walks from the root are injective (`walk_inj`). |
| `Cedarwood/Query.lean` | `exactMatch_eq`, `commonPrefixSearch_eq`: the two lookups compute `contents` on every state. |
| `Cedarwood/Blocks.lean` | The Open/Closed/Full block lists (`ListsOK`, with block 0 as the Full sentinel) and `transferBlock_spec`. |
| `Cedarwood/Alloc.lean` | The allocator invariant `AllocOK` (what `validate_loaded_state` checks), `popENode_spec`/`popAt_spec`, `pushENode_spec`, `findPlace_spec`. |
| `Cedarwood/Safety.lean` | `find_safe`: every `get_unchecked` in `find` is in bounds under `SafeInv`. |
| `Cedarwood/Mutation.lean` | `updateBytes_overwrite`, `eraseBytes_result`, `eraseBytes_absent`, `updateBytes_invalid`. |
| `Cedarwood/Init.lean` | `empty_allocOK`, `empty_safeInv`: `Cedar::new()` satisfies both invariants. |
| `Cedarwood/Trie.lean` | The trie invariant `TrieOK` (every sibling chain lists exactly its node's children, with `TrieCore` allowing one node without base); it implies `SafeInv`, holds for `Cedar::new()` and survives overwrites. |
| `Cedarwood/Chains.lean` | `popSibling_spec`, `pushSibling_spec`: removing a label from and inserting one into a sibling chain. |
| `Cedarwood/Erase.lean` | Deleting a stored key: `TrieCore.remove`, `eraseLoop_spec`, `eraseBytes_erase`. |
| `Cedarwood/Insert.lean` | `TrieCore.add`: attaching a new childless node below a branch adds exactly one edge. |
| `Cedarwood/AddBlock.lean` | `add_block`: `addBlock_spec`; growing the array keeps the trie (`TrieCore.addBlock`). |
| `Cedarwood/Update.lean` | `find_place` (`findPlace_trie`), `follow` along a free slot or below the node created just before, the loop of `update_`, insertion without relocation. |
| `Cedarwood/FindPlaces.lean` | `find_places`: `findPlacesLoop_spec`, `findPlaces_trie`. |
| `Cedarwood/Resolve.lean` | `resolve`'s building blocks: `setChildren_spec`, `moveGrandchildren_spec`, renaming slots (`TrieCore.iso`). |
| `Cedarwood/Reloc.lean` | `resolve`'s relocation loop: the invariant `Inv`, `relocStep_new`, `relocStep_moved`, `relocLoop_spec`. |
| `Cedarwood/Conflict.lean` | `follow` when the slot is taken (`relocate_edge`, `follow_conflict_edge`), `updateBytes_insert`, and the map interface: `updateBytes_spec`, `eraseBytes_spec`, `Reachable.invariants`. |
| `Cedarwood/Predict.lean` | `commonPrefixPredict_safe`: every unchecked read of `begin` and `next` is in bounds and every loop stops within its fuel (`BeginSafe`, `NextSafe`, `PredictLoopSafe`). |
| `Cedarwood/Entries.lean` | `entryList_spec`: entry iteration reports exactly the stored map, each key once. |
| `Cedarwood/PredictSearch.lean` | `commonPrefixPredict_spec`: predictive search reports exactly the stored extensions of the query, each once (`predict_sub`). |
| `Cedarwood/Audit.lean` | Build-time check that every headline theorem uses only `propext`, `Classical.choice` and `Quot.sound`. |
| `Main.lean` | `cedar-model`: replays an operation trace through the model and prints results and state digests. |

## Trace format of `cedar-model`

The first line is `cedar <reduced 0|1> <ordered 0|1> <max_trial>`. Each further line is one
operation; keys are lowercase hex byte strings and `-` is the empty key.

```text
sorted <n>          direct construction from the next n lines `<key> <value>` (first operation only)
u <key> <value>     update_bytes
e <key>             erase_bytes
x <key>             exact_match_search_bytes
p <key>             common_prefix_search_bytes
r <key>             common_prefix_predict_bytes
n                   entries
```

The model prints one line per operation:

```text
sorted, u   ok <len> <digest>      |  err <error>
e           <removed 0|1> <len> <digest>
x           <value>:<length>       |  -
p, r        <value>:<n>,...        |  -
n           <key>:<value>,...      |  -
```

`digest` is the 64-bit FNV-1a hash of the state's v1 serialization: every node, node-info, block,
reject value, list head and size field. The last line is `final <hex serialization>`.
[`tests/lean_differential.rs`](../tests/lean_differential.rs) produces the same output from the
Rust implementation and compares the two line by line.
