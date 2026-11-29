# Lean 4 model and proofs

Core Lean only (no Mathlib, no network dependencies). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain); [elan](https://github.com/leanprover/elan) installs it.

What is proved, what is only tested, and how the Rust implementation is tied to this model is
explained in [`docs/verification.md`](../docs/verification.md).

```bash
lake build                         # checks every proof, runs the axiom audit, builds cedar-model
.lake/build/bin/cedar-model trace.txt
```

A clean build takes about ten seconds once the toolchain is installed.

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
