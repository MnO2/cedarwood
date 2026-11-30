/-
# cedarwood: verified model

* `Model`     – executable model of `src/lib.rs`, both layouts (the definitions everything is about)
* `Serialize` – the v1 binary format, used to compare complete states with Rust
* `Basic`     – reads after writes, XOR and 256-slot block arithmetic
* `Cycle`     – cyclic doubly linked lists: remove, insert after the head, insert at the front
* `Semantics` – what a state means: `child`, `walk`, `termValue`, `contents`
* `Query`     – exact match and common-prefix search compute `contents`, on every state
* `Blocks`    – the Open/Closed/Full block lists and `transfer_block`
* `Alloc`     – the allocator invariant, `pop_e_node`, `push_e_node`, `find_place`
* `Safety`    – the unchecked indexing of `find` stays in bounds
* `Mutation`  – overwriting a stored key, erasing an absent key, rejecting invalid input
* `Init`      – the empty trie satisfies the invariants
* `Trie`      – the trie invariant: sibling chains list exactly the children
* `Chains`    – `pop_sibling` / `push_sibling` on a sibling chain
* `Erase`     – deleting a stored key
* `Insert`    – attaching a new node below a branch
* `AddBlock`  – `add_block`: appending a block of free slots
* `Update`    – `find_place`, `follow` along a free slot, inserting a key without relocation
* `FindPlaces` – `find_places`: the scan of the Open list for a sibling set
* `Resolve`   – relocating a sibling set: `set_child`, the grandchild loop, renaming slots
* `Reloc`     – `resolve`'s relocation loop, one label at a time
* `Conflict`  – `follow` when the slot is taken (`resolve`), inserting any new key, the map interface
* `Predict`   – predictive search: the unchecked indexing of `begin` and `next` stays in bounds
* `Entries`   – entry iteration reports exactly the stored map
* `PredictSearch` – predictive search reports exactly the stored extensions of the query
* `Audit`     – axiom audit of the headline theorems
-/
import Cedarwood.Model
import Cedarwood.Serialize
import Cedarwood.Basic
import Cedarwood.Cycle
import Cedarwood.Semantics
import Cedarwood.Query
import Cedarwood.Blocks
import Cedarwood.Alloc
import Cedarwood.Safety
import Cedarwood.Mutation
import Cedarwood.Init
import Cedarwood.Trie
import Cedarwood.Chains
import Cedarwood.Erase
import Cedarwood.Insert
import Cedarwood.AddBlock
import Cedarwood.Update
import Cedarwood.FindPlaces
import Cedarwood.Resolve
import Cedarwood.Reloc
import Cedarwood.Conflict
import Cedarwood.Predict
import Cedarwood.Entries
import Cedarwood.PredictSearch
import Cedarwood.Audit
