/-
# Axiom audit

`lake build` fails here if any headline theorem depends on an axiom other than Lean's three
standard ones (`propext`, `Classical.choice`, `Quot.sound`). In particular none of them can depend
on `sorry` (`sorryAx`) or on a native-code reflection axiom.
-/
import Lean
import Cedarwood.Init
import Cedarwood.Mutation
import Cedarwood.PredictSearch

open Lean Elab Command

private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fails unless every listed theorem depends only on the standard axioms. -/
elab "assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← liftCoreM <| collectAxioms name
    let bad := axioms.filter fun a => !standardAxioms.contains a
    unless bad.isEmpty do
      throwErrorAt id "{name} depends on non-standard axioms: {bad}"

open Cedarwood Cedar

-- Queries, on every state of the default layout.
assert_standard_axioms exactMatch_eq commonPrefixSearch_eq walk_inj

-- Cyclic doubly linked lists.
assert_standard_axioms IsCycle.remove IsCycle.insertAfterHead IsCycle.insertFront IsCycle.next_ne

-- The allocator: block lists, taking and returning slots, choosing slots.
assert_standard_axioms transferBlock_spec unlinkAt_spec popAt_spec popENode_spec pushENode_spec
  findPlace_spec listHead_free

-- Unchecked indexing in `find`.
assert_standard_axioms find_safe exactMatch_safe

-- Mutations that do not restructure the trie.
assert_standard_axioms updateBytes_overwrite eraseBytes_result eraseBytes_absent updateBytes_invalid
  contents_setBase_terminal

-- The empty trie.
assert_standard_axioms empty_allocOK empty_safeInv

-- The trie invariant.
assert_standard_axioms TrieOK.safeInv empty_trieOK updateBytes_overwrite_trieOK TrieCore.setBase_term
  TrieCore.walk_bytes TrieCore.contents_nonbytes

-- Sibling chains.
assert_standard_axioms popSibling_spec pushSibling_spec pushSibling_first

-- Deleting a stored key.
assert_standard_axioms TrieCore.remove eraseStep_spec eraseLoop_spec eraseBytes_erase

-- Inserting a new key.
assert_standard_axioms TrieCore.add addBlock_spec TrieCore.addBlock findPlace_trie follow_free follow_pending
  updateLoop_pending updateBytes_new_of updateBytes_insert_free

-- `find_places`.
assert_standard_axioms IsCycle.rotate findPlacesLoop_spec findPlaces_trie

-- Relocating a sibling set.
assert_standard_axioms setChildren_spec moveGrandchildren_spec allocOK_setCheck TrieCore.iso
  Inv.init relocStep_new relocStep_moved relocLoop_spec kid_iso relocate_edge

-- Inserting a new key whose slot is taken: `resolve`.
assert_standard_axioms findSlots_trie follow_conflict_edge updateBytes_insert

-- The map interface: insertion and deletion on well-formed states, and every reachable state.
assert_standard_axioms updateBytes_spec eraseBytes_spec Reachable.invariants

-- Unchecked indexing in predictive search.
assert_standard_axioms beginLoop_spec begin_spec nextUp_spec next_spec commonPrefixPredict_safe

-- Entry iteration.
assert_standard_axioms childLabels_spec valueAtNode_eq entriesLoop_spec entryList_spec

-- Predictive search.
assert_standard_axioms nextUp_fuel beginLoop_fuel begin_step contState_up predict_sub commonPrefixPredict_spec
