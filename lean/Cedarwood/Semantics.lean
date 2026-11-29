/-
# What a state means

The abstract content of a trie is the partial map `contents : List Nat → Option Int`. It is
defined by the double-array transition of the original paper and nothing else:

* `child s n c` — the transition `t = base[n] ^ c`, valid iff `check[t] = n`;
* `walk s n key` — repeated transitions;
* `termValue s n` — the value in `n`'s terminal child (label `0`), as `find` reads it;
* `contents s key` — `termValue` of the node reached by a valid key (nonempty, no `0x00`).

All theorems about queries and mutations are stated in terms of `contents`. The definitions are
for the default layout; `reduced = false` is part of every hypothesis that needs it.
-/
import Cedarwood.Basic

namespace Cedarwood
namespace Cedar

/-- The child of `n` labelled `c`: one step of the double-array transition. -/
def child (s : Cedar) (n c : Nat) : Option Nat :=
  if (s.node (ixor (s.baseOf n) c).toNat).check = n then some (ixor (s.baseOf n) c).toNat else none

/-- Walk a label path from node `n`. -/
def walk (s : Cedar) : Nat → List Nat → Option Nat
  | n, [] => some n
  | n, c :: cs =>
    match s.child n c with
    | some t => s.walk t cs
    | none => none

/-- The value held by `n`'s terminal child, read exactly as `find` reads it. -/
def termValue (s : Cedar) (n : Nat) : Option Int :=
  if (s.node (s.baseOf n).toNat).check = n ∧ (s.node (s.baseOf n).toNat).base ≠ NO_VALUE then
    some (s.node (s.baseOf n).toNat).base
  else none

/-- Keys that the trie can store: nonempty and without the terminal byte `0`. -/
def ValidKey (key : List Nat) : Prop := key ≠ [] ∧ 0 ∉ key

instance (key : List Nat) : Decidable (ValidKey key) := by unfold ValidKey; infer_instance

/-- Values that the trie can store: `MIN_VALUE ..= MAX_VALUE`. -/
def ValidValue (v : Int) : Prop := MIN_VALUE ≤ v ∧ v ≤ MAX_VALUE

instance (v : Int) : Decidable (ValidValue v) := by unfold ValidValue; infer_instance

/-- The key/value map a state represents. -/
def contents (s : Cedar) (key : List Nat) : Option Int :=
  if ValidKey key then (s.walk 0 key).bind s.termValue else none

/-! ## Walks -/

@[simp] theorem walk_nil (s : Cedar) (n : Nat) : s.walk n [] = some n := rfl

theorem walk_cons (s : Cedar) (n c : Nat) (cs : List Nat) :
    s.walk n (c :: cs) = (s.child n c).bind fun t => s.walk t cs := by
  simp only [walk]
  cases s.child n c <;> rfl

theorem walk_append (s : Cedar) (n : Nat) (p q : List Nat) :
    s.walk n (p ++ q) = (s.walk n p).bind fun t => s.walk t q := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, walk_cons]
    cases s.child n c with
    | none => rfl
    | some t => exact ih t

theorem walk_snoc (s : Cedar) (n : Nat) (p : List Nat) (c : Nat) :
    s.walk n (p ++ [c]) = (s.walk n p).bind fun t => s.child t c := by
  rw [walk_append]
  cases s.walk n p with
  | none => rfl
  | some t => simp [walk_cons]

theorem child_check {s : Cedar} {n c t : Nat} (h : s.child n c = some t) :
    (s.node t).check = n := by
  unfold child at h
  split at h
  · cases h; assumption
  · cases h

theorem child_eq {s : Cedar} {n c t : Nat} (h : s.child n c = some t) :
    t = (ixor (s.baseOf n) c).toNat := by
  unfold child at h
  split at h
  · cases h; rfl
  · cases h

/-- A walk from the root never returns to the root: its `check` is `-1`, not a node index. -/
theorem walk_root_ne {s : Cedar} (hroot : (s.node 0).check = -1) {key : List Nat} {t : Nat}
    (hk : key ≠ []) (h : s.walk 0 key = some t) : t ≠ 0 := by
  obtain ⟨p, c, rfl⟩ : ∃ p c, key = p ++ [c] := ⟨key.dropLast, key.getLast hk,
    (List.dropLast_concat_getLast hk).symm⟩
  rw [walk_snoc] at h
  cases hw : s.walk 0 p with
  | none => simp [hw] at h
  | some n =>
    simp only [hw, Option.bind_some] at h
    intro ht
    subst ht
    have := child_check h
    omega

/-- Walks from the root are injective: a node determines its key. The parent of a node is its
`check`, and the last label is determined by the parent's base. -/
theorem walk_inj {s : Cedar} (hroot : (s.node 0).check = -1) :
    ∀ (p : List Nat) {q : List Nat} {t : Nat}, s.walk 0 p = some t → s.walk 0 q = some t → p = q := by
  intro p
  induction p using snoc_induction with
  | nil =>
    intro q t hp hq
    simp at hp
    subst hp
    if hne : q = [] then exact hne.symm
    else exact absurd rfl (walk_root_ne hroot hne hq)
  | snoc p c ih =>
    intro q t hp hq
    induction q using snoc_induction with
    | nil =>
      simp at hq
      subst hq
      exact absurd rfl (walk_root_ne hroot (by simp) hp)
    | snoc q d _ =>
      rw [walk_snoc] at hp hq
      cases hwp : s.walk 0 p with
      | none => simp [hwp] at hp
      | some np =>
        cases hwq : s.walk 0 q with
        | none => simp [hwq] at hq
        | some nq =>
          simp only [hwp, hwq, Option.bind_some] at hp hq
          have h1 := child_check hp
          have h2 := child_check hq
          have hn : np = nq := by omega
          subst hn
          have := ih hwp hwq
          subst this
          have e1 := child_eq hp
          have e2 := child_eq hq
          congr 1
          rcases (Int.lt_or_le (s.baseOf np) 0).symm with hb | hb
          · rw [ixor_toNat hb] at e1 e2
            exact List.singleton_inj.2 (xor_inj_right (e1.symm.trans e2))
          · -- a negative base sends every label to slot 0, whose check is -1
            have := ixor_neg hb c
            have h0 : t = 0 := by rw [e1]; omega
            subst h0
            omega

end Cedar
end Cedarwood
