/-
# Exact and common-prefix search

Both theorems hold for *every* state of the default layout, well-formed or not: `exactMatch` and
`commonPrefixSearch` compute exactly what `contents` says. The well-formedness invariant is only
needed to know that `contents` is the map that was inserted (`Cedarwood/Update.lean`) and that the
index arithmetic stays in bounds (`Cedarwood/Safety.lean`).
-/
import Cedarwood.Semantics

namespace Cedarwood
namespace Cedar

variable {s : Cedar}

theorem findWalk_eq (hr : s.reduced = false) :
    ∀ (key : List Nat) (n : Nat), s.findWalk key n = (s.walk n key).map (·, []) := by
  intro key
  induction key with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    simp only [findWalk, hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, walk_cons, child]
    by_cases h : (s.node (ixor (s.baseOf n) ↑c).toNat).check = ↑n
    · simp [h, ih]
    · simp [h]

theorem find_eq (hr : s.reduced = false) (key : List Nat) :
    s.find key = match s.walk 0 key with
      | none => (none, 0)
      | some n =>
        (if (s.node (s.baseOf n).toNat).check != n then some NO_VALUE
         else some (s.node (s.baseOf n).toNat).base, n) := by
  unfold find
  rw [findWalk_eq hr]
  cases s.walk 0 key <;> simp [hr]

/-- **Exact match** returns the stored value and the key's length, and nothing else. -/
theorem exactMatch_eq (hr : s.reduced = false) (key : List Nat) :
    s.exactMatch key = (s.contents key).map (·, key.length) := by
  unfold exactMatch contents ValidKey
  rw [find_eq hr]
  by_cases hv : key ≠ [] ∧ 0 ∉ key
  · have h1 : (key.isEmpty || key.contains 0) = false := by simp [hv.1, hv.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv), h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.walk 0 key with
    | none => rfl
    | some n =>
      simp only [Option.bind_some, termValue]
      by_cases hc : (s.node (s.baseOf n).toNat).check = ↑n
      · by_cases hb : (s.node (s.baseOf n).toNat).base = NO_VALUE
        · simp [hc, hb]
        · simp [hc, hb]
      · simp [hc, NO_VALUE]
  · have h1 : (key.isEmpty || key.contains 0) = true := by
      by_cases he : key = []
      · simp [he]
      · have : 0 ∈ key := by simpa [he] using hv
        simp [this]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv), h1]
    rfl

/-- The value stored for the path `key` below `n`, or `none` if `key` contains `0`. -/
def contentsFrom (s : Cedar) (n : Nat) (key : List Nat) : Option Int :=
  if 0 ∈ key then none else (s.walk n key).bind s.termValue

/-- The specification of the prefix loop from node `n`, with positions offset by `i`. -/
def prefixSpec (s : Cedar) (n i : Nat) (q : List Nat) : List (Int × Nat) :=
  (List.range q.length).filterMap fun j => (s.contentsFrom n (q.take (j + 1))).map (·, i + j)

theorem prefixSpec_zero (n i : Nat) (cs : List Nat) : s.prefixSpec n i (0 :: cs) = [] := by
  unfold prefixSpec
  apply List.filterMap_eq_nil_iff.2
  intro j _
  simp [contentsFrom]

theorem prefixSpec_cons {c : Nat} (hc : c ≠ 0) (n i : Nat) (cs : List Nat) :
    s.prefixSpec n i (c :: cs) = match s.child n c with
      | none => []
      | some t => ((s.termValue t).map (·, i)).toList ++ s.prefixSpec t (i + 1) cs := by
  have hstep : ∀ j, s.contentsFrom n (List.take (j + 1) (c :: cs)) =
      match s.child n c with
      | none => none
      | some t => if j = 0 then s.termValue t else s.contentsFrom t (cs.take j) := by
    intro j
    simp only [contentsFrom, List.take_succ_cons, List.mem_cons, walk_cons]
    cases hch : s.child n c with
    | none => simp [Ne.symm hc]
    | some t =>
      cases j with
      | zero => simp [Ne.symm hc]
      | succ j =>
        simp only [Option.bind_some, Nat.add_one_ne_zero, ↓reduceIte]
        by_cases h0 : 0 ∈ cs.take (j + 1) <;> simp [h0, Ne.symm hc]
  unfold prefixSpec
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  simp only [hstep]
  cases s.child n c with
  | none => simp
  | some t =>
    simp only [↓reduceIte, Function.comp_def, Nat.succ_eq_add_one, Nat.add_one_ne_zero,
      Nat.add_zero]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    cases s.termValue t <;> simp

theorem prefixLoop_eq (hr : s.reduced = false) :
    ∀ (q : List Nat) (n i : Nat), s.prefixLoop n i q = s.prefixSpec n i q := by
  intro q
  induction q with
  | nil => intro n i; rfl
  | cons c cs ih =>
    intro n i
    by_cases hc : c = 0
    · subst hc
      rw [prefixSpec_zero]
      simp [prefixLoop]
    · rw [prefixSpec_cons hc]
      have hc' : (c == 0) = false := by simpa using hc
      unfold prefixLoop
      simp only [hc', Bool.false_eq_true, ↓reduceIte, hr, Bool.false_and]
      unfold child
      by_cases hch : (s.node (ixor (s.baseOf n) ↑c).toNat).check = ↑n
      · have hne : ((s.node (ixor (s.baseOf n) ↑c).toNat).check != ↑n) = false := by simp [hch]
        simp only [↓reduceIte, hch, ih]
        unfold termValue
        generalize (ixor (s.baseOf n) ↑c).toNat = t
        by_cases ht : (s.node (s.baseOf t).toNat).check = ↑t ∧
            (s.node (s.baseOf t).toNat).base ≠ NO_VALUE
        · have hb : ((s.node (s.baseOf t).toNat).check == ↑t &&
              (s.node (s.baseOf t).toNat).base != NO_VALUE) = true := by simpa using ht
          simp [ht]
        · have hb : ((s.node (s.baseOf t).toNat).check == ↑t &&
              (s.node (s.baseOf t).toNat).base != NO_VALUE) = false := by simpa using ht
          simp [ht, hb]
      · have hne : ((s.node (ixor (s.baseOf n) ↑c).toNat).check != ↑n) = true := by simp [hch]
        simp [hne, hch]

/-- **Common-prefix search** returns, in order of length, `(value, position of the last byte)`
for every stored key that is a prefix of the query, and nothing else. A `0x00` in the query ends
the search because no stored key contains it. -/
theorem commonPrefixSearch_eq (hr : s.reduced = false) (q : List Nat) :
    s.commonPrefixSearch q =
      (List.range q.length).filterMap fun j => (s.contents (q.take (j + 1))).map (·, j) := by
  unfold commonPrefixSearch
  rw [prefixLoop_eq hr]
  unfold prefixSpec
  cases q with
  | nil => rfl
  | cons a as =>
    congr 1
    funext j
    have hne : (a :: as).take (j + 1) ≠ [] := by simp
    simp only [contentsFrom, contents, ValidKey, Nat.zero_add]
    generalize (a :: as).take (j + 1) = k at hne ⊢
    by_cases h0 : 0 ∈ k
    · rw [ite_eq_left h0, ite_eq_right (fun h => h.2 h0)]
    · rw [ite_eq_right h0, ite_eq_left ⟨hne, h0⟩]

end Cedar
end Cedarwood
