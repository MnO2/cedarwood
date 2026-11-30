/-
# Predictive search: the unchecked indexing of `begin` and `next`

`common_prefix_predict` walks the subtree below the query's node with `begin` (descend along first
children to the leftmost node holding a value) and `next` (climb along parent links until a node
has a further sibling, then `begin` there). Both read `array` and `n_infos` with `get_unchecked`.
`BeginSafe`, `NextSafe` and `PredictLoopSafe` say that every such read is in bounds, every
`i32 → usize` conversion is of a nonnegative value, `p -= 1` does not underflow, and every loop
stops within its fuel (so the model's fuel bound is never what stops it). On every well-formed
state they hold for every call `common_prefix_predict` makes (`commonPrefixPredict_safe`).
-/
import Cedarwood.Conflict

namespace Cedarwood
namespace Cedar

/-! ## What the unchecked reads need -/

/-- Every unchecked access of `begin`'s descent loop, from node `frm` with label `c`, is in bounds,
and the loop stops within `fuel` iterations. -/
def BeginLoopSafe (s : Cedar) : Nat → Nat → Nat → Prop
  | 0, _, c => c = 0
  | fuel + 1, frm, c => c ≠ 0 → frm < s.array.size ∧ 0 ≤ ixor (s.baseOf frm) c ∧
      (ixor (s.baseOf frm) c).toNat < s.ninfos.size ∧
      BeginLoopSafe s fuel (ixor (s.baseOf frm) c).toNat (s.info (ixor (s.baseOf frm) c).toNat).child

/-- The label `begin` starts its descent with: the first child label, or for the root the label
after its own (it acts as its own terminal). -/
def beginLabel (s : Cedar) (frm : Nat) : Nat :=
  if frm = 0 then (s.info (ixor (s.baseOf 0) (s.info frm).child).toNat).sibling else (s.info frm).child

/-- Every unchecked access of `begin(frm, _)` is in bounds and its loop stops within its fuel. -/
def BeginSafe (s : Cedar) (frm : Nat) : Prop :=
  frm < s.ninfos.size ∧
  (frm = 0 → 0 < s.array.size ∧ 0 ≤ ixor (s.baseOf 0) (s.info 0).child ∧
    (ixor (s.baseOf 0) (s.info 0).child).toNat < s.ninfos.size) ∧
  (¬ (frm = 0 ∧ s.beginLabel frm = 0) →
    s.BeginLoopSafe (s.size + 1) frm (s.beginLabel frm) ∧
    (s.beginLoop (s.size + 1) frm (s.beginLabel frm) 0).1 < s.array.size ∧
    0 ≤ s.baseOf (s.beginLoop (s.size + 1) frm (s.beginLabel frm) 0).1 ∧
    (s.baseOf (s.beginLoop (s.size + 1) frm (s.beginLabel frm) 0).1).toNat < s.array.size)

/-- Every unchecked access of `next`'s climb is in bounds, `p - 1` does not underflow, and the
climb stops within `fuel` iterations. -/
def NextUpSafe (s : Cedar) (root : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, frm, c, _ => ¬ (c = 0 ∧ frm ≠ root)
  | fuel + 1, frm, c, p => c = 0 → frm ≠ root →
      frm < s.ninfos.size ∧ frm < s.array.size ∧ 0 ≤ (s.node frm).check ∧ 1 ≤ p ∧
      NextUpSafe s root fuel (s.node frm).check.toNat (s.info frm).sibling (p - 1)

/-- Every unchecked access of `next(frm, p, root)` is in bounds, including the `begin` it calls. -/
def NextSafe (s : Cedar) (frm p root : Nat) : Prop :=
  frm < s.array.size ∧ 0 ≤ s.baseOf frm ∧ (s.baseOf frm).toNat < s.ninfos.size ∧
  s.NextUpSafe root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p ∧
  ((s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.1 ≠ 0 →
    (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).1 < s.array.size ∧
    0 ≤ ixor (s.baseOf (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).1)
      (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.1 ∧
    s.BeginSafe (ixor (s.baseOf (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).1)
      (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.1).toNat)

/-- Every `next` call of the predictive iterator is safe, for its first `fuel` results. -/
def PredictLoopSafe (s : Cedar) (root : Nat) : Nat → Option Int × Nat × Nat → Prop
  | 0, _ => True
  | _ + 1, (none, _, _) => True
  | fuel + 1, (some _, frm, p) => s.NextSafe frm p root ∧ PredictLoopSafe s root fuel (s.next frm p root)

/-! ## Chains of a well-formed trie -/

/-- The root or a branch. -/
def FB (s : Cedar) (u : Nat) : Prop := u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)

theorem nextOf_mem : ∀ (L : List Nat) (z : Nat), nextOf L z = 0 ∨ nextOf L z ∈ L
  | [], _ => Or.inl rfl
  | a :: rest, z => by
    unfold nextOf
    split
    · cases rest with
      | nil => exact Or.inl rfl
      | cons b rest => exact Or.inr (by simp)
    · rcases nextOf_mem rest z with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem a h)

section Chains
variable {s : Cedar}

theorem FB.fb {u : Nat} (hu : s.FB u) : u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u ∧ none ≠ some u) :=
  hu.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩)

theorem FB.chain (h : s.TrieOK) {u : Nat} (hu : s.FB u) : s.ChainOK u := by
  rcases hu with rfl | ⟨h1, h2⟩
  · exact h.rootChain
  · exact (h.branch u h1 h2 (by simp)).2.2

theorem FB.lt (ha : s.AllocOK) {u : Nat} (hu : s.FB u) : u < s.size := by
  rcases hu with rfl | ⟨h1, _⟩
  · have := ha.shape.sizeLo; omega
  · exact h1.2.1

theorem FB.baseOf (h : s.TrieOK) (ha : s.AllocOK) {u : Nat} (hu : s.FB u) : s.baseOf u = (s.bse u : Int) := by
  rw [baseOf_default s h.reduced]; exact bse_cast (h.fb_base ha hu.fb).1

/-- The label after `z` in the chain of `u` is `0` (the end) or another nonzero child label. -/
theorem FB.next_label (h : s.TrieOK) {u z : Nat} (hu : s.FB u) (hz : z < 256) (hk : s.Kid u z) :
    (s.info (s.bse u ^^^ z)).sibling = 0 ∨
      ((s.info (s.bse u ^^^ z)).sibling ≠ 0 ∧ (s.info (s.bse u ^^^ z)).sibling < 256 ∧
        s.Kid u (s.info (s.bse u ^^^ z)).sibling) := by
  obtain ⟨rest, ht, hnd, h256, hmem⟩ := hu.chain h
  have hzm := (hmem z hz).2 hk
  rw [← ht.nextOf_eq hnd z hzm]
  rcases nextOf_mem ((s.info u).child :: rest) z with h0 | h1
  · exact Or.inl h0
  · by_cases h0 : nextOf ((s.info u).child :: rest) z = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h256 _ h1, (hmem _ (h256 _ h1)).1 h1⟩

/-- The first label of a chain is a child label. -/
theorem FB.head_label (h : s.TrieOK) {u : Nat} (hu : s.FB u) :
    (s.info u).child < 256 ∧ s.Kid u (s.info u).child := by
  obtain ⟨rest, _, _, h256, hmem⟩ := hu.chain h
  have h1 := h256 _ List.mem_cons_self
  exact ⟨h1, (hmem _ h1).1 List.mem_cons_self⟩

/-- A nonzero child label leads to a branch. -/
theorem FB.kid (h : s.TrieOK) (ha : s.AllocOK) {u l : Nat} (hu : s.FB u) (hl : l < 256) (hl0 : l ≠ 0)
    (hk : s.Kid u l) :
    s.child u l = some (s.bse u ^^^ l) ∧ s.FB (s.bse u ^^^ l) ∧ s.bse u ^^^ l ≠ 0 := by
  have hb := (h.fb_base ha hu.fb).1
  have hk' : (s.node (s.bse u ^^^ l)).check = u := by
    rcases hk with ⟨_, h0⟩ | hk
    · exact absurd h0 hl0
    · exact hk
  have hch : s.child u l = some (s.bse u ^^^ l) := by rw [child_of_base h.reduced hb, ite_eq_left hk']
  obtain ⟨h1, _, h3, _, _⟩ := h.child_some ha hch hl
  exact ⟨hch, Or.inr ⟨h1, fun ht => hl0 (h3 ▸ ht.2)⟩, h1.1⟩

/-- How deep a node reached from the root can be. -/
theorem FB.depth (h : s.TrieOK) (ha : s.AllocOK) {u : Nat} (hu : s.FB u) {P : List Nat}
    (hw : s.walk 0 P = some u) : P.length ≤ s.size := by
  rcases hu with rfl | ⟨h1, _⟩
  · rw [walk_inj ha.rootCheck P hw (show s.walk 0 [] = some 0 from rfl)]; simp
  · exact h.walk_length ha hw h1

end Chains

/-! ## `begin` -/

/-- **`begin`'s descent**: from a node at depth `|P|` with a label that is `0` or a child label, every
read is in bounds and the loop stops within its fuel, at a branch holding a value (its chain starts
with the terminal label) reached by nonzero labels — or at once, if the label is `0`. -/
theorem beginLoop_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) :
    ∀ (fuel frm c p : Nat) (P : List Nat), s.walk 0 P = some frm → s.FB frm →
      (c = 0 ∨ (c ≠ 0 ∧ c < 256 ∧ s.Kid frm c)) → s.size ≤ P.length + fuel →
      s.BeginLoopSafe fuel frm c ∧
      ∃ R, s.walk frm R = some (s.beginLoop fuel frm c p).1 ∧ 0 ∉ R ∧
        (s.beginLoop fuel frm c p).2 = p + R.length ∧ s.FB (s.beginLoop fuel frm c p).1 ∧
        ((R = [] ∧ c = 0) ∨ (R ≠ [] ∧ (s.info (s.beginLoop fuel frm c p).1).child = 0 ∧
          (s.beginLoop fuel frm c p).1 ≠ 0))
  | 0, frm, c, p, P, hw, hfb, hc, hf => by
    have hc0 : c = 0 := by
      rcases hc with hc | ⟨hc0, hc256, hk⟩
      · exact hc
      · exfalso
        obtain ⟨hch, hfb', _⟩ := hfb.kid h ha hc256 hc0 hk
        have := hfb'.depth h ha (show s.walk 0 (P ++ [c]) = some (s.bse frm ^^^ c) by
          rw [walk_snoc, hw]; simpa using hch)
        simp at this; omega
    exact ⟨hc0, [], rfl, by simp, by simp [beginLoop], hfb, Or.inl ⟨rfl, hc0⟩⟩
  | fuel + 1, frm, c, p, P, hw, hfb, hc, hf => by
    by_cases hc0 : c = 0
    · subst hc0
      have he : s.beginLoop (fuel + 1) frm 0 p = (frm, p) := by simp [beginLoop]
      rw [he]
      exact ⟨fun h' => absurd rfl h', [], rfl, by simp, by simp, hfb, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨_, hc256, hk⟩ := hc.resolve_left hc0
      obtain ⟨hch, hfb', hv0⟩ := hfb.kid h ha hc256 hc0 hk
      have hbase := hfb.baseOf h ha
      have hx : (ixor (s.baseOf frm) c).toNat = s.bse frm ^^^ c := by
        rw [hbase, ixor_ofNat, Int.toNat_natCast]
      have hcb : (c == 0) = false := by simpa using hc0
      have he : s.beginLoop (fuel + 1) frm c p =
          s.beginLoop fuel (s.bse frm ^^^ c) (s.info (s.bse frm ^^^ c)).child (p + 1) := by
        simp only [beginLoop, hcb, Bool.false_eq_true, ↓reduceIte]; rw [hx]
      have hw' : s.walk 0 (P ++ [c]) = some (s.bse frm ^^^ c) := by rw [walk_snoc, hw]; simpa using hch
      have hhd := hfb'.head_label h
      have hc' : (s.info (s.bse frm ^^^ c)).child = 0 ∨ ((s.info (s.bse frm ^^^ c)).child ≠ 0 ∧
          (s.info (s.bse frm ^^^ c)).child < 256 ∧ s.Kid (s.bse frm ^^^ c) (s.info (s.bse frm ^^^ c)).child) := by
        by_cases h0 : (s.info (s.bse frm ^^^ c)).child = 0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, hhd.1, hhd.2⟩
      obtain ⟨ih1, R, ih2, ih3, ih4, ih5, ih6⟩ :=
        beginLoop_spec h ha fuel _ _ (p + 1) (P ++ [c]) hw' hfb' hc' (by simp; omega)
      rw [he]
      refine ⟨fun _ => ⟨ha.shape.lt_array (hfb.lt ha), by rw [hbase]; exact ixor_nonneg' (Int.natCast_nonneg _) c,
        by rw [hx]; exact ha.shape.lt_ninfos (xor_lt_size (h.fb_base ha hfb.fb).2.2.1 ha.shape.sizeMod hc256),
        by rw [hx]; exact ih1⟩, c :: R, by rw [walk_cons, hch]; simpa using ih2, ?_, by rw [ih4]; simp; omega,
        ih5, Or.inr ⟨by simp, ?_, ?_⟩⟩
      · intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · exact hc0 hm.symm
        · exact ih3 hm
      · rcases ih6 with ⟨rfl, h0⟩ | ⟨_, h0, _⟩
        · simp at ih2; rw [← ih2]; exact h0
        · exact h0
      · rcases ih6 with ⟨rfl, _⟩ | ⟨_, _, h0⟩
        · simp at ih2; rw [← ih2]; exact hv0
        · exact h0

theorem begin_eq (s : Cedar) (hr : s.reduced = false) (frm p : Nat) :
    s.begin frm p = if frm = 0 ∧ s.beginLabel frm = 0 then (none, frm, p)
      else (some (s.node (s.baseOf (s.beginLoop (s.size + 1) frm (s.beginLabel frm) p).1).toNat).base,
        (s.beginLoop (s.size + 1) frm (s.beginLabel frm) p).1, (s.beginLoop (s.size + 1) frm (s.beginLabel frm) p).2) := by
  unfold begin beginLabel
  by_cases h0 : frm = 0
  · subst h0; simp [hr]
  · simp [h0, hr]

/-- What `begin` returns: nothing (only for the root without children), or a value at a branch
whose chain starts with the terminal label, reached by nonzero labels. -/
def BeginResult (s : Cedar) (frm p : Nat) (r : Option Int × Nat × Nat) : Prop :=
  ∃ R, s.walk frm R = some r.2.1 ∧ 0 ∉ R ∧ r.2.2 = p + R.length ∧ r.2.1 ≠ 0 ∧ s.FB r.2.1 ∧
    (s.info r.2.1).child = 0 ∧ r.1 = some (s.node (s.baseOf r.2.1).toNat).base

/-- **`begin` is safe**, and finds a value below any branch. -/
theorem begin_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {frm : Nat} (hfb : s.FB frm)
    {P : List Nat} (hw : s.walk 0 P = some frm) (p : Nat) :
    s.BeginSafe frm ∧ ((frm = 0 ∧ s.beginLabel frm = 0 ∧ s.begin frm p = (none, frm, p)) ∨
      s.BeginResult frm p (s.begin frm p)) := by
  have hr := h.reduced
  have hroot : (s.info 0).child = 0 := h.rootChild
  have hb0 : s.baseOf 0 = 0 := by rw [FB.baseOf h ha (u := 0) (Or.inl rfl), bse_zero h]; rfl
  -- the starting label is `0` or a child label
  have hlab : s.beginLabel frm = 0 ∨ (s.beginLabel frm ≠ 0 ∧ s.beginLabel frm < 256 ∧ s.Kid frm (s.beginLabel frm)) := by
    unfold beginLabel
    by_cases h0 : frm = 0
    · subst h0
      rw [ite_eq_left rfl, hb0, hroot]
      simp only [Int.natCast_zero, ixor_zero, Int.toNat_zero]
      have := FB.next_label h (u := 0) (z := 0) (Or.inl rfl) (by decide) (Or.inl ⟨rfl, rfl⟩)
      rw [bse_zero h] at this
      exact this
    · rw [ite_eq_right h0]
      have := hfb.head_label h
      by_cases hc : (s.info frm).child = 0
      · exact Or.inl hc
      · exact Or.inr ⟨hc, this⟩
  refine ⟨⟨ha.shape.lt_ninfos (hfb.lt ha), fun h0 => ?_, fun hne => ?_⟩, ?_⟩
  · subst h0
    refine ⟨ha.shape.lt_array (by have := ha.shape.sizeLo; omega), by rw [hb0, hroot]; simp, ?_⟩
    rw [hb0, hroot]; simp only [Int.natCast_zero, ixor_zero, Int.toNat_zero]
    exact ha.shape.lt_ninfos (by have := ha.shape.sizeLo; omega)
  · obtain ⟨l1, R, l2, _, _, l5, _⟩ := beginLoop_spec h ha (s.size + 1) frm (s.beginLabel frm) 0 P hw hfb hlab
      (by omega)
    refine ⟨l1, ha.shape.lt_array (l5.lt ha), by rw [l5.baseOf h ha]; exact Int.natCast_nonneg _, ?_⟩
    rw [l5.baseOf h ha, Int.toNat_natCast]
    exact ha.shape.lt_array (h.fb_base ha l5.fb).2.2.1
  · rw [begin_eq s hr]
    by_cases hne : frm = 0 ∧ s.beginLabel frm = 0
    · exact Or.inl ⟨hne.1, hne.2, by rw [ite_eq_left hne]⟩
    · right
      rw [ite_eq_right hne]
      obtain ⟨_, R, l2, l3, l4, l5, l6⟩ := beginLoop_spec h ha (s.size + 1) frm (s.beginLabel frm) p P hw hfb hlab
        (by omega)
      refine ⟨R, l2, l3, l4, ?_, l5, ?_, rfl⟩
      · rcases l6 with ⟨rfl, hc0⟩ | ⟨_, _, h0⟩
        · simp at l2; rw [← l2]; exact fun h0 => hne ⟨h0, hc0⟩
        · exact h0
      · rcases l6 with ⟨rfl, hc0⟩ | ⟨_, h0, _⟩
        · simp at l2; rw [← l2]
          have hf0 : frm ≠ 0 := fun h0 => hne ⟨h0, hc0⟩
          unfold beginLabel at hc0; rwa [ite_eq_right hf0] at hc0
        · exact h0

/-! ## `next` -/

/-- **`next`'s climb**: from a node at path `Q` below `root` with a label that is `0` or a child
label, every read is in bounds, `p - 1` does not underflow, and the climb stops within its fuel, at
an ancestor (on a prefix of `Q`) with a child label, or at `root`. -/
theorem nextUp_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root : Nat} :
    ∀ (fuel frm c p : Nat) (Q : List Nat), s.walk root Q = some frm → 0 ∉ Q → Q.length = p → p < fuel →
      s.FB frm → (c = 0 ∨ (c ≠ 0 ∧ c < 256 ∧ s.Kid frm c)) →
      s.NextUpSafe root fuel frm c p ∧
      ∃ Q', Q' <+: Q ∧ s.walk root Q' = some (s.nextUp root fuel frm c p).1 ∧
        Q'.length = (s.nextUp root fuel frm c p).2.2 ∧ s.FB (s.nextUp root fuel frm c p).1 ∧
        ((s.nextUp root fuel frm c p).2.1 = 0 ∨ ((s.nextUp root fuel frm c p).2.1 ≠ 0 ∧
          (s.nextUp root fuel frm c p).2.1 < 256 ∧
          s.Kid (s.nextUp root fuel frm c p).1 (s.nextUp root fuel frm c p).2.1)) ∧
        ((s.nextUp root fuel frm c p).2.1 = 0 → (s.nextUp root fuel frm c p).1 = root)
  | 0, _, _, _, _, _, _, _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | fuel + 1, frm, c, p, Q, hw, hQ0, hQl, hp, hfb, hc => by
    by_cases hstep : c = 0 ∧ frm ≠ root
    · obtain ⟨hc0, hne⟩ := hstep
      have hcond : (c == 0 && frm != root) = true := by simp [hc0, hne]
      have he : s.nextUp root (fuel + 1) frm c p =
          s.nextUp root fuel (s.node frm).check.toNat (s.info frm).sibling (p - 1) := by
        simp only [nextUp, hcond, ↓reduceIte]
      have hQne : Q ≠ [] := by rintro rfl; simp at hw; exact hne hw.symm
      obtain ⟨Q', d, rfl⟩ : ∃ Q' d, Q = Q' ++ [d] :=
        ⟨Q.dropLast, Q.getLast hQne, (List.dropLast_concat_getLast hQne).symm⟩
      rw [walk_snoc] at hw
      cases hq : s.walk root Q' with
      | none => rw [hq] at hw; cases hw
      | some q =>
        rw [hq] at hw; simp only [Option.bind_some] at hw
        have hck := child_check hw
        have hf0 : frm ≠ 0 := by intro e; rw [e, ha.rootCheck] at hck; omega
        have hfo : s.Occ frm := (hfb.resolve_left hf0).1
        have hpq : s.par frm = q := check_eq_par hck
        have hqfb : s.FB q := by
          rcases (h.parent frm hfo).1 with h0 | h1
          · rw [hpq] at h0; exact Or.inl h0
          · rw [hpq] at h1; exact Or.inr h1
        have hfrm : frm = s.bse q ^^^ d := by
          rw [child_eq hw, hqfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
        have hl : s.lab frm = d := by
          simp only [lab, hpq]; rw [hfrm, Nat.xor_comm, xor_cancel_left]
        have hd : d < 256 := by have := (h.parent frm hfo).2; omega
        have hkd : s.Kid q d := by have := h.kid_par ha hfo; rwa [hpq, hl] at this
        have hsib := hqfb.next_label h hd hkd
        rw [← hfrm] at hsib
        have hpar : (s.node frm).check.toNat = q := by rw [hck, Int.toNat_natCast]
        rw [hpar] at he
        have hQl' : Q'.length = p - 1 := by simp at hQl; omega
        obtain ⟨ih1, Q'', ih2, ih3, ih4, ih5, ih6, ih7⟩ := nextUp_spec h ha fuel q (s.info frm).sibling (p - 1) Q' hq
          (fun h0 => hQ0 (List.mem_append_left _ h0)) hQl' (by simp at hQl; omega) hqfb hsib
        refine ⟨fun _ _ => ⟨ha.shape.lt_ninfos hfo.2.1, ha.shape.lt_array hfo.2.1, hfo.2.2,
          by simp at hQl; omega, by rw [hpar]; exact ih1⟩, ?_⟩
        rw [he]
        exact ⟨Q'', ih2.trans (List.prefix_append _ _), ih3, ih4, ih5, ih6, ih7⟩
    · have hcond : (c == 0 && frm != root) = false := by
        by_cases hc0 : c = 0
        · have : frm = root := Classical.byContradiction fun hne => hstep ⟨hc0, hne⟩
          simp [hc0, this]
        · simp [hc0]
      have he : s.nextUp root (fuel + 1) frm c p = (frm, c, p) := by
        simp only [nextUp, hcond, Bool.false_eq_true, ↓reduceIte]
      rw [he]
      exact ⟨fun hc0 hne => absurd ⟨hc0, hne⟩ hstep, Q, List.prefix_refl Q, hw, hQl, hfb, hc,
        fun hc0 => Classical.byContradiction fun hne => hstep ⟨hc0, hne⟩⟩

theorem next_eq (s : Cedar) (hr : s.reduced = false) (frm p root : Nat) :
    s.next frm p root =
      if (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.1 ≠ 0 then
        s.begin (ixor (s.baseOf (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).1)
          (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.1).toNat
          ((s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.2 + 1)
      else (none, (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).1,
        (s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p).2.2) := by
  unfold next
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  generalize s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p = r
  obtain ⟨a, b, c⟩ := r
  by_cases hb : b = 0 <;> simp [hb]

/-- A cursor of the predictive iterator: a branch holding a value (its chain starts with the
terminal label), at depth `p` below `root` along nonzero labels. -/
def Cursor (s : Cedar) (root frm p : Nat) : Prop :=
  frm ≠ 0 ∧ s.FB frm ∧ (s.info frm).child = 0 ∧ ∃ Q, s.walk root Q = some frm ∧ 0 ∉ Q ∧ Q.length = p

/-- A state of the predictive iterator: finished, or a value at a cursor. -/
def IterState (s : Cedar) (root : Nat) (r : Option Int × Nat × Nat) : Prop :=
  r.1 = none ∨ (r.1.isSome ∧ s.Cursor root r.2.1 r.2.2)

theorem Cursor.of_begin {s : Cedar} {root frm p : Nat} {Q : List Nat} (hw : s.walk root Q = some frm)
    (hQ0 : 0 ∉ Q) (hQl : Q.length = p) {p' : Nat} {r : Option Int × Nat × Nat}
    (hr : s.BeginResult frm p' r) (hp' : p' = p) : s.IterState root r := by
  obtain ⟨R, r1, r2, r3, r4, r5, r6, r7⟩ := hr
  refine Or.inr ⟨by rw [r7]; rfl, r4, r5, r6, Q ++ R, by rw [walk_append, hw]; simpa using r1, ?_, ?_⟩
  · intro hm; rcases List.mem_append.1 hm with hm | hm
    · exact hQ0 hm
    · exact r2 hm
  · rw [r3, List.length_append, hQl, hp']

/-- **`next` is safe** at every cursor, and returns a cursor or the end. -/
theorem next_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root : Nat} {P : List Nat}
    (hP : s.walk 0 P = some root) {frm p : Nat} (hcur : s.Cursor root frm p) :
    s.NextSafe frm p root ∧ s.IterState root (s.next frm p root) := by
  obtain ⟨hf0, hfb, hch0, Q, hwQ, hQ0, hQl⟩ := hcur
  have hbase := hfb.baseOf h ha
  have hbt : (s.baseOf frm).toNat = s.bse frm ^^^ 0 := by rw [hbase, Int.toNat_natCast, Nat.xor_zero]
  -- the label after the terminal
  have hc0 : (s.info (s.baseOf frm).toNat).sibling = 0 ∨ ((s.info (s.baseOf frm).toNat).sibling ≠ 0 ∧
      (s.info (s.baseOf frm).toNat).sibling < 256 ∧ s.Kid frm (s.info (s.baseOf frm).toNat).sibling) := by
    rw [hbt]
    have hk := (hfb.head_label h).2
    rw [hch0] at hk
    exact hfb.next_label h (by decide) hk
  have hdepth : p < s.size + 1 := by
    have hw' : s.walk 0 (P ++ Q) = some frm := by rw [walk_append, hP]; simpa using hwQ
    have := hfb.depth h ha hw'
    simp at this; omega
  obtain ⟨n1, Q', n2, n3, n4, n5, n6, n7⟩ :=
    nextUp_spec h ha (root := root) (s.size + 1) frm _ p Q hwQ hQ0 hQl hdepth hfb hc0
  generalize hR : s.nextUp root (s.size + 1) frm (s.info (s.baseOf frm).toNat).sibling p = r at n3 n4 n5 n6 n7
  obtain ⟨frm', c', p'⟩ := r
  simp only at n3 n4 n5 n6 n7
  -- the child that `begin` starts from
  have hchild : c' ≠ 0 → s.child frm' c' = some (s.bse frm' ^^^ c') ∧ s.FB (s.bse frm' ^^^ c') ∧
      s.bse frm' ^^^ c' ≠ 0 ∧ (ixor (s.baseOf frm') c').toNat = s.bse frm' ^^^ c' ∧ 0 ≤ ixor (s.baseOf frm') c' ∧
      s.walk 0 (P ++ (Q' ++ [c'])) = some (s.bse frm' ^^^ c') := by
    intro hc'
    obtain ⟨_, hc256, hk⟩ := n6.resolve_left hc'
    obtain ⟨k1, k2, k3⟩ := n5.kid h ha hc256 hc' hk
    refine ⟨k1, k2, k3, by rw [n5.baseOf h ha, ixor_ofNat, Int.toNat_natCast],
      by rw [n5.baseOf h ha]; exact ixor_nonneg' (Int.natCast_nonneg _) c', ?_⟩
    rw [walk_append, hP]; simp only [Option.bind_some]; rw [walk_snoc, n3]; simpa using k1
  refine ⟨⟨ha.shape.lt_array (hfb.lt ha), by rw [hbase]; exact Int.natCast_nonneg _,
    by rw [hbt]; exact ha.shape.lt_ninfos (xor_lt_size (h.fb_base ha hfb.fb).2.2.1 ha.shape.sizeMod (by decide)),
    n1, ?_⟩, ?_⟩
  · rw [hR]; intro hc'
    obtain ⟨_, k2, _, k4, k5, k6⟩ := hchild hc'
    refine ⟨ha.shape.lt_array (n5.lt ha), k5, ?_⟩
    rw [k4]; exact (begin_spec h ha k2 k6 0).1
  · rw [next_eq s h.reduced, hR]
    by_cases hc' : c' = 0
    · simp only [hc', ne_eq, not_true_eq_false, ↓reduceIte]; exact Or.inl rfl
    · simp only [ne_eq, hc', not_false_eq_true, ↓reduceIte]
      obtain ⟨k1, k2, k3, k4, _, k6⟩ := hchild hc'
      rw [k4]
      rcases (begin_spec h ha k2 k6 (p' + 1)).2 with ⟨h0, _⟩ | hres
      · exact absurd h0 k3
      · have hwv : s.walk root (Q' ++ [c']) = some (s.bse frm' ^^^ c') := by rw [walk_snoc, n3]; simpa using k1
        refine Cursor.of_begin hwv ?_ (by simp [n4]) hres rfl
        intro hm; rcases List.mem_append.1 hm with hm | hm
        · exact hQ0 (n2.subset hm)
        · simp at hm; exact hc' hm.symm

/-- Every `next` call of the iterator, from any state it can reach, is safe. -/
theorem predictLoop_safe {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root : Nat} {P : List Nat}
    (hP : s.walk 0 P = some root) :
    ∀ (fuel : Nat) (r : Option Int × Nat × Nat), s.IterState root r → s.PredictLoopSafe root fuel r
  | 0, _, _ => trivial
  | fuel + 1, (none, _, _), _ => trivial
  | fuel + 1, (some _, frm, p), hr => by
    have hcur : s.Cursor root frm p := by
      rcases hr with h1 | ⟨_, h2⟩
      · cases h1
      · exact h2
    obtain ⟨n1, n2⟩ := next_spec h ha hP hcur
    exact ⟨n1, predictLoop_safe h ha hP fuel _ n2⟩

/-- **The unchecked indexing of predictive search is sound**: on every well-formed state, for every
query without `0x00`, `find` is safe, and when the query's node exists, `begin` and every later
`next` call of the iterator is safe (each loop stopping within its fuel). -/
theorem commonPrefixPredict_safe {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat}
    (hk : 0 ∉ key) (hb : Bytes key) :
    s.FindSafe key 0 ∧ ∀ root, s.walk 0 key = some root →
      s.BeginSafe root ∧ ∀ fuel, s.PredictLoopSafe root fuel (s.begin root 0) := by
  refine ⟨find_safe (h.safeInv ha) hk hb, fun root hw => ?_⟩
  have hfb : s.FB root := h.walk_fb ha hw hb hk
  obtain ⟨b1, b2⟩ := begin_spec h ha hfb hw 0
  refine ⟨b1, fun fuel => predictLoop_safe h ha hw fuel _ ?_⟩
  rcases b2 with ⟨_, _, he⟩ | hres
  · left; rw [he]
  · exact Cursor.of_begin (Q := []) rfl (by simp) rfl hres (by simp)

end Cedar
end Cedarwood
