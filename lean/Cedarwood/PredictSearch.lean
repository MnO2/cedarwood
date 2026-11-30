/-
# Predictive search reports exactly the stored extensions

`common_prefix_predict(key)` finds the query's node `root`, then calls `begin` once and `next` until
it returns nothing. `commonPrefixPredict_spec` proves that on every well-formed state it reports,
for exactly the stored keys `key ++ R` (each once), the value and the length of `R`.

The traversal keeps no stack: `next` climbs parent links until a node has a further sibling. The
proof (`predict_sub`) shows by induction on the height of a node `v` below `root` that iterating
`next` from `begin v` reports exactly the values below `v`, and that the call after the last of them
is the climb out of `v` (`contState root v 0`), which continues with `v`'s next sibling or ends at
`root`. Within a node, the children are handled one sibling-chain step at a time (`predict_chain`).
-/
import Cedarwood.Entries

namespace Cedarwood
namespace Cedar

/-! ## The steps of the traversal -/

/-- The rest of `next` after its first read: climb from `x` with pending label `c`, then descend. -/
def contState (s : Cedar) (root x c p : Nat) : Option Int × Nat × Nat :=
  if (s.nextUp root (s.size + 1) x c p).2.1 ≠ 0 then
    s.begin (ixor (s.baseOf (s.nextUp root (s.size + 1) x c p).1) (s.nextUp root (s.size + 1) x c p).2.1).toNat
      ((s.nextUp root (s.size + 1) x c p).2.2 + 1)
  else (none, (s.nextUp root (s.size + 1) x c p).1, (s.nextUp root (s.size + 1) x c p).2.2)

theorem next_contState (s : Cedar) (hr : s.reduced = false) (frm p root : Nat) :
    s.next frm p root = s.contState root frm (s.info (s.baseOf frm).toNat).sibling p := by
  rw [next_eq s hr]; rfl

/-- A node below `root`, other than `root`, has its parent below `root` too. -/
theorem walk_parent {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root x : Nat} {Q : List Nat}
    (hw : s.walk root Q = some x) (hx : x ≠ root) (hfb : s.FB x) :
    ∃ Q' d, Q = Q' ++ [d] ∧ s.walk root Q' = some (s.node x).check.toNat ∧ s.Occ x ∧
      s.FB (s.node x).check.toNat ∧ x = s.bse (s.node x).check.toNat ^^^ d ∧ d < 256 ∧
      s.Kid (s.node x).check.toNat d := by
  have hQne : Q ≠ [] := by rintro rfl; simp at hw; exact hx hw.symm
  obtain ⟨Q', d, rfl⟩ : ∃ Q' d, Q = Q' ++ [d] :=
    ⟨Q.dropLast, Q.getLast hQne, (List.dropLast_concat_getLast hQne).symm⟩
  rw [walk_snoc] at hw
  cases hq : s.walk root Q' with
  | none => rw [hq] at hw; cases hw
  | some q =>
    rw [hq] at hw; simp only [Option.bind_some] at hw
    have hck := child_check hw
    have hf0 : x ≠ 0 := by intro e; rw [e, ha.rootCheck] at hck; omega
    have hfo : s.Occ x := (hfb.resolve_left hf0).1
    have hpq : s.par x = q := check_eq_par hck
    have hpar : (s.node x).check.toNat = q := by rw [hck, Int.toNat_natCast]
    have hqfb : s.FB q := by
      rcases (h.parent x hfo).1 with h0 | h1
      · rw [hpq] at h0; exact Or.inl h0
      · rw [hpq] at h1; exact Or.inr h1
    have hfrm : x = s.bse q ^^^ d := by rw [child_eq hw, hqfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
    have hl : s.lab x = d := by simp only [lab, hpq]; rw [hfrm, Nat.xor_comm, xor_cancel_left]
    have hd : d < 256 := by have := (h.parent x hfo).2; omega
    have hkd : s.Kid q d := by have := h.kid_par ha hfo; rwa [hpq, hl] at this
    rw [hpar]
    exact ⟨Q', d, rfl, hq, hfo, hqfb, hfrm, hd, hkd⟩

/-- The climb does not depend on its fuel, once that exceeds the depth below `root`. -/
theorem nextUp_fuel {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root : Nat} :
    ∀ (f1 f2 x c q : Nat) (Q : List Nat), s.walk root Q = some x → Q.length = q → s.FB x →
      q < f1 → q < f2 → s.nextUp root f1 x c q = s.nextUp root f2 x c q
  | 0, _, _, _, _, _, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, x, c, q, Q, hw, hQl, hfb, h1, h2 => by
    by_cases hstep : c = 0 ∧ x ≠ root
    · have hcond : (c == 0 && x != root) = true := by simp [hstep.1, hstep.2]
      simp only [nextUp, hcond, ↓reduceIte]
      obtain ⟨Q', d, rfl, hq, _, hqfb, _, _, _⟩ := walk_parent h ha hw hstep.2 hfb
      simp at hQl
      exact nextUp_fuel h ha f1 f2 _ _ (q - 1) Q' hq (by omega) hqfb (by omega) (by omega)
    · have hcond : (c == 0 && x != root) = false := by
        by_cases hc0 : c = 0
        · have : x = root := Classical.byContradiction fun hne => hstep ⟨hc0, hne⟩
          simp [hc0, this]
        · simp [hc0]
      simp only [nextUp, hcond, Bool.false_eq_true, ↓reduceIte]

theorem beginLoop_zero_label (s : Cedar) : ∀ (f frm p : Nat), s.beginLoop f frm 0 p = (frm, p)
  | 0, _, _ => rfl
  | _ + 1, _, _ => by simp [beginLoop]

/-- The descent does not depend on its fuel, once that exceeds the height. -/
theorem beginLoop_fuel {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) :
    ∀ (f1 f2 frm c p : Nat) (P : List Nat), s.walk 0 P = some frm → s.FB frm →
      (c = 0 ∨ (c ≠ 0 ∧ c < 256 ∧ s.Kid frm c)) → s.size ≤ P.length + f1 → s.size ≤ P.length + f2 →
      s.beginLoop f1 frm c p = s.beginLoop f2 frm c p
  | 0, 0, _, _, _, _, _, _, _, _, _ => rfl
  | 0, _ + 1, frm, c, p, P, hw, hfb, hc, h1, _ => by
    have hc0 : c = 0 := (beginLoop_spec h ha 0 frm c p P hw hfb hc h1).1
    subst hc0; rw [beginLoop_zero_label, beginLoop_zero_label]
  | _ + 1, 0, frm, c, p, P, hw, hfb, hc, _, h2 => by
    have hc0 : c = 0 := (beginLoop_spec h ha 0 frm c p P hw hfb hc h2).1
    subst hc0; rw [beginLoop_zero_label, beginLoop_zero_label]
  | f1 + 1, f2 + 1, frm, c, p, P, hw, hfb, hc, h1, h2 => by
    by_cases hc0 : c = 0
    · subst hc0; rw [beginLoop_zero_label, beginLoop_zero_label]
    · obtain ⟨_, hc256, hk⟩ := hc.resolve_left hc0
      obtain ⟨hch, hfb', _⟩ := hfb.kid h ha hc256 hc0 hk
      have hx : (ixor (s.baseOf frm) c).toNat = s.bse frm ^^^ c := by
        rw [hfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
      have hcb : (c == 0) = false := by simpa using hc0
      simp only [beginLoop, hcb, Bool.false_eq_true, ↓reduceIte]
      rw [hx]
      have hw' : s.walk 0 (P ++ [c]) = some (s.bse frm ^^^ c) := by rw [walk_snoc, hw]; simpa using hch
      have hhd := hfb'.head_label h
      have hc' : (s.info (s.bse frm ^^^ c)).child = 0 ∨ ((s.info (s.bse frm ^^^ c)).child ≠ 0 ∧
          (s.info (s.bse frm ^^^ c)).child < 256 ∧ s.Kid (s.bse frm ^^^ c) (s.info (s.bse frm ^^^ c)).child) := by
        by_cases h0 : (s.info (s.bse frm ^^^ c)).child = 0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, hhd.1, hhd.2⟩
      exact beginLoop_fuel h ha f1 f2 _ _ (p + 1) (P ++ [c]) hw' hfb' hc' (by simp; omega) (by simp; omega)

theorem beginLabel_of_ne {s : Cedar} {v : Nat} (hv : v ≠ 0) : s.beginLabel v = (s.info v).child := by
  unfold beginLabel; rw [ite_eq_right hv]

/-- The first label `begin` follows is `0` or a child label. -/
theorem beginLabel_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {v : Nat} (hfb : s.FB v) :
    s.beginLabel v = 0 ∨ (s.beginLabel v ≠ 0 ∧ s.beginLabel v < 256 ∧ s.Kid v (s.beginLabel v)) := by
  have hb0 : s.baseOf 0 = 0 := by rw [FB.baseOf h ha (u := 0) (Or.inl rfl), bse_zero h]; rfl
  unfold beginLabel
  by_cases h0 : v = 0
  · subst h0
    rw [ite_eq_left rfl, hb0, h.rootChild]
    simp only [Int.natCast_zero, ixor_zero, Int.toNat_zero]
    have := FB.next_label h (u := 0) (z := 0) (Or.inl rfl) (by decide) (Or.inl ⟨rfl, rfl⟩)
    rw [bse_zero h] at this
    exact this
  · rw [ite_eq_right h0]
    by_cases hc : (s.info v).child = 0
    · exact Or.inl hc
    · exact Or.inr ⟨hc, hfb.head_label h⟩

/-- `begin` at a node whose chain starts with a child label continues at that child. -/
theorem begin_step {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {v : Nat} (hfb : s.FB v) {P : List Nat}
    (hw : s.walk 0 P = some v) (p : Nat) (hc : s.beginLabel v ≠ 0) :
    s.begin v p = s.begin (s.bse v ^^^ s.beginLabel v) (p + 1) := by
  obtain ⟨_, hc256, hk⟩ := (beginLabel_spec h ha hfb).resolve_left hc
  obtain ⟨hch, hfb', hw0⟩ := hfb.kid h ha hc256 hc hk
  have hx : (ixor (s.baseOf v) (s.beginLabel v)).toNat = s.bse v ^^^ s.beginLabel v := by
    rw [hfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
  have hcb : (s.beginLabel v == 0) = false := by simpa using hc
  have hbl : s.beginLabel (s.bse v ^^^ s.beginLabel v) = (s.info (s.bse v ^^^ s.beginLabel v)).child :=
    beginLabel_of_ne hw0
  have hw' : s.walk 0 (P ++ [s.beginLabel v]) = some (s.bse v ^^^ s.beginLabel v) := by
    rw [walk_snoc, hw]; simpa using hch
  have hdepth := hfb'.depth h ha hw'
  have hlab' := beginLabel_spec h ha hfb' (v := s.bse v ^^^ s.beginLabel v)
  rw [hbl] at hlab'
  have hloop : s.beginLoop (s.size + 1) v (s.beginLabel v) p =
      s.beginLoop (s.size + 1) (s.bse v ^^^ s.beginLabel v) (s.info (s.bse v ^^^ s.beginLabel v)).child (p + 1) := by
    simp only [beginLoop, hcb, Bool.false_eq_true, ↓reduceIte]
    rw [hx]
    exact beginLoop_fuel h ha s.size (s.size + 1) _ _ (p + 1) _ hw' hfb' hlab' (by omega) (by omega)
  rw [begin_eq s h.reduced, begin_eq s h.reduced, ite_eq_right (fun h' => hc h'.2),
    ite_eq_right (fun h' => hw0 h'.1), hloop, hbl]

/-- `begin` at a node whose chain starts with the terminal label reports that node's value. -/
theorem begin_own {s : Cedar} (h : s.TrieOK) {v : Nat} (hv0 : v ≠ 0) (hch : (s.info v).child = 0) (p : Nat) :
    s.begin v p = (some (s.node (s.baseOf v).toNat).base, v, p) := by
  have hbl : s.beginLabel v = 0 := by rw [beginLabel_of_ne hv0, hch]
  rw [begin_eq s h.reduced, ite_eq_right (fun h' => hv0 h'.1), hbl, beginLoop_zero_label]

theorem contState_label (s : Cedar) {root x c p : Nat} (hc : c ≠ 0) :
    s.contState root x c p = s.begin (ixor (s.baseOf x) c).toNat (p + 1) := by
  have hcond : (c == 0 && x != root) = false := by simp [hc]
  have he : s.nextUp root (s.size + 1) x c p = (x, c, p) := by
    simp only [nextUp, hcond, Bool.false_eq_true, ↓reduceIte]
  unfold contState; rw [he]; simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]

theorem contState_root (s : Cedar) (root p : Nat) : s.contState root root 0 p = (none, root, p) := by
  have he : s.nextUp root (s.size + 1) root 0 p = (root, 0, p) := by simp [nextUp]
  unfold contState; rw [he]; simp

/-- Leaving a node with no further child label continues with its next sibling. -/
theorem contState_up {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root x : Nat} {Q : List Nat}
    (hw : s.walk root Q = some x) (hx : x ≠ root) (hfb : s.FB x) (hd : Q.length ≤ s.size) :
    s.contState root x 0 Q.length =
      s.contState root (s.node x).check.toNat (s.info x).sibling (Q.length - 1) := by
  obtain ⟨Q', d, rfl, hq, _, hqfb, _, _, _⟩ := walk_parent h ha hw hx hfb
  have hcond : ((0 : Nat) == 0 && x != root) = true := by simp [hx]
  have he : s.nextUp root (s.size + 1) x 0 (Q' ++ [d]).length =
      s.nextUp root (s.size + 1) (s.node x).check.toNat (s.info x).sibling ((Q' ++ [d]).length - 1) := by
    rw [nextUp.eq_2]
    simp only [hcond, ↓reduceIte]
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hd ⊢
    exact nextUp_fuel h ha s.size (s.size + 1) _ _ Q'.length Q' hq rfl hqfb (by omega) (by omega)
  unfold contState; rw [he]

/-! ## The values below a node -/

/-- `R` leads from `w` along nonzero byte labels to a node holding the value `val`. -/
def LeafAt (s : Cedar) (w : Nat) (R : List Nat) (val : Int) : Prop :=
  0 ∉ R ∧ Bytes R ∧ ∃ x, s.walk w R = some x ∧ x ≠ 0 ∧ s.FB x ∧ (s.info x).child = 0 ∧
    val = (s.node (s.baseOf x).toNat).base

theorem leafAt_nil {s : Cedar} {w : Nat} {val : Int} :
    s.LeafAt w [] val ↔ w ≠ 0 ∧ s.FB w ∧ (s.info w).child = 0 ∧ val = (s.node (s.baseOf w).toNat).base := by
  constructor
  · rintro ⟨_, _, x, hx, h1, h2, h3, h4⟩
    simp at hx; subst hx; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simp, by simp [Bytes], w, rfl, h1, h2, h3, h4⟩

theorem leafAt_cons {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {w : Nat} (hw : s.FB w) {l : Nat}
    {R : List Nat} {val : Int} :
    s.LeafAt w (l :: R) val ↔ l ≠ 0 ∧ l < 256 ∧ s.Kid w l ∧ s.LeafAt (s.bse w ^^^ l) R val := by
  constructor
  · rintro ⟨h0, hb, x, hx, h1, h2, h3, h4⟩
    have hl0 : l ≠ 0 := fun e => h0 (by rw [e]; exact List.mem_cons_self)
    have hl : l < 256 := hb l List.mem_cons_self
    rw [walk_cons] at hx
    cases hc : s.child w l with
    | none => rw [hc] at hx; cases hx
    | some c =>
      rw [hc] at hx; simp only [Option.bind_some] at hx
      have hc' : c = s.bse w ^^^ l := by rw [child_eq hc, hw.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
      have hk : s.Kid w l := Or.inr (by have := child_check hc; rwa [hc'] at this)
      refine ⟨hl0, hl, hk, fun e => h0 (List.mem_cons_of_mem _ e), fun y hy => hb y (List.mem_cons_of_mem _ hy),
        x, by rw [← hc']; exact hx, h1, h2, h3, h4⟩
  · rintro ⟨hl0, hl, hk, h0, hb, x, hx, h1, h2, h3, h4⟩
    obtain ⟨k1, _, _⟩ := hw.kid h ha hl hl0 hk
    refine ⟨?_, ?_, x, by rw [walk_cons, k1]; simpa using hx, h1, h2, h3, h4⟩
    · intro hm; rcases List.mem_cons.1 hm with hm | hm
      · exact hl0 hm.symm
      · exact h0 hm
    · intro y hy; rcases List.mem_cons.1 hy with hy | hy
      · rw [hy]; exact hl
      · exact hb y hy

/-- Iterating from `st` reports the values of `L` (at their depths below `p`), then what iterating
from `after` reports. -/
def Reports (s : Cedar) (root p : Nat) (L : List (List Nat × Int)) (st after : Option Int × Nat × Nat) : Prop :=
  ∀ f, s.predictLoop root (L.length + f) st = L.map (fun e => (e.2, p + e.1.length)) ++ s.predictLoop root f after

theorem nodup_map_cons {c : Nat} {L : List (List Nat × Int)} (hL : (L.map Prod.fst).Nodup) :
    ((L.map fun e => (c :: e.1, e.2)).map Prod.fst).Nodup := by
  rw [List.map_map]
  have : (Prod.fst ∘ fun e : List Nat × Int => (c :: e.1, e.2)) = (fun R => c :: R) ∘ Prod.fst := rfl
  rw [this, ← List.map_map]
  unfold List.Nodup at hL ⊢
  rw [List.pairwise_map]
  exact hL.imp fun hab e => hab (List.cons.inj e).2

theorem reports_cons {s : Cedar} {root p c : Nat} {L1 : List (List Nat × Int)} {st after : Option Int × Nat × Nat}
    (h1 : s.Reports root (p + 1) L1 st after) :
    s.Reports root p (L1.map fun e => (c :: e.1, e.2)) st after := by
  intro f
  rw [List.length_map, h1 f, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, List.length_cons]
  congr 1; omega

theorem reports_append {s : Cedar} {root p : Nat} {L1 L2 : List (List Nat × Int)}
    {st mid after : Option Int × Nat × Nat} (h1 : s.Reports root p L1 st mid) (h2 : s.Reports root p L2 mid after) :
    s.Reports root p (L1 ++ L2) st after := by
  intro f
  rw [List.length_append, Nat.add_assoc, h1, h2, List.map_append, List.append_assoc]

/-- **The traversal below a node**: iterating `next` from `begin v` reports exactly the values below
`v`, each once, and then continues as the climb out of `v` does. -/
theorem predict_sub {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {root : Nat} {P : List Nat}
    (hP : s.walk 0 P = some root) :
    ∀ (n v : Nat) (Q : List Nat), s.size - (P ++ Q).length = n → s.walk root Q = some v → 0 ∉ Q →
      Bytes Q → s.FB v →
      ∃ L : List (List Nat × Int), (L.map Prod.fst).Nodup ∧ (∀ R val, (R, val) ∈ L ↔ s.LeafAt v R val) ∧
        s.Reports root Q.length L (s.begin v Q.length) (s.contState root v 0 Q.length) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro v Q hn hw hQ0 hQb hfb
  have hw0 : s.walk 0 (P ++ Q) = some v := by rw [walk_append, hP]; simpa using hw
  -- one child: its values, then the climb back to `v` with the next label
  have hone : ∀ c, c ≠ 0 → c < 256 → s.Kid v c →
      ∃ L1 : List (List Nat × Int), (L1.map Prod.fst).Nodup ∧
        (∀ R val, (R, val) ∈ L1 ↔ s.LeafAt (s.bse v ^^^ c) R val) ∧
        s.Reports root (Q.length + 1) L1 (s.contState root v c Q.length)
          (s.contState root v (s.info (s.bse v ^^^ c)).sibling Q.length) := by
    intro c hc0 hc256 hk
    obtain ⟨k1, k2, _⟩ := hfb.kid h ha hc256 hc0 hk
    have hwc : s.walk root (Q ++ [c]) = some (s.bse v ^^^ c) := by rw [walk_snoc, hw]; simpa using k1
    have hwc0 : s.walk 0 (P ++ (Q ++ [c])) = some (s.bse v ^^^ c) := by rw [walk_append, hP]; simpa using hwc
    have hdc := k2.depth h ha hwc0
    have hlt : s.size - (P ++ (Q ++ [c])).length < n := by simp at hdc hn ⊢; omega
    obtain ⟨L1, l1, l2, l3⟩ := ih _ hlt (s.bse v ^^^ c) (Q ++ [c]) rfl hwc
      (by
        intro hm; rcases List.mem_append.1 hm with hm | hm
        · exact hQ0 hm
        · simp at hm; exact hc0 hm.symm)
      (by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact hQb x hx
        · simp at hx; rw [hx]; exact hc256)
      k2
    have hcr : s.bse v ^^^ c ≠ root := by
      intro e
      have := walk_inj ha.rootCheck _ hwc0 (by rw [e]; exact hP)
      have := congrArg List.length this; simp at this
    have hx : (ixor (s.baseOf v) c).toNat = s.bse v ^^^ c := by
      rw [hfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
    have hpar : (s.node (s.bse v ^^^ c)).check.toNat = v := by
      have := child_check k1; rw [this, Int.toNat_natCast]
    have hup := contState_up h ha hwc hcr k2 (by simp at hdc ⊢; omega)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, hpar] at hup l3
    refine ⟨L1, l1, l2, fun f => ?_⟩
    rw [contState_label s hc0, hx, l3 f, hup]
  -- the children from label `c` on, one sibling-chain step at a time
  have hchain : ∀ (S : List Nat) (c : Nat), (c :: S).Nodup → ((c = 0 ∧ S = []) ∨ (c ≠ 0 ∧
      s.Tail (s.bse v) c S ∧ ∀ l ∈ c :: S, l < 256 ∧ s.Kid v l)) →
      ∃ Lc : List (List Nat × Int), (Lc.map Prod.fst).Nodup ∧
        (∀ R val, (R, val) ∈ Lc ↔ ∃ l, (c ≠ 0 ∧ l ∈ c :: S) ∧ ∃ R', R = l :: R' ∧
          s.LeafAt (s.bse v ^^^ l) R' val) ∧
        s.Reports root Q.length Lc (s.contState root v c Q.length) (s.contState root v 0 Q.length) := by
    intro S
    induction S with
    | nil =>
      intro c _ hc
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨[], by simp, fun R val => by simp, fun f => by simp⟩
      · obtain ⟨_, ht, hl⟩ := hc.resolve_left (fun h' => hc0 h'.1)
        obtain ⟨hl256, hk⟩ := hl c List.mem_cons_self
        obtain ⟨L1, l1, l2, l3⟩ := hone c hc0 hl256 hk
        have hsib : (s.info (s.bse v ^^^ c)).sibling = 0 := ht
        rw [hsib] at l3
        refine ⟨L1.map (fun e => (c :: e.1, e.2)), nodup_map_cons l1, fun R val => ?_, reports_cons l3⟩
        simp only [List.mem_map, List.mem_singleton]
        constructor
        · rintro ⟨e, he, hRe⟩
          obtain ⟨hR, hv⟩ := Prod.mk.inj hRe
          exact ⟨c, ⟨hc0, rfl⟩, e.1, hR.symm, by rw [← hv]; exact (l2 e.1 e.2).1 he⟩
        · rintro ⟨l, ⟨_, rfl⟩, R', rfl, hleaf⟩
          exact ⟨(R', val), (l2 R' val).2 hleaf, rfl⟩
    | cons c' S ih' =>
      intro c hnd hc
      have hc0 : c ≠ 0 := by
        rcases hc with ⟨_, h1⟩ | ⟨h1, _⟩
        · cases h1
        · exact h1
      obtain ⟨_, ht, hl⟩ := hc.resolve_left (fun h' => by cases h'.2)
      obtain ⟨hl256, hk⟩ := hl c List.mem_cons_self
      obtain ⟨L1, l1, l2, l3⟩ := hone c hc0 hl256 hk
      rw [ht.1] at l3
      obtain ⟨L2, m1, m2, m3⟩ := ih' c' (List.nodup_cons.1 hnd).2
        (Or.inr ⟨ht.2.1, ht.2.2, fun l hl' => hl l (List.mem_cons_of_mem _ hl')⟩)
      have hcS : c ∉ c' :: S := (List.nodup_cons.1 hnd).1
      refine ⟨L1.map (fun e => (c :: e.1, e.2)) ++ L2, ?_, fun R val => ?_,
        reports_append (reports_cons l3) m3⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨nodup_map_cons l1, m1, fun a ha b hb hab => ?_⟩
        rw [List.map_map] at ha
        obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hb
        obtain ⟨l, ⟨_, hlm⟩, R', hR', _⟩ := (m2 e'.1 e'.2).1 he'
        simp only [Function.comp] at hab
        rw [hR'] at hab
        exact hcS (by rw [(List.cons.inj hab).1]; exact hlm)
      · rw [List.mem_append, m2]
        simp only [List.mem_map]
        constructor
        · rintro (⟨e, he, hRe⟩ | ⟨l, ⟨_, hlm⟩, R', hR', hleaf⟩)
          · obtain ⟨hR, hv⟩ := Prod.mk.inj hRe
            exact ⟨c, ⟨hc0, List.mem_cons_self⟩, e.1, hR.symm, by rw [← hv]; exact (l2 e.1 e.2).1 he⟩
          · exact ⟨l, ⟨hc0, List.mem_cons_of_mem _ hlm⟩, R', hR', hleaf⟩
        · rintro ⟨l, ⟨_, hlm⟩, R', hR', hleaf⟩
          rcases List.mem_cons.1 hlm with rfl | hlm
          · exact Or.inl ⟨(R', val), (l2 R' val).2 hleaf, by rw [hR']⟩
          · exact Or.inr ⟨l, ⟨ht.2.1, hlm⟩, R', hR', hleaf⟩
  -- the node itself
  obtain ⟨rest, ht, hnd, h256, hmem⟩ := hfb.chain h
  have hrest0 := ht.ne_zero
  by_cases hown : v ≠ 0 ∧ (s.info v).child = 0
  · -- `v` holds a value; then its children
    obtain ⟨hv0, hch⟩ := hown
    rw [hch] at ht hnd h256 hmem
    have hsib : (s.info (s.baseOf v).toNat).sibling = rest.headD 0 := by
      rw [hfb.baseOf h ha, Int.toNat_natCast]
      have : s.bse v = s.bse v ^^^ 0 := by rw [Nat.xor_zero]
      rw [this]
      cases rest with
      | nil => exact ht
      | cons y ys => exact ht.1
    obtain ⟨Lc, c1, c2, c3⟩ : ∃ Lc : List (List Nat × Int), (Lc.map Prod.fst).Nodup ∧
        (∀ R val, (R, val) ∈ Lc ↔ ∃ l, (l ≠ 0 ∧ l < 256 ∧ s.Kid v l) ∧ ∃ R', R = l :: R' ∧
          s.LeafAt (s.bse v ^^^ l) R' val) ∧
        s.Reports root Q.length Lc (s.contState root v (rest.headD 0) Q.length) (s.contState root v 0 Q.length) := by
      cases rest with
      | nil =>
        obtain ⟨Lc, c1, c2, c3⟩ := hchain [] 0 (by simp) (Or.inl ⟨rfl, rfl⟩)
        refine ⟨Lc, c1, fun R val => ?_, c3⟩
        rw [c2]
        constructor
        · rintro ⟨l, ⟨h0, _⟩, _⟩; exact absurd rfl h0
        · rintro ⟨l, ⟨hl0, hl256, hk⟩, _⟩
          have := (hmem l hl256).2 hk
          simp at this; exact absurd this hl0
      | cons y ys =>
        obtain ⟨Lc, c1, c2, c3⟩ := hchain ys y (List.nodup_cons.1 hnd).2
          (Or.inr ⟨ht.2.1, ht.2.2, fun l hl => ⟨h256 l (List.mem_cons_of_mem _ hl),
            (hmem l (h256 l (List.mem_cons_of_mem _ hl))).1 (List.mem_cons_of_mem _ hl)⟩⟩)
        refine ⟨Lc, c1, fun R val => ?_, c3⟩
        rw [c2]
        constructor
        · rintro ⟨l, ⟨_, hlm⟩, R', hR', hleaf⟩
          exact ⟨l, ⟨hrest0 l hlm, h256 l (List.mem_cons_of_mem _ hlm),
            (hmem l (h256 l (List.mem_cons_of_mem _ hlm))).1 (List.mem_cons_of_mem _ hlm)⟩, R', hR', hleaf⟩
        · rintro ⟨l, ⟨hl0, hl256, hk⟩, R', hR', hleaf⟩
          have := (hmem l hl256).2 hk
          rcases List.mem_cons.1 this with e | hlm
          · exact absurd e hl0
          · exact ⟨l, ⟨ht.2.1, hlm⟩, R', hR', hleaf⟩
    refine ⟨([], (s.node (s.baseOf v).toNat).base) :: Lc, ?_, fun R val => ?_, fun f => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, c1⟩
      obtain ⟨e, he, he1⟩ := List.mem_map.1 hm
      obtain ⟨l, _, R', hR', _⟩ := (c2 e.1 e.2).1 he
      rw [he1] at hR'; cases hR'
    · rw [List.mem_cons]
      cases R with
      | nil =>
        rw [leafAt_nil]
        constructor
        · rintro (hR | hR)
          · cases hR; exact ⟨hv0, hfb, hch, rfl⟩
          · obtain ⟨l, _, R', hR', _⟩ := (c2 [] val).1 hR; cases hR'
        · rintro ⟨_, _, _, rfl⟩; exact Or.inl rfl
      | cons l R' =>
        rw [leafAt_cons h ha hfb]
        constructor
        · rintro (hR | hR)
          · cases hR
          · obtain ⟨l', hl', R'', hR'', hleaf⟩ := (c2 _ val).1 hR
            obtain ⟨rfl, rfl⟩ := List.cons.inj hR''
            exact ⟨hl'.1, hl'.2.1, hl'.2.2, hleaf⟩
        · rintro ⟨hl0, hl256, hk, hleaf⟩
          exact Or.inr ((c2 _ val).2 ⟨l, ⟨hl0, hl256, hk⟩, R', rfl, hleaf⟩)
    · rw [begin_own h hv0 hch, List.length_cons, Nat.add_right_comm]
      show (_ :: s.predictLoop root (Lc.length + f) (s.next v Q.length root)) = _
      rw [next_contState s h.reduced, hsib, c3 f]
      simp
  · by_cases hbl : s.beginLabel v = 0
    · -- the root without children
      have hv0 : v = 0 := Classical.byContradiction fun hv0 =>
        hown ⟨hv0, by rwa [beginLabel_of_ne hv0] at hbl⟩
      subst hv0
      have hroot : root = 0 := Classical.byContradiction fun hne => by
        obtain ⟨_, _, _, _, hocc, _⟩ := walk_parent h ha hw (Ne.symm hne) hfb
        exact hocc.1 rfl
      subst hroot
      have hrest : rest = [] := by
        have hb0 : s.beginLabel 0 = (s.info (s.bse 0 ^^^ 0)).sibling := by
          unfold beginLabel
          rw [ite_eq_left rfl, FB.baseOf h ha (u := 0) (Or.inl rfl), h.rootChild, bse_zero h]; rfl
        rw [h.rootChild] at ht
        rw [hb0] at hbl
        cases rest with
        | nil => rfl
        | cons y ys => exact absurd (ht.1.symm.trans hbl) ht.2.1
      refine ⟨[], by simp, fun R val => ?_, fun f => ?_⟩
      · simp only [List.not_mem_nil, false_iff]
        cases R with
        | nil => rw [leafAt_nil]; exact fun h' => h'.1 rfl
        | cons l R' =>
          rw [leafAt_cons h ha hfb]
          rintro ⟨hl0, hl256, hk, _⟩
          have := (hmem l hl256).2 hk
          rw [hrest, h.rootChild] at this
          simp at this; exact hl0 this
      · have hb : s.begin 0 Q.length = (none, 0, Q.length) := by
          rw [begin_eq s h.reduced, ite_eq_left ⟨rfl, hbl⟩]
        rw [hb, contState_root]
        simp
    · -- the descent starts at the first child label
      obtain ⟨_, hc256, hk⟩ := (beginLabel_spec h ha hfb).resolve_left hbl
      have hstart : s.begin v Q.length = s.contState root v (s.beginLabel v) Q.length := by
        rw [begin_step h ha hfb hw0 _ hbl, contState_label s hbl, hfb.baseOf h ha, ixor_ofNat, Int.toNat_natCast]
      -- the chain from the first label on lists exactly the nonzero child labels
      obtain ⟨S, hS, hSt, hSnd, hSmem⟩ : ∃ S, True ∧ s.Tail (s.bse v) (s.beginLabel v) S ∧
          (s.beginLabel v :: S).Nodup ∧ ∀ l, (l ≠ 0 ∧ l < 256 ∧ s.Kid v l) ↔ l ∈ s.beginLabel v :: S := by
        by_cases hv0 : v = 0
        · subst hv0
          rw [h.rootChild] at ht hnd h256 hmem
          have hb0 : s.beginLabel 0 = (s.info (s.bse 0 ^^^ 0)).sibling := by
            unfold beginLabel
            rw [ite_eq_left rfl, FB.baseOf h ha (u := 0) (Or.inl rfl), h.rootChild, bse_zero h]; rfl
          cases rest with
          | nil => exact absurd (by rw [hb0]; exact ht) hbl
          | cons y ys =>
            have hy : s.beginLabel 0 = y := by rw [hb0]; exact ht.1
            rw [hy]
            refine ⟨ys, trivial, ht.2.2, (List.nodup_cons.1 hnd).2, fun l => ?_⟩
            constructor
            · rintro ⟨hl0, hl256, hk⟩
              rcases List.mem_cons.1 ((hmem l hl256).2 hk) with e | hlm
              · exact absurd e hl0
              · exact hlm
            · intro hlm
              exact ⟨hrest0 l hlm, h256 l (List.mem_cons_of_mem _ hlm),
                (hmem l (h256 l (List.mem_cons_of_mem _ hlm))).1 (List.mem_cons_of_mem _ hlm)⟩
        · have hbv : s.beginLabel v = (s.info v).child := beginLabel_of_ne hv0
          rw [hbv]
          refine ⟨rest, trivial, ht, hnd, fun l => ?_⟩
          constructor
          · rintro ⟨_, hl256, hk⟩; exact (hmem l hl256).2 hk
          · intro hlm
            refine ⟨?_, h256 l hlm, (hmem l (h256 l hlm)).1 hlm⟩
            rcases List.mem_cons.1 hlm with e | hlm
            · rw [e]; rwa [hbv] at hbl
            · exact hrest0 l hlm
      obtain ⟨Lc, c1, c2, c3⟩ := hchain S (s.beginLabel v) hSnd
        (Or.inr ⟨hbl, hSt, fun l hl => by have := (hSmem l).2 hl; exact ⟨this.2.1, this.2.2⟩⟩)
      refine ⟨Lc, c1, fun R val => ?_, by rw [hstart]; exact c3⟩
      rw [c2]
      cases R with
      | nil =>
        constructor
        · rintro ⟨l, _, R', hR', _⟩; cases hR'
        · intro hleaf
          rw [leafAt_nil] at hleaf
          exact absurd (by rw [beginLabel_of_ne hleaf.1]; exact hleaf.2.2.1) hbl
      | cons l R' =>
        rw [leafAt_cons h ha hfb]
        constructor
        · rintro ⟨l', ⟨_, hlm⟩, R'', hR'', hleaf⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj hR''
          exact ⟨((hSmem l).2 hlm).1, ((hSmem l).2 hlm).2.1, ((hSmem l).2 hlm).2.2, hleaf⟩
        · rintro ⟨hl0, hl256, hk, hleaf⟩
          exact ⟨l, ⟨hbl, (hSmem l).1 ⟨hl0, hl256, hk⟩⟩, R', rfl, hleaf⟩

theorem predictLoop_none (s : Cedar) (root : Nat) : ∀ (f x p : Nat), s.predictLoop root f (none, x, p) = []
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- A branch whose chain starts with the terminal label holds the terminal's value. -/
theorem termValue_leaf {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {x : Nat} (hfb : s.FB x) (hx0 : x ≠ 0)
    (hch : (s.info x).child = 0) : s.termValue x = some (s.node (s.baseOf x).toNat).base := by
  have hk := (hfb.head_label h).2
  rw [hch] at hk
  have hc : (s.node (s.bse x)).check = x := by
    rcases hk with ⟨h0, _⟩ | hk
    · exact absurd h0 hx0
    · rwa [Nat.xor_zero] at hk
  have hb0 := (h.fb_base ha hfb.fb).1
  have hchd : s.child x 0 = some (s.bse x ^^^ 0) := by
    rw [child_of_base h.reduced hb0, Nat.xor_zero, ite_eq_left hc]
  obtain ⟨t1, _, t3, _, _⟩ := h.child_some ha hchd (by decide)
  rw [Nat.xor_zero] at t1 t3
  have hv := (h.term _ ⟨t1, t3⟩).1
  unfold termValue
  rw [hfb.baseOf h ha, Int.toNat_natCast]
  rw [ite_eq_left ⟨hc, by simp [NO_VALUE]; omega⟩]

/-- A branch with a terminal child has the terminal label first in its chain. -/
theorem child_zero_of_check {s : Cedar} (h : s.TrieOK) {x : Nat} (hfb : s.FB x)
    (hc : (s.node (s.bse x)).check = x) : (s.info x).child = 0 := by
  obtain ⟨rest, ht, _, _, hmem⟩ := hfb.chain h
  have := (hmem 0 (by decide)).2 (Or.inr (by rw [Nat.xor_zero]; exact hc))
  rcases List.mem_cons.1 this with e | e
  · exact e.symm
  · exact absurd rfl (ht.ne_zero 0 e)

/-- **Predictive search is exact**: on every well-formed state, for every byte query,
`common_prefix_predict` reports, for exactly the stored keys that extend the query (each once), the
value and the length of the extension. -/
theorem commonPrefixPredict_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat}
    (hb : Bytes key) :
    ∃ L : List (List Nat × Int), (L.map Prod.fst).Nodup ∧
      (∀ R v, (R, v) ∈ L ↔ s.contents (key ++ R) = some v) ∧
      s.commonPrefixPredict key = L.map fun e => (e.2, e.1.length) := by
  by_cases hk0 : 0 ∈ key
  · refine ⟨[], by simp, fun R v => ?_, ?_⟩
    · simp only [List.not_mem_nil, false_iff]
      intro hc; obtain ⟨hk, _⟩ := contents_some hc; exact hk.2 (List.mem_append_left _ hk0)
    · unfold commonPrefixPredict
      have : key.contains 0 = true := by simpa using hk0
      rw [this]; rfl
  · have hc0 : key.contains 0 = false := by simpa using hk0
    cases hw : s.walk 0 key with
    | none =>
      refine ⟨[], by simp, fun R v => ?_, ?_⟩
      · simp only [List.not_mem_nil, false_iff]
        intro hc; obtain ⟨_, n, hn, _⟩ := contents_some hc
        rw [walk_append, hw] at hn; cases hn
      · unfold commonPrefixPredict
        rw [hc0, find_eq h.reduced, hw]; rfl
    | some root =>
      have hfb : s.FB root := h.walk_fb ha hw hb hk0
      obtain ⟨L, l1, l2, l3⟩ := predict_sub h ha hw _ root [] rfl rfl (by simp) (by simp [Bytes]) hfb
      -- the stored extensions of the query
      have hmem : ∀ R v, (R, v) ∈ L ↔ s.contents (key ++ R) = some v := by
        intro R v
        rw [l2]
        constructor
        · rintro ⟨hR0, hRb, x, hx, hx0, hxfb, hxc, rfl⟩
          have hwx : s.walk 0 (key ++ R) = some x := by rw [walk_append, hw]; simpa using hx
          have hne : key ++ R ≠ [] := by rintro e; rw [e] at hwx; simp at hwx; exact hx0 hwx.symm
          unfold contents
          rw [ite_eq_left ⟨hne, fun hm => by
            rcases List.mem_append.1 hm with hm | hm
            · exact hk0 hm
            · exact hR0 hm⟩, hwx]
          exact termValue_leaf h ha hxfb hx0 hxc
        · intro hc
          obtain ⟨hk, x, hx, hxc, hxv, _⟩ := contents_some hc
          have hbk := h.contents_bytes ha hc
          have hxfb : s.FB x := h.walk_fb ha hx hbk hk.2
          have hx0 : x ≠ 0 := walk_root_ne ha.rootCheck hk.1 hx
          have hwx : s.walk root R = some x := by rw [walk_append, hw] at hx; simpa using hx
          rw [hxfb.baseOf h ha, Int.toNat_natCast] at hxc hxv
          refine ⟨fun hm => hk.2 (List.mem_append_right _ hm), fun y hy => hbk y (List.mem_append_right _ hy),
            x, hwx, hx0, hxfb, child_zero_of_check h hxfb hxc, ?_⟩
          rw [hxfb.baseOf h ha, Int.toNat_natCast, hxv]
      -- the trie has room for every reported node
      have hlen : L.length ≤ s.size := by
        have hnode : ∀ e ∈ L, ∃ x, s.walk root e.1 = some x ∧ x ≠ 0 ∧ x < s.size := fun e he => by
          obtain ⟨_, _, x, hx, hx0, hxfb, _⟩ := (l2 e.1 e.2).1 he
          exact ⟨x, hx, hx0, hxfb.lt ha⟩
        let g : List Nat × Int → Nat := fun e => (s.walk root e.1).getD 0
        have hg : ∀ e ∈ L, s.walk root e.1 = some (g e) := fun e he => by
          obtain ⟨x, hx, _⟩ := hnode e he
          simp only [g, hx]; rfl
        have hnd : (L.map g).Nodup := by
          have hfst := l1
          unfold List.Nodup at hfst ⊢
          rw [List.pairwise_map] at hfst ⊢
          refine List.Pairwise.imp_of_mem ?_ hfst
          intro a b ha' hb' hab hgab
          apply hab
          have h1 : s.walk 0 (key ++ a.1) = some (g a) := by rw [walk_append, hw]; simpa using hg a ha'
          have h2 : s.walk 0 (key ++ b.1) = some (g b) := by rw [walk_append, hw]; simpa using hg b hb'
          rw [hgab] at h1
          exact List.append_cancel_left (walk_inj ha.rootCheck _ h1 h2)
        have := pigeonhole s.size (L.map g) hnd (fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          obtain ⟨x, hx', _, hxs⟩ := hnode e he
          rw [hg e he] at hx'; cases hx'; exact hxs)
        simpa using this
      refine ⟨L, l1, hmem, ?_⟩
      have hpred : s.commonPrefixPredict key = s.predictLoop root (s.size + 1) (s.begin root 0) := by
        unfold commonPrefixPredict
        rw [hc0, find_eq h.reduced, hw]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hcnd : ((s.node (s.baseOf root).toNat).check != (root : Int)) = true
        · rw [ite_eq_left hcnd]
        · rw [ite_eq_right hcnd]
      have hrep := l3 (s.size + 1 - L.length)
      rw [show L.length + (s.size + 1 - L.length) = s.size + 1 by omega] at hrep
      rw [hpred]
      simp only [List.length_nil] at hrep
      rw [hrep, contState_root, predictLoop_none, List.append_nil]
      simp

end Cedar
end Cedarwood
