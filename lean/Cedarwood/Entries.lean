/-
# Entry iteration

`entries()` is a depth-first walk with an explicit stack of `(node, parent key length, label)`: it
pops a node, rebuilds its key from the current key, pushes the node's children (`child_labels`),
and reports the node's value (`value_at_node`). `entryList_spec` proves that on every well-formed
state it reports exactly the stored map, each key once.

The proof tracks, for every stack element, the key it stands for (`ePath`): the keys on the stack
are pairwise incomparable and their parent lengths do not increase towards the bottom, so popping
an element never changes the keys of the others. The number of nodes still to be visited
(`pendCount`) drops by one per iteration, which bounds the loop by the fuel `size + 1`.
-/
import Cedarwood.Predict

namespace Cedarwood
namespace Cedar

/-! ## `child_labels` and `value_at_node` -/

theorem childLabelsLoop_succ (s : Cedar) (base : Int) (fuel l : Nat) :
    s.childLabelsLoop base (fuel + 1) l =
      if l == 0 then [] else l :: s.childLabelsLoop base fuel (s.info (ixor base l).toNat).sibling := rfl

/-- `child_labels` lists the nonzero child labels of a branch, each once. -/
theorem childLabels_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {u : Nat} (hu : s.FB u) :
    (s.childLabels u).Nodup ∧ ∀ l, l ∈ s.childLabels u ↔ (l ≠ 0 ∧ l < 256 ∧ s.Kid u l) := by
  obtain ⟨rest, ht, hnd, h256, hmem⟩ := hu.chain h
  have hb := hu.baseOf h ha
  have hlen : rest.length ≤ 256 := by have := pigeonhole 256 _ hnd h256; simp at this; omega
  have hnn : ¬ ((s.bse u : Int) < 0) := by have := Int.natCast_nonneg (s.bse u); omega
  have hcl : s.childLabels u = if (s.info u).child = 0 then rest else (s.info u).child :: rest := by
    unfold childLabels
    simp only [h.reduced, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb, hnn, Int.toNat_natCast]
    by_cases h0 : (s.info u).child = 0
    · have := childLabelsLoop_tail (s := s) (b := s.bse u) 257 ht (by omega)
      rw [h0, Nat.xor_zero] at this
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact this
    · have h0' : ((s.info u).child == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      rw [show (257 : Nat) = 256 + 1 from rfl, childLabelsLoop_succ]
      simp only [h0', Bool.false_eq_true, ↓reduceIte, ixor_ofNat, Int.toNat_natCast]
      rw [childLabelsLoop_tail 256 ht hlen, ite_eq_right h0]
  have hrest0 := ht.ne_zero
  refine ⟨?_, fun l => ?_⟩
  · rw [hcl]; split
    · exact (List.nodup_cons.1 hnd).2
    · exact hnd
  · rw [hcl]
    constructor
    · intro hl
      have hlc : l ∈ (s.info u).child :: rest := by
        split at hl
        · exact List.mem_cons_of_mem _ hl
        · exact hl
      have hl0 : l ≠ 0 := by
        split at hl
        · exact hrest0 l hl
        · rename_i hx
          rcases List.mem_cons.1 hl with e | hl
          · rw [e]; exact hx
          · exact hrest0 l hl
      exact ⟨hl0, h256 l hlc, (hmem l (h256 l hlc)).1 hlc⟩
    · rintro ⟨hl0, hl256, hk⟩
      have hlc := (hmem l hl256).2 hk
      split
      · rename_i hx
        rcases List.mem_cons.1 hlc with e | hl
        · exact absurd (e.trans hx) hl0
        · exact hl
      · exact hlc

/-- The root holds no value. -/
theorem termValue_root {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) : s.termValue 0 = none := by
  unfold termValue
  rw [baseOf_default s h.reduced, h.rootBase]
  simp [ha.rootCheck]

/-- `value_at_node` reads the value of a branch's terminal, as `contents` does. -/
theorem valueAtNode_eq {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {u : Nat} (hu : s.FB u) :
    s.valueAtNode u = s.termValue u := by
  have hb := hu.baseOf h ha
  have hb0 := (h.fb_base ha hu.fb).1
  have hnn : ¬ ((s.bse u : Int) < 0) := by have := Int.natCast_nonneg (s.bse u); omega
  unfold valueAtNode termValue
  simp only [h.reduced, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb, hnn, Int.toNat_natCast]
  by_cases hc : (s.node (s.bse u)).check = u
  · have hch : s.child u 0 = some (s.bse u ^^^ 0) := by
      rw [child_of_base h.reduced hb0, Nat.xor_zero, ite_eq_left hc]
    obtain ⟨t1, _, t3, _, _⟩ := h.child_some ha hch (by decide)
    rw [Nat.xor_zero] at t1 t3
    obtain ⟨v1, v2, _⟩ := h.term _ ⟨t1, t3⟩
    simp [hc, MIN_VALUE, NO_VALUE, v1, v2]
    omega
  · simp [hc]

/-! ## Counting -/

theorem length_filter_range_erase {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P'] {i : Nat}
    (hP : P i) (hP' : ∀ t, P' t ↔ P t ∧ t ≠ i) : ∀ n, i < n →
    ((List.range n).filter fun t => decide (P' t)).length + 1 =
      ((List.range n).filter fun t => decide (P t)).length
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi => by
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append]
    by_cases hin : i = n
    · subst hin
      have heq : ((List.range i).filter fun t => decide (P' t)) = (List.range i).filter fun t => decide (P t) := by
        apply List.filter_congr
        intro t ht
        have hti : t ≠ i := by simp at ht; omega
        simp [hP' t, hti]
      rw [heq]
      have h1 : ([i].filter fun t => decide (P' t)) = [] := by simp [hP']
      have h2 : ([i].filter fun t => decide (P t)) = [i] := by simp [hP]
      rw [h1, h2]; rfl
    · have ih := length_filter_range_erase hP hP' n (by omega)
      have h1 : ([n].filter fun t => decide (P' t)) = [n].filter fun t => decide (P t) := by
        apply List.filter_congr
        intro t ht
        simp at ht; subst ht
        simp [hP' t, Ne.symm hin]
      rw [h1]; omega

/-! ## The loop -/

/-- The key a stack element of `entries` stands for, given the current key, as the loop rebuilds it. -/
def ePath (K : List Nat) (e : Nat × Nat × Nat) : List Nat :=
  if (e.1 != 0) = true then K.take e.2.1 ++ [e.2.2] else K.take e.2.1

/-- The stack invariant of `entries`. -/
structure EStack (s : Cedar) (stack : List (Nat × Nat × Nat)) (K : List Nat) : Prop where
  le : ∀ e ∈ stack, e.2.1 ≤ K.length
  sorted : stack.Pairwise fun e f => f.2.1 ≤ e.2.1
  walk : ∀ e ∈ stack, s.walk 0 (ePath K e) = some e.1 ∧ 0 ∉ ePath K e ∧ Bytes (ePath K e) ∧ s.FB e.1
  apart : stack.Pairwise fun e f => ¬ ePath K e <+: ePath K f ∧ ¬ ePath K f <+: ePath K e

/-- The nodes still to be visited: those below a stack element along nonzero byte labels. -/
def Pend (s : Cedar) (stack : List (Nat × Nat × Nat)) (t : Nat) : Prop :=
  ∃ e ∈ stack, ∃ Q, 0 ∉ Q ∧ Bytes Q ∧ s.walk e.1 Q = some t

open Classical in
/-- How many slots are still to be visited. -/
noncomputable def pendCount (s : Cedar) (stack : List (Nat × Nat × Nat)) : Nat :=
  ((List.range s.size).filter fun t => decide (s.Pend stack t)).length

theorem entriesLoop_succ (s : Cedar) (fuel i pl l : Nat) (rest : List (Nat × Nat × Nat)) (K : List Nat) :
    s.entriesLoop (fuel + 1) ((i, pl, l) :: rest) K =
      (match s.valueAtNode i with
        | some v => [(ePath K (i, pl, l), v)]
        | none => []) ++
      s.entriesLoop fuel ((s.childLabels i).map (fun (l' : Nat) => ((ixor (s.baseOf i) (l' : Int)).toNat,
        (ePath K (i, pl, l)).length, l')) ++ rest) (ePath K (i, pl, l)) := by
  simp only [entriesLoop, ePath]
  cases s.valueAtNode i <;> rfl

theorem ePath_pop {K : List Nat} {i pl l : Nat} (hpl : pl ≤ K.length) {f : Nat × Nat × Nat}
    (hf : f.2.1 ≤ pl) : ePath (ePath K (i, pl, l)) f = ePath K f := by
  have htake : (ePath K (i, pl, l)).take f.2.1 = K.take f.2.1 := by
    unfold ePath
    split
    · rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hf]
    · rw [List.take_take, Nat.min_eq_left hf]
  show (if (f.1 != 0) = true then (ePath K (i, pl, l)).take f.2.1 ++ [f.2.2]
    else (ePath K (i, pl, l)).take f.2.1) = ePath K f
  rw [htake]; rfl

theorem ePath_length {K : List Nat} {e : Nat × Nat × Nat} (hpl : e.2.1 ≤ K.length) :
    e.2.1 ≤ (ePath K e).length := by
  unfold ePath; split <;> simp [List.length_take] <;> omega

theorem ePath_push {K' : List Nat} {c l' : Nat} (hc : c ≠ 0) : ePath K' (c, K'.length, l') = K' ++ [l'] := by
  simp [ePath, hc, List.take_length]

/-- **The loop of `entries`**: from a stack satisfying the invariant, with more fuel than nodes to
visit, it reports exactly the values below the stack's elements, each key once. -/
theorem entriesLoop_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) :
    ∀ (fuel : Nat) (stack : List (Nat × Nat × Nat)) (K : List Nat), s.EStack stack K →
      s.pendCount stack < fuel →
      (∀ k v, (k, v) ∈ s.entriesLoop fuel stack K ↔ ∃ e ∈ stack, ∃ Q, 0 ∉ Q ∧ Bytes Q ∧
        k = ePath K e ++ Q ∧ ∃ j, s.walk e.1 Q = some j ∧ s.valueAtNode j = some v) ∧
      ((s.entriesLoop fuel stack K).map Prod.fst).Nodup
  | 0, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, [], K, _, _ => by simp [entriesLoop]
  | fuel + 1, (i, pl, l) :: rest, K, hs, hf => by
    -- the popped element
    have hmem0 : (i, pl, l) ∈ (i, pl, l) :: rest := List.mem_cons_self
    obtain ⟨hw, hP0, hPb, hfb⟩ := hs.walk _ hmem0
    have hpl : pl ≤ K.length := hs.le _ hmem0
    have hlenK' := ePath_length (K := K) (e := (i, pl, l)) hpl
    have hrestle : ∀ f ∈ rest, f.2.1 ≤ pl := fun f hf => (List.pairwise_cons.1 hs.sorted).1 f hf
    have hrestP : ∀ f ∈ rest, ePath (ePath K (i, pl, l)) f = ePath K f := fun f hf =>
      ePath_pop hpl (hrestle f hf)
    have hapart : ∀ f ∈ rest, ¬ ePath K f <+: ePath K (i, pl, l) ∧ ¬ ePath K (i, pl, l) <+: ePath K f :=
      fun f hf => by
        have := (List.pairwise_cons.1 hs.apart).1 f hf
        exact ⟨this.2, this.1⟩
    generalize hK' : ePath K (i, pl, l) = K' at hw hP0 hPb hlenK' hrestP hapart
    -- the children
    obtain ⟨hcnd, hcmem⟩ := childLabels_spec h ha hfb
    have hbase := hfb.baseOf h ha
    have hslot : ∀ l' : Nat, (ixor (s.baseOf i) (l' : Int)).toNat = s.bse i ^^^ l' := fun l' => by
      rw [hbase, ixor_ofNat, Int.toNat_natCast]
    have hkid : ∀ l' ∈ s.childLabels i, s.child i l' = some (s.bse i ^^^ l') ∧ s.FB (s.bse i ^^^ l') ∧
        s.bse i ^^^ l' ≠ 0 ∧ l' ≠ 0 ∧ l' < 256 := fun l' hl' => by
      obtain ⟨h1, h2, h3⟩ := (hcmem l').1 hl'
      obtain ⟨k1, k2, k3⟩ := hfb.kid h ha h2 h1 h3
      exact ⟨k1, k2, k3, h1, h2⟩
    have hstep : ∀ l' Q' t, 0 ∉ l' :: Q' → Bytes (l' :: Q') → s.walk i (l' :: Q') = some t →
        l' ∈ s.childLabels i ∧ s.walk (s.bse i ^^^ l') Q' = some t := by
      intro l' Q' t hQ0 hQb hj
      have hl'0 : l' ≠ 0 := fun e => hQ0 (by rw [e]; exact List.mem_cons_self)
      have hl'256 : l' < 256 := hQb l' List.mem_cons_self
      rw [walk_cons] at hj
      cases hc : s.child i l' with
      | none => rw [hc] at hj; cases hj
      | some c =>
        rw [hc] at hj; simp only [Option.bind_some] at hj
        have hc' : c = s.bse i ^^^ l' := by rw [child_eq hc, hslot]
        have hk : s.Kid i l' := Or.inr (by have := child_check hc; rwa [hc'] at this)
        exact ⟨(hcmem l').2 ⟨hl'0, hl'256, hk⟩, by rw [← hc']; exact hj⟩
    generalize hpushed : (s.childLabels i).map
      (fun (l' : Nat) => ((ixor (s.baseOf i) (l' : Int)).toNat, K'.length, l')) = pushed
    have hpmem : ∀ f, f ∈ pushed ↔ ∃ l' ∈ s.childLabels i, f = (s.bse i ^^^ l', K'.length, l') := by
      intro f; rw [← hpushed, List.mem_map]
      constructor
      · rintro ⟨l', hl', rfl⟩; exact ⟨l', hl', by rw [hslot]⟩
      · rintro ⟨l', hl', rfl⟩; exact ⟨l', hl', by rw [hslot]⟩
    have hpkey : ∀ l' ∈ s.childLabels i, ePath K' (s.bse i ^^^ l', K'.length, l') = K' ++ [l'] :=
      fun l' hl' => ePath_push (hkid l' hl').2.2.1
    rw [entriesLoop_succ, hK', hpushed]
    -- the invariant after the step
    have hs' : s.EStack (pushed ++ rest) K' := by
      refine ⟨fun f hf => ?_, ?_, fun f hf => ?_, ?_⟩
      · rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨l', _, rfl⟩ := (hpmem f).1 hf; exact Nat.le_refl _
        · exact Nat.le_trans (hrestle f hf) hlenK'
      · rw [List.pairwise_append]
        refine ⟨?_, (List.pairwise_cons.1 hs.sorted).2, fun a ha b hb => ?_⟩
        · rw [← hpushed, List.pairwise_map]
          exact List.Pairwise.imp (fun _ => Nat.le_refl _) hcnd
        · obtain ⟨l', _, rfl⟩ := (hpmem a).1 ha; exact Nat.le_trans (hrestle b hb) hlenK'
      · rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨l', hl', rfl⟩ := (hpmem f).1 hf
          obtain ⟨k1, k2, _, k4, k5⟩ := hkid l' hl'
          rw [hpkey l' hl']
          refine ⟨by rw [walk_snoc, hw]; simpa using k1, ?_, ?_, k2⟩
          · intro hm; rcases List.mem_append.1 hm with hm | hm
            · exact hP0 hm
            · simp at hm; exact k4 hm.symm
          · intro x hx; rcases List.mem_append.1 hx with hx | hx
            · exact hPb x hx
            · simp at hx; rw [hx]; exact k5
        · rw [hrestP f hf]; exact hs.walk f (List.mem_cons_of_mem _ hf)
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, fun a ha b hb => ?_⟩
        · rw [← hpushed, List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ hcnd
          intro a b ha hb hab
          rw [hslot, hslot, hpkey a ha, hpkey b hb]
          refine ⟨fun hp => hab ?_, fun hp => hab ?_⟩
          · have := hp.eq_of_length (by simp); simpa using this
          · have := hp.eq_of_length (by simp); simp at this; exact this.symm
        · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_cons.1 hs.apart).2
          intro a b ha hb hab
          rw [hrestP a ha, hrestP b hb]; exact hab
        · obtain ⟨l', hl', rfl⟩ := (hpmem a).1 ha
          rw [hpkey l' hl', hrestP b hb]
          obtain ⟨hb1, hb2⟩ := hapart b hb
          refine ⟨fun hp => hb2 ((List.prefix_append K' [l']).trans hp), fun hp => ?_⟩
          rcases List.prefix_concat_iff.1 hp with hp | hp
          · exact hb2 (by rw [hp]; exact List.prefix_append K' [l'])
          · exact hb1 hp
    -- one node fewer to visit
    have hiff : ∀ t, s.Pend (pushed ++ rest) t ↔ s.Pend ((i, pl, l) :: rest) t ∧ t ≠ i := by
      intro t
      constructor
      · rintro ⟨f, hf, Q, hQ0, hQb, hj⟩
        rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨l', hl', rfl⟩ := (hpmem f).1 hf
          obtain ⟨k1, _, _, k4, k5⟩ := hkid l' hl'
          have hj' : s.walk i (l' :: Q) = some t := by rw [walk_cons, k1]; simpa using hj
          refine ⟨⟨(i, pl, l), hmem0, l' :: Q, ?_, ?_, hj'⟩, fun hti => ?_⟩
          · intro hm; rcases List.mem_cons.1 hm with hm | hm
            · exact k4 hm.symm
            · exact hQ0 hm
          · intro x hx; rcases List.mem_cons.1 hx with hx | hx
            · rw [hx]; exact k5
            · exact hQb x hx
          · have h1 : s.walk 0 (K' ++ l' :: Q) = some t := by rw [walk_append, hw]; simpa using hj'
            rw [hti] at h1
            have := congrArg List.length (walk_inj ha.rootCheck _ h1 hw)
            simp at this
        · refine ⟨⟨f, List.mem_cons_of_mem _ hf, Q, hQ0, hQb, hj⟩, fun hti => ?_⟩
          have h1 : s.walk 0 (ePath K f ++ Q) = some t := by
            rw [walk_append, (hs.walk f (List.mem_cons_of_mem _ hf)).1]; simpa using hj
          rw [hti] at h1
          exact (hapart f hf).1 ⟨Q, walk_inj ha.rootCheck _ h1 hw⟩
      · rintro ⟨⟨e, he, Q, hQ0, hQb, hj⟩, hti⟩
        rcases List.mem_cons.1 he with rfl | he
        · cases Q with
          | nil => simp at hj; exact absurd hj.symm hti
          | cons l' Q' =>
            obtain ⟨hl', hj'⟩ := hstep l' Q' t hQ0 hQb hj
            exact ⟨_, List.mem_append_left _ ((hpmem _).2 ⟨l', hl', rfl⟩), Q',
              fun h0 => hQ0 (List.mem_cons_of_mem _ h0), fun x hx => hQb x (List.mem_cons_of_mem _ hx), hj'⟩
        · exact ⟨e, List.mem_append_right _ he, Q, hQ0, hQb, hj⟩
    have hcount : s.pendCount (pushed ++ rest) < fuel := by
      have hPi : s.Pend ((i, pl, l) :: rest) i := ⟨(i, pl, l), hmem0, [], by simp, by simp [Bytes], rfl⟩
      classical
      have := length_filter_range_erase hPi hiff s.size (hfb.lt ha)
      unfold pendCount at hf ⊢
      omega
    obtain ⟨ih1, ih2⟩ := entriesLoop_spec h ha fuel (pushed ++ rest) K' hs' hcount
    have hval : ∀ k v, (k, v) ∈ (match s.valueAtNode i with | some v => [(K', v)] | none => []) ↔
        k = K' ∧ s.valueAtNode i = some v := by
      intro k v
      cases hv : s.valueAtNode i with
      | none => simp
      | some v0 =>
        simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    refine ⟨fun k v => ?_, ?_⟩
    · rw [List.mem_append, hval, ih1]
      constructor
      · rintro (⟨hk, hv⟩ | ⟨f, hf, Q, hQ0, hQb, hk, j, hj, hjv⟩)
        · exact ⟨(i, pl, l), hmem0, [], by simp, by simp [Bytes], by rw [hk, hK']; simp, i, rfl, hv⟩
        · rcases List.mem_append.1 hf with hf | hf
          · obtain ⟨l', hl', rfl⟩ := (hpmem f).1 hf
            obtain ⟨k1, _, _, k4, k5⟩ := hkid l' hl'
            refine ⟨(i, pl, l), hmem0, l' :: Q, ?_, ?_, ?_, j, by rw [walk_cons, k1]; simpa using hj, hjv⟩
            · intro hm; rcases List.mem_cons.1 hm with hm | hm
              · exact k4 hm.symm
              · exact hQ0 hm
            · intro x hx; rcases List.mem_cons.1 hx with hx | hx
              · rw [hx]; exact k5
              · exact hQb x hx
            · rw [hk, hpkey l' hl', hK']; simp
          · exact ⟨f, List.mem_cons_of_mem _ hf, Q, hQ0, hQb, by rw [hk, hrestP f hf], j, hj, hjv⟩
      · rintro ⟨e, he, Q, hQ0, hQb, hk, j, hj, hjv⟩
        rcases List.mem_cons.1 he with rfl | he
        · rw [hK'] at hk
          cases Q with
          | nil => simp at hj; rw [← hj] at hjv; exact Or.inl ⟨by simpa using hk, hjv⟩
          | cons l' Q' =>
            obtain ⟨hl', hj'⟩ := hstep l' Q' j hQ0 hQb hj
            refine Or.inr ⟨_, List.mem_append_left _ ((hpmem _).2 ⟨l', hl', rfl⟩), Q',
              fun h0 => hQ0 (List.mem_cons_of_mem _ h0), fun x hx => hQb x (List.mem_cons_of_mem _ hx), ?_, j, hj', hjv⟩
            rw [hk, hpkey l' hl']; simp
        · exact Or.inr ⟨e, List.mem_append_right _ he, Q, hQ0, hQb, by rw [hk, hrestP e he], j, hj, hjv⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, ih2, ?_⟩
      · cases s.valueAtNode i <;> simp
      · intro a ha b hb hab
        have haK : a = K' := by
          cases hv : s.valueAtNode i with
          | none => simp [hv] at ha
          | some v0 => simp [hv] at ha; exact ha
        obtain ⟨⟨b', v'⟩, hb', rfl⟩ := List.mem_map.1 hb
        obtain ⟨f, hf, Q, _, _, hbk, _⟩ := (ih1 b' v').1 hb'
        simp only at hab
        rw [← hab, haK] at hbk
        rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨l', hl', rfl⟩ := (hpmem f).1 hf
          rw [hpkey l' hl'] at hbk
          have := congrArg List.length hbk; simp at this
        · rw [hrestP f hf] at hbk
          exact (hapart f hf).1 ⟨Q, hbk.symm⟩

/-- **Entry iteration is exact**: on every well-formed state, `entries()` reports exactly the
stored map, each key once. -/
theorem entryList_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) :
    (∀ k v, (k, v) ∈ s.entryList ↔ s.contents k = some v) ∧ (s.entryList.map Prod.fst).Nodup := by
  have hs : s.EStack [(0, 0, 0)] [] := by
    refine ⟨by simp, by simp, ?_, by simp⟩
    intro e he
    simp at he; subst he
    exact ⟨rfl, by simp [ePath], by simp [ePath, Bytes], Or.inl rfl⟩
  have hcount : s.pendCount [(0, 0, 0)] < s.size + 1 := by
    classical
    unfold pendCount
    have := List.length_filter_le (fun t => decide (s.Pend [(0, 0, 0)] t)) (List.range s.size)
    simp only [List.length_range] at this
    omega
  obtain ⟨e1, e2⟩ := entriesLoop_spec h ha (s.size + 1) [(0, 0, 0)] [] hs hcount
  refine ⟨fun k v => ?_, e2⟩
  rw [entryList, e1]
  constructor
  · rintro ⟨e, he, Q, hQ0, hQb, hk, j, hj, hjv⟩
    simp at he; subst he
    have hk' : k = Q := by simpa [ePath] using hk
    subst hk'
    have hjfb : s.FB j := h.walk_fb ha hj hQb hQ0
    rw [valueAtNode_eq h ha hjfb] at hjv
    have hk0 : k ≠ [] := by
      rintro rfl; simp at hj; rw [← hj, termValue_root h ha] at hjv; cases hjv
    unfold contents; rw [ite_eq_left ⟨hk0, hQ0⟩, hj]; exact hjv
  · intro hc
    obtain ⟨hk, j, hj, _⟩ := contents_some hc
    have hb := h.contents_bytes ha hc
    have hjfb : s.FB j := h.walk_fb ha hj hb hk.2
    refine ⟨(0, 0, 0), by simp, k, hk.2, hb, by simp [ePath], j, hj, ?_⟩
    rw [valueAtNode_eq h ha hjfb]
    unfold contents at hc; rw [ite_eq_left hk, hj] at hc; exact hc

end Cedar
end Cedarwood
