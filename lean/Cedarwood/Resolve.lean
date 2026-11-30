/-
# Relocating a sibling set (`resolve`)

When the slot for a new child is taken by a child of another node, `resolve` moves one of the two
sibling sets to a free region: every child gets a new slot at the new base, its grandchildren are
re-parented, and the old slots are freed (or, for the conflicting slot, reused for the new child).

* `setChildren_spec` — `set_child` lists a sibling chain, with the new label inserted when asked;
* `moveGrandchildren_spec` — the grandchild loop re-parents exactly one chain;
* `TrieCore.iso` — the trie invariant, walks and terminal values are invariant under a renaming of
  slots that respects bases, parents and node info.
-/
import Cedarwood.FindPlaces

namespace Cedarwood
namespace Cedar

/-! ## `set_child` -/

/-- The chain from label `y` onward is `L` (`y = 0` ends the chain). -/
def Seg (s : Cedar) (b y : Nat) (L : List Nat) : Prop :=
  (y = 0 ∧ L = []) ∨ (∃ rest, L = y :: rest ∧ y ≠ 0 ∧ s.Tail b y rest)

theorem Tail.seg {s : Cedar} {b x : Nat} {L : List Nat} (h : s.Tail b x L) :
    s.Seg b (s.info (b ^^^ x)).sibling L := by
  cases L with
  | nil => exact Or.inl ⟨h, rfl⟩
  | cons y ys => exact Or.inr ⟨ys, by rw [h.1], by rw [h.1]; exact h.2.1, by rw [h.1]; exact h.2.2⟩

theorem collectWhile_seg {s : Cedar} {b : Nat} (pred : Nat → Bool) :
    ∀ (L : List Nat) (fuel y : Nat), s.Seg b y L → L.length ≤ fuel →
      (s.collectWhile (b : Int) pred fuel y).1 = L.takeWhile pred ∧
      s.Seg b (s.collectWhile (b : Int) pred fuel y).2 (L.dropWhile pred) := by
  intro L
  induction L with
  | nil =>
    intro fuel y hs _
    rcases hs with ⟨rfl, -⟩ | ⟨_, h, _⟩
    · cases fuel <;> simp [collectWhile, Seg]
    · cases h
  | cons z zs ih =>
    intro fuel y hs hf
    rcases hs with ⟨_, h⟩ | ⟨rest, h, hy0, ht⟩
    · cases h
    · obtain ⟨hzy, hzs⟩ := List.cons.inj h
      subst hzs
      subst hzy
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        have hy : (z != 0) = true := by simpa using hy0
        by_cases hp : pred z = true
        · have := ih fuel _ ht.seg (by simp at hf; omega)
          simp only [collectWhile, hy, hp, Bool.and_self, ↓reduceIte, ixor_ofNat, Int.toNat_natCast,
            List.takeWhile_cons_of_pos hp, List.dropWhile_cons_of_pos hp]
          exact ⟨by rw [this.1], this.2⟩
        · have hp' : pred z = false := by simpa using hp
          have hnp : ¬ pred z = true := by simp [hp']
          simp only [collectWhile, hy, hp', Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.takeWhile_cons_of_neg hnp, List.dropWhile_cons_of_neg hnp]
          refine ⟨?_, Or.inr ⟨zs, rfl, hy0, ht⟩⟩
          simp

/-- **`set_child`** lists the chain `c0 :: rest` of a node, with `label` inserted somewhere when
`not_terminal` (and nowhere otherwise). When `label` is new, only the first listed label can be
`0`, so the list can be linked as a chain again. -/
theorem setChildren_spec {s : Cedar} {b c0 : Nat} {rest : List Nat} (ht : s.Tail b c0 rest)
    (hlen : rest.length ≤ 256) (label : Nat) (nt : Bool) :
    ∃ A B, s.setChildren (b : Int) c0 label nt = A ++ (if nt then [label] else []) ++ B ∧
      A ++ B = c0 :: rest ∧
      ((nt = true → label ∉ c0 :: rest) → ∀ x ∈ (A ++ (if nt then [label] else []) ++ B).tail, x ≠ 0) := by
  have hrest0 := ht.ne_zero
  -- the nonzero part of the chain
  obtain ⟨pre0, y0, R, hpre, hseg, hR, hR0, hpre0⟩ : ∃ pre0 y0 R,
      (if c0 == 0 then ([0], (s.info (ixor (b : Int) 0).toNat).sibling) else ([], c0)) = (pre0, y0) ∧
      s.Seg b y0 R ∧ pre0 ++ R = c0 :: rest ∧ (∀ x ∈ R, x ≠ 0) ∧ (pre0 = [] ∨ (pre0 = [0] ∧ c0 = 0)) := by
    by_cases hc : c0 = 0
    · subst hc
      exact ⟨[0], (s.info (b ^^^ 0)).sibling, rest, by simp, ht.seg, rfl, hrest0, Or.inr ⟨rfl, rfl⟩⟩
    · refine ⟨[], c0, c0 :: rest, by simp [hc], Or.inr ⟨rest, rfl, hc, ht⟩, rfl, fun x hx => ?_, Or.inl rfl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact hrest0 x hx
  have hRlen : R.length ≤ 257 := by
    have := congrArg List.length hR; simp at this; omega
  obtain ⟨pre1, y1, R', hpre1, hseg1, hR', hpre1'⟩ : ∃ pre1 y1 R',
      (if s.ordered then s.collectWhile (b : Int) (· ≤ label) 257 y0 else ([], y0)) = (pre1, y1) ∧
      s.Seg b y1 R' ∧ pre1 ++ R' = R ∧ (pre1 = [] ∨ pre1 = R.takeWhile (· ≤ label)) := by
    by_cases ho : s.ordered = true
    · have := collectWhile_seg (s := s) (b := b) (· ≤ label) R 257 y0 hseg hRlen
      refine ⟨_, _, _, by rw [ite_eq_left ho], this.2, ?_, Or.inr this.1⟩
      rw [this.1]; exact List.takeWhile_append_dropWhile
    · exact ⟨[], y0, R, by rw [ite_eq_right ho], hseg, rfl, Or.inl rfl⟩
  have hpost := collectWhile_seg (s := s) (b := b) (fun _ => true) R' 257 y1 hseg1
    (by have := congrArg List.length hR'; simp at this; omega)
  refine ⟨pre0 ++ pre1, R', ?_, by rw [List.append_assoc, hR', hR], fun hlab x hx => ?_⟩
  · have htw : ∀ (X : List Nat), X.takeWhile (fun _ => true) = X := by
      intro X; induction X with
      | nil => rfl
      | cons a X ih => simp [List.takeWhile, ih]
    simp only [setChildren, hpre, hpre1, hpost.1, htw]
  · -- only the first label can be `0`
    have hR1 : ∀ y ∈ pre1, y ≠ 0 := fun y hy => hR0 y (by rw [← hR']; exact List.mem_append_left _ hy)
    have hR2 : ∀ y ∈ R', y ≠ 0 := fun y hy => hR0 y (by rw [← hR']; exact List.mem_append_right _ hy)
    rcases hpre0 with rfl | ⟨rfl, rfl⟩
    · by_cases hl : nt = true ∧ label = 0
      · -- the new label `0` comes first
        obtain ⟨hnt, hl0⟩ := hl
        have hp1 : pre1 = [] := by
          rcases hpre1' with h1 | h1
          · exact h1
          · rw [h1]
            cases R with
            | nil => rfl
            | cons a R =>
              have ha := hR0 a (by simp)
              rw [List.takeWhile_cons_of_neg (by simp [hl0]; omega)]
        subst hp1; subst hnt
        simp at hx
        exact hR2 x hx
      · have hx' := List.mem_of_mem_tail hx
        simp only [List.nil_append, List.mem_append] at hx'
        rcases hx' with (h1 | h1) | h1
        · exact hR1 x h1
        · cases nt
          · simp at h1
          · simp at h1; subst h1; exact fun h0 => hl ⟨rfl, h0⟩
        · exact hR2 x h1
    · -- the chain's own `0` comes first, and the new label is not `0`
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.mem_append] at hx
      rcases hx with (h1 | h1) | h1
      · exact hR1 x h1
      · cases nt
        · simp at h1
        · simp at h1; subst h1; exact fun h0 => hlab rfl (by rw [h0]; simp)
      · exact hR2 x h1

/-! ## Writes to occupied slots -/

/-- A write to the `check` of an occupied slot that keeps it occupied does not disturb the allocator. -/
theorem allocOK_setCheck {s : Cedar} (ha : s.AllocOK) {t : Nat} (ht : ¬ s.IsFree t) (hts : t < s.size)
    (ht0 : t ≠ 0) {v : Int} (hv : 0 ≤ v) : (s.setCheck t v).AllocOK := by
  have hsh := ha.shape
  have hta : t < s.array.size := hsh.lt_array hts
  have hold : 0 ≤ (s.node t).check := by
    apply Decidable.byContradiction; intro h; exact ht ⟨ht0, hts, by omega⟩
  have hnode : ∀ j, (s.setCheck t v).node j = if j = t then { s.node t with check := v } else s.node j := by
    intro j; simp only [node_setCheck, hta, and_true]; by_cases h : t = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hf : s.Frame (s.setCheck t v) := frame_setCheck _ _ _
  have hsign : ∀ j, ((s.setCheck t v).node j).check < 0 ↔ (s.node j).check < 0 := by
    intro j; rw [hnode]; split
    · rename_i h; subst h; simp only; omega
    · rfl
  have hcl : (s.setCheck t v).classify = s.classify := classify_eq_of_blk (fun _ => rfl) rfl
  refine ⟨⟨hf.arraySize.trans (hsh.arraySize.trans hf.capacity.symm),
      hf.ninfosSize.trans (hsh.ninfosSize.trans hf.capacity.symm),
      hf.blocksSize.trans (hsh.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hsh.sizeLo,
      hf.size ▸ hf.capacity ▸ hsh.sizeHi, hf.size ▸ hsh.sizeMod, hf.capacity ▸ hsh.capMod⟩,
    fun k hk => ?_, ?_, ha.num, ha.trial, ha.maxTrial, ha.inactive, fun j hj => ?_, ?_⟩
  · obtain ⟨L, hL⟩ := ha.free k hk
    refine ⟨L, hL.congr' (fun j _ => hsign j) (fun j hj => ?_) rfl rfl rfl⟩
    rw [hnode, ite_eq_right]
    intro e; subst e; exact ht ((hL.mem _).1 hj).1
  · rw [hcl]; exact ha.lists.congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => by simp)
  · simp only [setCheck_size] at hj
    rw [hnode, ite_eq_right (by omega)]; exact ha.inactiveNode j hj
  · rw [hnode, ite_eq_right (Ne.symm ht0)]; exact ha.rootCheck

/-! ## The grandchild loop -/

theorem moveGrandchildren_succ (to : Int) (fuel : Nat) (s : Cedar) (c : Nat) :
    moveGrandchildren to (fuel + 1) s c =
      if ((s.setCheck (ixor (s.baseOf to.toNat) c).toNat to).info (ixor (s.baseOf to.toNat) c).toNat).sibling == 0
      then s.setCheck (ixor (s.baseOf to.toNat) c).toNat to
      else moveGrandchildren to fuel (s.setCheck (ixor (s.baseOf to.toNat) c).toNat to)
        ((s.setCheck (ixor (s.baseOf to.toNat) c).toNat to).info (ixor (s.baseOf to.toNat) c).toNat).sibling := rfl

/-- **The grandchild loop of `resolve`** sets the parent of every slot of one chain to `to`, and
changes nothing else. -/
theorem moveGrandchildren_spec {w bo : Nat} : ∀ (fuel : Nat) (s : Cedar) (x : Nat) (L : List Nat),
    s.AllocOK → s.reduced = false → (s.node w).base = (bo : Int) → s.Tail bo x L → L.length < fuel →
    (∀ z ∈ x :: L, bo ^^^ z ≠ w ∧ ¬ s.IsFree (bo ^^^ z) ∧ bo ^^^ z < s.size ∧ bo ^^^ z ≠ 0) →
    (moveGrandchildren (w : Int) fuel s x).AllocOK ∧
    (∀ t, (moveGrandchildren (w : Int) fuel s x).node t =
      if t ∈ (x :: L).map (bo ^^^ ·) then { s.node t with check := (w : Int) } else s.node t) ∧
    (∀ t, (moveGrandchildren (w : Int) fuel s x).info t = s.info t) ∧
    s.Frame (moveGrandchildren (w : Int) fuel s x) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; simp at hf
  | succ fuel ih =>
    intro s x L ha hr hb ht hf hz
    rw [moveGrandchildren_succ]
    have hbo : (ixor (s.baseOf (w : Int).toNat) (x : Int)).toNat = bo ^^^ x := by
      rw [Int.toNat_natCast, baseOf_default s hr, hb, ixor_ofNat, Int.toNat_natCast]
    rw [hbo]
    obtain ⟨hzw, hzF, hzs, hz0⟩ := hz x List.mem_cons_self
    have ha1 : (s.setCheck (bo ^^^ x) (w : Int)).AllocOK := allocOK_setCheck ha hzF hzs hz0 (Int.natCast_nonneg w)
    have hta : bo ^^^ x < s.array.size := ha.shape.lt_array hzs
    have hn1 : ∀ t, (s.setCheck (bo ^^^ x) (w : Int)).node t =
        if t = bo ^^^ x then { s.node t with check := (w : Int) } else s.node t := by
      intro t; simp only [node_setCheck, hta, and_true]; by_cases h : bo ^^^ x = t
      · subst h; simp
      · simp [h, Ne.symm h]
    have hi1 : ∀ t, (s.setCheck (bo ^^^ x) (w : Int)).info t = s.info t := fun _ => rfl
    have hf1 : s.Frame (s.setCheck (bo ^^^ x) (w : Int)) := frame_setCheck _ _ _
    rw [hi1]
    cases L with
    | nil =>
      have h0 : (s.info (bo ^^^ x)).sibling = 0 := ht
      rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨ha1, fun t => ?_, hi1, hf1⟩
      rw [hn1]; simp
    | cons y ys =>
      obtain ⟨t1, t2, t3⟩ := ht
      rw [t1]
      have hy : (y == 0) = false := by simpa using t2
      simp only [hy, Bool.false_eq_true, ↓reduceIte]
      have hb1 : ((s.setCheck (bo ^^^ x) (w : Int)).node w).base = (bo : Int) := by
        rw [hn1, ite_eq_right (Ne.symm hzw)]; exact hb
      have hz1 : ∀ z ∈ y :: ys, bo ^^^ z ≠ w ∧ ¬ (s.setCheck (bo ^^^ x) (w : Int)).IsFree (bo ^^^ z) ∧
          bo ^^^ z < (s.setCheck (bo ^^^ x) (w : Int)).size ∧ bo ^^^ z ≠ 0 := by
        intro z hz'
        obtain ⟨a, b, c, d⟩ := hz z (List.mem_cons_of_mem x hz')
        refine ⟨a, fun hf' => b ⟨hf'.1, hf'.2.1, ?_⟩, c, d⟩
        have := hf'.2.2; rw [hn1] at this; split at this
        · simp at this; have := Int.natCast_nonneg w; omega
        · exact this
      obtain ⟨i1, i2, i3, i4⟩ := ih _ y ys ha1 hr hb1 (t3.congr fun z _ => by rw [hi1]) (by simp at hf ⊢; omega) hz1
      refine ⟨i1, fun t => ?_, fun t => by rw [i3, hi1], hf1.trans i4⟩
      rw [i2, hn1]
      by_cases ht1 : t = bo ^^^ x
      · subst ht1; simp
      · simp only [ht1, ↓reduceIte, List.map_cons, List.mem_cons, false_or]

/-! ## Renaming slots -/

/-- A tail read through another base and another state. -/
theorem Tail.congr2 {s s' : Cedar} {b b' : Nat} : ∀ {x : Nat} {L : List Nat}, s.Tail b x L →
    (∀ z ∈ x :: L, (s'.info (b' ^^^ z)).sibling = (s.info (b ^^^ z)).sibling) → s'.Tail b' x L
  | x, [], h, hs => by
    show (s'.info (b' ^^^ x)).sibling = 0
    rw [hs x List.mem_cons_self]; exact h
  | x, y :: ys, h, hs => by
    refine ⟨by rw [hs x List.mem_cons_self]; exact h.1, h.2.1, Tail.congr2 h.2.2 fun z hz => ?_⟩
    exact hs z (List.mem_cons_of_mem x hz)

/-- **Renaming slots.** If the occupied slots of `t` are the images of those of `s` under an
injective renaming `σ` that fixes the root and preserves parents, labels below the new bases,
terminal values and node info, then `t` is a well-formed trie with the same walks up to `σ` and the
same contents. This is the shape of `resolve`'s relocation of a sibling set. -/
theorem TrieCore.iso {s t : Cedar} (h : s.TrieOK) (ha : s.AllocOK) (hta : t.AllocOK) (σ : Nat → Nat)
    (hred : t.reduced = false) (hσ0 : σ 0 = 0)
    (hinj : ∀ u v, (u = 0 ∨ s.Occ u) → (v = 0 ∨ s.Occ v) → σ u = σ v → u = v)
    (hocc : ∀ u, s.Occ u → t.Occ (σ u))
    (hocc' : ∀ u', t.Occ u' → ∃ u, s.Occ u ∧ σ u = u')
    (hcheck : ∀ u, s.Occ u → (t.node (σ u)).check = ((σ (s.par u) : Nat) : Int))
    (hbase : ∀ u, (u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)) → 0 ≤ (t.node (σ u)).base ∧
        (u = 0 → (t.node (σ u)).base = 0) ∧
        (u ≠ 0 → 256 ≤ (t.node (σ u)).base ∧ (t.node (σ u)).base < t.size) ∧
        ∀ v, s.Occ v → s.par v = u → σ v = t.bse (σ u) ^^^ s.lab v)
    (hterm : ∀ u, s.IsTerm u → (t.node (σ u)).base = (s.node u).base)
    (hinfo : ∀ u, (u = 0 ∨ s.Occ u) → t.info (σ u) = s.info u)
    (hfreeInfo : ∀ u', (t.IsFree u' ∨ t.size ≤ u') → t.info u' = default) :
    t.TrieOK ∧ (∀ P, Bytes P → t.walk 0 P = (s.walk 0 P).map σ) ∧
    (∀ u, (u = 0 ∨ s.Occ u) → t.termValue (σ u) = s.termValue u) ∧ (∀ k, t.contents k = s.contents k) := by
  have hnn : ∀ n : Nat, (0 : Int) ≤ n := fun n => Int.natCast_nonneg n
  have hd0 : (default : Node).check = 0 := rfl
  have hσz : ∀ u, (u = 0 ∨ s.Occ u) → (σ u = 0 ↔ u = 0) := fun u hu =>
    ⟨fun e => hinj u 0 hu (Or.inl rfl) (e.trans hσ0.symm), fun e => by rw [e, hσ0]⟩
  have hparN : ∀ v, s.Occ v → (s.par v = 0 ∨ s.Occ (s.par v)) := fun v hv =>
    ((h.parent v hv).1).imp id (fun h' => h'.1)
  have hparFB : ∀ v, s.Occ v → (s.par v = 0 ∨ (s.Occ (s.par v) ∧ ¬ s.IsTerm (s.par v))) := fun v hv =>
    (h.parent v hv).1
  have hpar : ∀ u, s.Occ u → t.par (σ u) = σ (s.par u) := fun u hu => check_eq_par (hcheck u hu)
  have hlab : ∀ v, s.Occ v → t.lab (σ v) = s.lab v := by
    intro v hv
    show σ v ^^^ t.bse (t.par (σ v)) = s.lab v
    rw [hpar v hv, (hbase _ (hparFB v hv)).2.2.2 v hv rfl, Nat.xor_comm, xor_cancel_left]
  have hTerm : ∀ v, s.Occ v → (t.IsTerm (σ v) ↔ s.IsTerm v) := fun v hv => by
    simp only [IsTerm, hlab v hv]
    exact ⟨fun h' => ⟨hv, h'.2⟩, fun h' => ⟨hocc v hv, h'.2⟩⟩
  -- a slot of `t` whose parent is the image of a node is the image of a child of that node
  have hpre : ∀ u, (u = 0 ∨ s.Occ u) → ∀ x, x < t.size → (t.node x).check = ((σ u : Nat) : Int) →
      ∃ v, s.Occ v ∧ s.par v = u ∧ σ v = x := by
    intro u hu x hxs hx
    have hx0 : x ≠ 0 := by intro e; rw [e, hta.rootCheck] at hx; have := hnn (σ u); omega
    obtain ⟨v, hv, rfl⟩ := hocc' x ⟨hx0, hxs, by rw [hx]; exact hnn _⟩
    refine ⟨v, hv, hinj _ _ (hparN v hv) hu ?_, rfl⟩
    have := hcheck v hv; rw [hx] at this; exact_mod_cast this.symm
  -- children of a full branch
  have hslot : ∀ u, (u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)) → ∀ l, l < 256 → t.bse (σ u) ^^^ l < t.size := by
    intro u hu l hl
    rcases hu with rfl | ⟨hu1, hu2⟩
    · have hb0 := (hbase 0 (Or.inl rfl)).2.1 rfl
      rw [hσ0] at hb0 ⊢
      simp only [bse, hb0, Int.toNat_zero, Nat.zero_xor]
      have := hta.shape.sizeLo; omega
    · have hb := (hbase u (Or.inr ⟨hu1, hu2⟩)).2.2.1 hu1.1
      have hbs : t.bse (σ u) < t.size := by simp only [bse]; omega
      exact xor_lt_size hbs hta.shape.sizeMod hl
  have hKid : ∀ u, (u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)) → ∀ l, l < 256 → (t.Kid (σ u) l ↔ s.Kid u l) := by
    intro u hu l hl
    have huN : u = 0 ∨ s.Occ u := hu.imp id (fun h' => h'.1)
    constructor
    · rintro (⟨h1, rfl⟩ | h1)
      · exact Or.inl ⟨(hσz u huN).1 h1, rfl⟩
      · obtain ⟨v, hv, hpv, hσv⟩ := hpre u huN _ (hslot u hu l hl) h1
        have := (hbase u hu).2.2.2 v hv hpv
        rw [hσv] at this
        have hl' : l = s.lab v := xor_inj_right this
        rw [hl', ← hpv]; exact h.kid_par ha hv
    · rintro (⟨rfl, rfl⟩ | h1)
      · exact Or.inl ⟨hσ0, rfl⟩
      · have hb := (h.fb_base ha (hu.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))).1
        have hch : s.child u l = some (s.bse u ^^^ l) := by
          rw [child_of_base h.reduced hb, ite_eq_left h1]
        obtain ⟨hv, hpv, hlv, _, _⟩ := h.child_some ha hch hl
        right
        rw [← hlv, ← (hbase u hu).2.2.2 _ hv hpv, hcheck _ hv, hpv]
  have hChain : ∀ u, (u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)) → s.ChainOK u → t.ChainOK (σ u) := by
    intro u hu hc
    have huN : u = 0 ∨ s.Occ u := hu.imp id (fun h' => h'.1)
    obtain ⟨rest, htl, hnd, h256, hk⟩ := hc
    have hi := hinfo u huN
    refine ⟨rest, ?_, by rw [hi]; exact hnd, by rw [hi]; exact h256, fun l hl => by rw [hi, hk l hl, hKid u hu l hl]⟩
    rw [hi]
    refine htl.congr2 fun z hz => ?_
    rcases (hk z (h256 z hz)).1 hz with ⟨rfl, rfl⟩ | hkz
    · have hb0 := (hbase 0 (Or.inl rfl)).2.1 rfl
      rw [hσ0] at hb0 ⊢
      have : t.bse 0 = 0 := by simp [bse, hb0]
      rw [this, bse_zero h, Nat.xor_zero]
      have hi0 := hinfo 0 (Or.inl rfl)
      rw [hσ0] at hi0
      rw [hi0]
    · have hb := (h.fb_base ha (hu.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))).1
      have hch : s.child u z = some (s.bse u ^^^ z) := by
        rw [child_of_base h.reduced hb, ite_eq_left hkz]
      obtain ⟨hv, hpv, hlv, _, _⟩ := h.child_some ha hch (h256 z hz)
      have := (hbase u hu).2.2.2 _ hv hpv
      rw [hlv] at this
      rw [← this, hinfo _ (Or.inr hv)]
  -- transitions
  have hnoKids : ∀ u, s.IsTerm u → ∀ x, (t.node x).check ≠ ((σ u : Nat) : Int) := by
    intro u hu x hx
    have hx0 : x ≠ 0 := by intro e; rw [e, hta.rootCheck] at hx; have := hnn (σ u); omega
    by_cases hxs : x < t.size
    · obtain ⟨v, hv, hpv, _⟩ := hpre u (Or.inr hu.1) x hxs hx
      exact h.noKids_term ha hu v (by rw [hv.check, hpv])
    · rw [hta.inactiveNode x (by omega), hd0] at hx
      have := (hσz u (Or.inr hu.1)).1 (by exact_mod_cast hx.symm)
      exact hu.1.1 this
  have hchild : ∀ u, (u = 0 ∨ s.Occ u) → ∀ l, l < 256 → t.child (σ u) l = (s.child u l).map σ := by
    intro u hu l hl
    by_cases hfb : u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)
    · have hb := (h.fb_base ha (hfb.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))).1
      have hbt := (hbase u hfb).1
      rw [child_of_base h.reduced hb, child_of_base hred hbt]
      by_cases hk : (s.node (s.bse u ^^^ l)).check = (u : Int)
      · have hch : s.child u l = some (s.bse u ^^^ l) := by rw [child_of_base h.reduced hb, ite_eq_left hk]
        obtain ⟨hv, hpv, hlv, _, _⟩ := h.child_some ha hch hl
        have hσv := (hbase u hfb).2.2.2 _ hv hpv
        rw [hlv] at hσv
        rw [ite_eq_left hk, ← hσv, hcheck _ hv, hpv, ite_eq_left rfl]
        rfl
      · rw [ite_eq_right hk]
        simp only [Option.map_none]
        rw [ite_eq_right]
        intro hx
        obtain ⟨v, hv, hpv, hσv⟩ := hpre u (hfb.imp id (fun h' => h'.1)) _ (hslot u hfb l hl) hx
        have := (hbase u hfb).2.2.2 v hv hpv
        rw [hσv] at this
        have hl' : l = s.lab v := xor_inj_right this
        apply hk
        rw [hl', ← hpv, (h.par_base ha hv).2.2.1, hv.check]
    · have hu' : s.IsTerm u := by
        rcases hu with rfl | hu
        · exact absurd (Or.inl rfl) hfb
        · apply Classical.byContradiction; intro hnt; exact hfb (Or.inr ⟨hu, hnt⟩)
      rw [child_none_of_noKids (hnoKids u hu'), child_none_of_noKids (h.noKids_term ha hu')]
      rfl
  have hwalk : ∀ P u, Bytes P → (u = 0 ∨ s.Occ u) → t.walk (σ u) P = (s.walk u P).map σ := by
    intro P
    induction P with
    | nil => intro u _ _; rfl
    | cons c cs ih =>
      intro u hb hu
      have hc := hb c List.mem_cons_self
      rw [walk_cons, walk_cons, hchild u hu c hc]
      cases hch : s.child u c with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        exact ih v (fun d hd => hb d (List.mem_cons_of_mem c hd)) (Or.inr (h.child_some ha hch hc).1)
  have hwalk0 : ∀ P, Bytes P → t.walk 0 P = (s.walk 0 P).map σ := fun P hP => by
    have := hwalk P 0 hP (Or.inl rfl); rw [hσ0] at this; exact this
  have htv : ∀ u, (u = 0 ∨ s.Occ u) → t.termValue (σ u) = s.termValue u := by
    intro u hu
    rw [termValue_eq hred, termValue_eq h.reduced]
    by_cases hfb : u = 0 ∨ (s.Occ u ∧ ¬ s.IsTerm u)
    · have hb := (h.fb_base ha (hfb.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))).1
      by_cases hk : (s.node (s.bse u)).check = (u : Int)
      · have hch : s.child u 0 = some (s.bse u) := by
          rw [child_of_base h.reduced hb, Nat.xor_zero, ite_eq_left hk]
        obtain ⟨hv, hpv, hlv, _, _⟩ := h.child_some ha hch (by decide)
        have hσv := (hbase u hfb).2.2.2 _ hv hpv
        rw [hlv, Nat.xor_zero] at hσv
        rw [← hσv, hcheck _ hv, hpv, hterm _ ⟨hv, hlv⟩]
        simp [hk]
      · rw [ite_eq_right (show ¬ ((s.node (s.bse u)).check = ↑u ∧ (s.node (s.bse u)).base ≠ NO_VALUE)
          from fun h' => hk h'.1), ite_eq_right]
        intro hx
        obtain ⟨v, hv, hpv, hσv⟩ := hpre u (hfb.imp id (fun h' => h'.1)) _
          (by have := hslot u hfb 0 (by decide); rwa [Nat.xor_zero] at this) hx.1
        have := (hbase u hfb).2.2.2 v hv hpv
        rw [hσv] at this
        have hl' : s.lab v = 0 := xor_inj_right (this.symm.trans (Nat.xor_zero _).symm)
        apply hk
        have := (h.par_base ha hv).2.2.1
        rw [hl', Nat.xor_zero, hpv] at this
        rw [this, hv.check, hpv]
    · have hu' : s.IsTerm u := by
        rcases hu with rfl | hu
        · exact absurd (Or.inl rfl) hfb
        · apply Classical.byContradiction; intro hnt; exact hfb (Or.inr ⟨hu, hnt⟩)
      rw [ite_eq_right (fun h' => hnoKids u hu' _ h'.1), ite_eq_right (fun h' => h.noKids_term ha hu' _ h'.1)]
  -- the invariant
  have hcore : t.TrieOK := by
    refine ⟨hred, ?_, ?_, ?_, fun u' hu' => ?_, fun n' hn' hnt hx => ?_, fun u' hu' => ?_,
      fun d hd => (by cases hd), fun u' hu' => hfreeInfo u' hu', fun u' hu' => ?_⟩
    · have := (hbase 0 (Or.inl rfl)).2.1 rfl; rwa [hσ0] at this
    · have := hinfo 0 (Or.inl rfl); rw [hσ0] at this; rw [this]; exact h.rootChild
    · have := hChain 0 (Or.inl rfl) h.rootChain; rwa [hσ0] at this
    · obtain ⟨u, hu, rfl⟩ := hocc' u' hu'
      rw [hpar u hu, hlab u hu]
      refine ⟨?_, (h.parent u hu).2⟩
      rcases hparFB u hu with h0 | ⟨h1, h2⟩
      · left; rw [h0, hσ0]
      · right; exact ⟨hocc _ h1, fun h' => h2 ((hTerm _ h1).1 h')⟩
    · obtain ⟨u, hu, rfl⟩ := hocc' n' hn'
      have hnt' : ¬ s.IsTerm u := fun h' => hnt ((hTerm u hu).2 h')
      have hb := (hbase u (Or.inr ⟨hu, hnt'⟩)).2.2.1 hu.1
      exact ⟨hb.1, hb.2, hChain u (Or.inr ⟨hu, hnt'⟩) (h.branch u hu hnt' (by simp)).2.2⟩
    · obtain ⟨u, hu, rfl⟩ := hocc' u' hu'.1
      have ht := (hTerm u hu).1 hu'
      rw [hterm u ht, hinfo u (Or.inr hu)]
      exact h.term u ht
    · obtain ⟨u, hu, rfl⟩ := hocc' u' hu'
      obtain ⟨P, hP⟩ := h.reach u hu
      exact ⟨P, by rw [hwalk0 P (h.walk_node_bytes ha P hP (Or.inr hu)), hP]; rfl⟩
  refine ⟨hcore, hwalk0, htv, fun k => ?_⟩
  by_cases hb : Bytes k
  · unfold contents
    split
    · rw [hwalk0 k hb]
      cases hw : s.walk 0 k with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.bind_some]
        exact htv u ((h.walk_bytes ha k hb hw).imp (fun h' => h'.2) id)
    · rfl
  · rw [hcore.contents_nonbytes hta hb, h.contents_nonbytes ha hb]

end Cedar
end Cedarwood
