/-
# Inserting a new key when the slot is taken

When the slot for a new child of `n` is taken by a child of another node, `follow` calls `resolve`,
which moves one of the two sibling sets to a free region (`Reloc`). The state after the move is a
renaming of a well-formed trie with the new child attached: `relocate_edge` builds that trie `W`
(the final state with the new slot freed and node info copied back through the renaming), applies
`TrieCore.iso` from the state before the move to `W`, and `TrieCore.add` from `W` to the final
state. `updateBytes_insert` combines this with the free-slot case.
-/
import Cedarwood.Reloc

namespace Cedarwood
namespace Cedar

/-! ## Chains as lists -/

/-- A list linked through `nextOf` is a chain. -/
theorem Tail.of_nextOf {s : Cedar} {b : Nat} :
    ∀ (L : List Nat), L ≠ [] → L.Nodup → (∀ x ∈ L.tail, x ≠ 0) →
      (∀ l ∈ L, (s.info (b ^^^ l)).sibling = nextOf L l) → s.Tail b (L.headD 0) L.tail
  | [], h, _, _, _ => absurd rfl h
  | [a], _, _, _, hs => by
    have := hs a (by simp)
    simp [nextOf] at this
    exact this
  | a :: y :: ys, _, hnd, h0, hs => by
    have ha := hs a (by simp)
    simp [nextOf] at ha
    have hay : a ∉ y :: ys := (List.nodup_cons.1 hnd).1
    refine ⟨ha, h0 y (by simp), ?_⟩
    exact Tail.of_nextOf (y :: ys) (by simp) (List.nodup_cons.1 hnd).2
      (fun x hx => h0 x (List.mem_cons_of_mem y hx))
      (fun l hl => by
        have := hs l (List.mem_cons_of_mem a hl)
        have hla : a ≠ l := fun e => hay (e ▸ hl)
        simp only [nextOf, hla, ↓reduceIte] at this
        exact this)

/-- The successor of each label of a chain is its sibling link. -/
theorem Tail.nextOf_eq {s : Cedar} {b : Nat} :
    ∀ {x : Nat} {L : List Nat}, s.Tail b x L → (x :: L).Nodup →
      ∀ l ∈ x :: L, nextOf (x :: L) l = (s.info (b ^^^ l)).sibling
  | x, [], h, _, l, hl => by
    simp at hl; subst hl; simp [nextOf]; exact h.symm
  | x, y :: ys, h, hnd, l, hl => by
    by_cases hxl : x = l
    · subst hxl; simp [nextOf]; exact h.1.symm
    · rcases List.mem_cons.1 hl with e | hl'
      · exact absurd e.symm hxl
      · simp only [nextOf, hxl, ↓reduceIte]
        exact Tail.nextOf_eq h.2.2 (List.nodup_cons.1 hnd).2 l hl'

/-! ## Copying node info through a renaming -/

open Classical in
/-- `t` with the node info at the `σ`-images of `s`'s nodes copied from `s` (`τ` inverts `σ`).
A proof device only: it is the trie that the final state of `resolve` extends by one edge. -/
noncomputable def copyInfo (t s : Cedar) (σ τ : Nat → Nat) : Cedar :=
  { t with ninfos := Array.ofFn (n := t.ninfos.size) fun i =>
      if ∃ u, (u = 0 ∨ s.Occ u) ∧ σ u = i.1 then s.info (τ i.1) else t.info i.1 }

theorem copyInfo_node (t s : Cedar) (σ τ : Nat → Nat) (i : Nat) : (t.copyInfo s σ τ).node i = t.node i := rfl

theorem copyInfo_info_img (t s : Cedar) (σ τ : Nat → Nat) {u : Nat} (hu : u = 0 ∨ s.Occ u)
    (hi : σ u < t.ninfos.size) : (t.copyInfo s σ τ).info (σ u) = s.info (τ (σ u)) := by
  have he : ∃ u', (u' = 0 ∨ s.Occ u') ∧ σ u' = σ u := ⟨u, hu, rfl⟩
  unfold copyInfo info
  simp [Array.getD, hi, he]

theorem copyInfo_info_other (t s : Cedar) (σ τ : Nat → Nat) {i : Nat}
    (hn : ¬ ∃ u, (u = 0 ∨ s.Occ u) ∧ σ u = i) : (t.copyInfo s σ τ).info i = t.info i := by
  unfold copyInfo info
  by_cases hi : i < t.ninfos.size
  · simp [Array.getD, hi, hn]
  · simp [Array.getD, hi]

theorem frame_copyInfo (t s : Cedar) (σ τ : Nat → Nat) : t.Frame (t.copyInfo s σ τ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [copyInfo], rfl, rfl⟩

theorem AllocOK.copyInfo {t : Cedar} (h : t.AllocOK) (s : Cedar) (σ τ : Nat → Nat) :
    (t.copyInfo s σ τ).AllocOK := by
  have hcl : (t.copyInfo s σ τ).classify = t.classify := classify_eq_of_blk (fun _ => rfl) rfl
  refine ⟨⟨h.shape.arraySize, by rw [(frame_copyInfo t s σ τ).ninfosSize]; exact h.shape.ninfosSize,
    h.shape.blocksSize, h.shape.sizeLo, h.shape.sizeHi, h.shape.sizeMod, h.shape.capMod⟩, fun k hk => ?_, ?_,
    h.num, h.trial, h.maxTrial, h.inactive, h.inactiveNode, h.rootCheck⟩
  · obtain ⟨L, hL⟩ := h.free k hk
    exact ⟨L, hL.congr (fun _ _ => rfl) rfl rfl rfl⟩
  · rw [hcl]; exact h.lists.congr rfl (fun _ => rfl) (fun _ => rfl) (fun t => by cases t <;> rfl)

/-! ## Children under a renaming -/

/-- Under a renaming that respects parents and the slots of children, the children of a node and
of its image carry the same labels. -/
theorem kid_iso {s t : Cedar} (h : s.TrieOK) (ha : s.AllocOK) (hta : t.AllocOK) (σ : Nat → Nat)
    (hσ0 : σ 0 = 0)
    (hinj : ∀ u v, (u = 0 ∨ s.Occ u) → (v = 0 ∨ s.Occ v) → σ u = σ v → u = v)
    (hocc' : ∀ u', t.Occ u' → ∃ u, s.Occ u ∧ σ u = u')
    (hcheck : ∀ u, s.Occ u → (t.node (σ u)).check = ((σ (s.par u) : Nat) : Int))
    {u : Nat} (hu : s.Occ u) (hnt : ¬ s.IsTerm u) (hb : t.bse (σ u) < t.size)
    (hkid : ∀ v, s.Occ v → s.par v = u → σ v = t.bse (σ u) ^^^ s.lab v) {l : Nat} (hl : l < 256) :
    t.Kid (σ u) l ↔ s.Kid u l := by
  have hσu : σ u ≠ 0 := fun e => hu.1 (hinj u 0 (Or.inr hu) (Or.inl rfl) (e.trans hσ0.symm))
  constructor
  · rintro (⟨h0, _⟩ | hk)
    · exact absurd h0 hσu
    · have hxs : t.bse (σ u) ^^^ l < t.size := xor_lt_size hb hta.shape.sizeMod hl
      have hx0 : t.bse (σ u) ^^^ l ≠ 0 := by
        intro e; rw [e, hta.rootCheck] at hk; have := Int.natCast_nonneg (σ u); omega
      obtain ⟨v, hv, hσv⟩ := hocc' _ ⟨hx0, hxs, by rw [hk]; exact Int.natCast_nonneg _⟩
      have hpv : s.par v = u := by
        have h1 := hcheck v hv
        rw [hσv, hk] at h1
        have h2 : σ (s.par v) = σ u := by exact_mod_cast h1.symm
        exact hinj _ _ ((h.parent v hv).1.imp id (fun h' => h'.1)) (Or.inr hu) h2
      have hlv : s.lab v = l := by
        have := hkid v hv hpv
        rw [hσv] at this
        exact (xor_inj_right this).symm
      rw [← hlv, ← hpv]; exact h.kid_par ha hv
  · intro hk
    rcases hk with ⟨h0, _⟩ | hk
    · exact absurd h0 hu.1
    · have hb0 := (h.fb_base ha (Or.inr ⟨hu, hnt, by simp⟩)).1
      have hch : s.child u l = some (s.bse u ^^^ l) := by rw [child_of_base h.reduced hb0, ite_eq_left hk]
      obtain ⟨h1, h2, h3, _, _⟩ := h.child_some ha hch hl
      right
      have := hcheck _ h1
      rw [hkid _ h1 h2, h3, h2] at this
      exact this

theorem headD_cons_tail : ∀ (L : List Nat), L ≠ [] → L.headD 0 :: L.tail = L
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-! ## The relocated state -/

section Edge
variable {s1 : Cedar} {M B' B : Nat} {L : List Nat} {flag : Bool} {c n T : Nat}

/-- Moving back undoes the renaming on nodes. -/
theorem Setup.rσ_inv (h : s1.Setup M B' B L flag c n T) {D : List Nat} (hD : ∀ l ∈ D, l ∈ L) {u : Nat}
    (hu : u = 0 ∨ s1.Occ u) : rσ B B' flag c D (rσ B' B flag c D u) = u := by
  by_cases hm : ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l
  · obtain ⟨l, hl, h1, rfl⟩ := hm
    rw [rσ_moved hl h1, rσ_moved hl h1]
  · rw [rσ_unmoved hm]
    apply rσ_unmoved
    rintro ⟨l, hl, _, rfl⟩
    have hF := h.newFree l (hD l hl)
    rcases hu with h0 | hu
    · rw [h0] at hF; exact not_free_zero s1 hF
    · exact hu.not_free hF

/-- **The relocated state is the old trie, renamed, with one edge added**: after `resolve`'s loop,
the new child of `n` (at the new slot of `c` when `M = n`'s children moved, else at the conflicting
slot `T`) is attached, the invariants hold, and the only new key is the empty extension of `P`
when `c = 0`. -/
theorem relocate_edge (h : s1.Setup M B' B L flag c n T) (hL0 : ∀ x ∈ L.tail, x ≠ 0) {P : List Nat}
    (hw : s1.walk 0 P = some n) (hP : Bytes P) {V : Cedar} {fN : Nat}
    (hV : relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c L
      ((if flag && L.headD 0 == c then s1.setChild M c else s1).setBase M (B : Int)) n = (V, fN)) :
    V.AllocOK ∧ V.TrieCore (if c = 0 then none else some (if flag then B ^^^ c else T)) ∧
    (V.node (if flag then B ^^^ c else T)).base = (if c ≠ 0 then -1 else 0) ∧
    (V.info (if flag then B ^^^ c else T)).child = 0 ∧
    V.walk 0 (P ++ [c]) = some (if flag then B ^^^ c else T) ∧
    (∀ k, V.contents k = if c = 0 ∧ k = P then some 0 else s1.contents k) ∧ V.entries = s1.entries := by
  have hi := relocLoop_spec h L [] _ n (List.nil_append L) (Inv.init h)
  rw [hV] at hi
  simp only at hi
  generalize hm : (if flag then B ^^^ c else T) = m
  have hsub : ∀ l ∈ L, l ∈ L := fun _ h' => h'
  have hr := hi.reduced
  have hsz := hi.size
  have hσ0 : rσ B' B flag c L 0 = 0 := rσ_unmoved (by
    rintro ⟨l, hl, hm', he⟩; exact (h.oldKid hl hm').1.1 he.symm)
  have hσn0 : rσ B' B flag c L n ≠ 0 := fun e =>
    h.n0 (h.rσ_inj hsub (Or.inr h.nocc) (Or.inl rfl) (e.trans hσ0.symm))
  have hnM' : ¬ flag = true → n ≠ M := fun hfl e => by
    have hfl' : flag = false := by simpa using hfl
    exact h.Tpar ((h.nflagM hfl').symm.trans e.symm)
  have hmL : (flag = true → c ∈ L) ∧ (flag = false → s1.lab T ∈ L) := by
    refine ⟨fun hf => (h.flagM hf).2, fun hf => ?_⟩
    have hk := h.trie.kid_par h.alloc h.Tocc
    rw [← h.nflagM hf] at hk
    exact ((h.kids _ (h.trie.parent T h.Tocc).2).1 hk).1
  -- the new child
  have hm01 : m ≠ 0 ∧ m < s1.size := by
    rw [← hm]
    by_cases hfl : flag = true
    · rw [ite_eq_left hfl]; exact ⟨(h.newFree c (h.flagM hfl).2).1, (h.newFree c (h.flagM hfl).2).2.1⟩
    · rw [ite_eq_right hfl]; exact ⟨h.Tocc.1, h.Tocc.2.1⟩
  have hmnode : V.node m = ⟨if c ≠ 0 then -1 else 0, rσ B' B flag c L n⟩ := by
    rw [← hm]
    by_cases hfl : flag = true
    · rw [ite_eq_left hfl, hi.nodeNew.1 hfl (h.flagM hfl).2, ← (h.flagM hfl).1, h.rσ_M hsub]
    · have hfl' : flag = false := by simpa using hfl
      rw [ite_eq_right hfl, hi.nodeNew.2 hfl' (hmL.2 hfl')]
  have hmchild : (V.info m).child = 0 := by
    rw [← hm]
    by_cases hfl : flag = true
    · rw [ite_eq_left hfl]; exact hi.childNew.1 hfl (h.flagM hfl).2
    · have hfl' : flag = false := by simpa using hfl
      rw [ite_eq_right hfl]; exact hi.childNew.2 hfl' (hmL.2 hfl')
  have hmF : ¬ V.IsFree m := fun hf => by
    have := hf.2.2; rw [hmnode] at this; simp only at this
    have := Int.natCast_nonneg (rσ B' B flag c L n); omega
  have hmimg : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c L u ≠ m := by
    intro u hu e
    rw [← hm] at e
    by_cases hmv : ∃ l ∈ L, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l
    · obtain ⟨l, hl, hm', rfl⟩ := hmv
      rw [rσ_moved hl hm'] at e
      by_cases hfl : flag = true
      · rw [ite_eq_left hfl] at e; exact hm' ⟨hfl, xor_inj_right e⟩
      · rw [ite_eq_right hfl] at e; exact h.Tocc.not_free (by rw [← e]; exact h.newFree l hl)
    · rw [rσ_unmoved hmv] at e
      by_cases hfl : flag = true
      · rw [ite_eq_left hfl] at e
        have hF := h.newFree c (h.flagM hfl).2
        rw [← e] at hF
        rcases hu with h0 | hu
        · rw [h0] at hF; exact not_free_zero s1 hF
        · exact hu.not_free hF
      · rw [ite_eq_right hfl] at e
        apply hmv
        have hfl' : flag = false := by simpa using hfl
        refine ⟨s1.lab T, hmL.2 hfl', fun ⟨h1, _⟩ => hfl h1, ?_⟩
        rw [e]
        have := (h.trie.par_base h.alloc h.Tocc).2.2.1
        rw [← h.nflagM hfl', h.bseM] at this
        exact this.symm
  have hbseV : ∀ u, (u = 0 ∨ s1.Occ u) → V.bse (rσ B' B flag c L u) = if u = M then B else s1.bse u := by
    intro u hu
    unfold bse; rw [hi.node u hu]
    by_cases huM : u = M
    · rw [ite_eq_left huM, ite_eq_left huM]; simp
    · rw [ite_eq_right huM, ite_eq_right huM]
  -- free the new slot, and copy the old node info to the images
  obtain ⟨ha', hfree', hnode', hinfoE', hinfo', _, hframe', _⟩ :=
    pushENode_spec hi.alloc hm01.1 (by rw [hsz]; exact hm01.2) (by rw [hmnode]; exact Int.natCast_nonneg _)
  generalize hV' : V.pushENode m = V' at ha' hfree' hnode' hinfoE' hinfo' hframe'
  generalize hW : V'.copyInfo s1 (rσ B' B flag c L) (rσ B B' flag c L) = W
  have hWa : W.AllocOK := by rw [← hW]; exact ha'.copyInfo _ _ _
  have hWf : V'.Frame W := by rw [← hW]; exact frame_copyInfo _ _ _ _
  have hWn : ∀ t, W.node t = V'.node t := fun t => by rw [← hW]; rfl
  have hWsz : W.size = s1.size := by rw [hWf.size, hframe'.size, hsz]
  have hWF : ∀ t, W.IsFree t ↔ V'.IsFree t := fun t => by simp only [IsFree, hWn, hWf.size]
  have hWimg : ∀ u, (u = 0 ∨ s1.Occ u) → W.info (rσ B' B flag c L u) = s1.info u := by
    intro u hu
    rw [← hW, copyInfo_info_img _ _ _ _ hu (by
      rw [hframe'.ninfosSize]; exact hi.alloc.shape.lt_ninfos (by rw [hsz]; exact h.rσ_lt hsub hu)),
      h.rσ_inv hsub hu]
  have hWoth : ∀ t, (¬ ∃ u, (u = 0 ∨ s1.Occ u) ∧ rσ B' B flag c L u = t) → W.info t = V'.info t :=
    fun t ht => by rw [← hW, copyInfo_info_other _ _ _ _ ht]
  have hnW : ∀ u, (u = 0 ∨ s1.Occ u) → W.node (rσ B' B flag c L u) = V.node (rσ B' B flag c L u) :=
    fun u hu => by rw [hWn, hnode' _ (hmimg u hu) (hi.image_occ h hu)]
  -- the renaming from the state before the move to `W`
  have hocc : ∀ u, s1.Occ u → W.Occ (rσ B' B flag c L u) := fun u hu => by
    refine ⟨fun e => hu.1 (h.rσ_inj hsub (Or.inr hu) (Or.inl rfl) (e.trans hσ0.symm)), ?_, ?_⟩
    · rw [hWsz]; exact h.rσ_lt hsub (Or.inr hu)
    · rw [hnW u (Or.inr hu), hi.node u (Or.inr hu), ite_eq_right hu.1]; exact Int.natCast_nonneg _
  have hocc' : ∀ u', W.Occ u' → ∃ u, s1.Occ u ∧ rσ B' B flag c L u = u' := by
    rintro u' ⟨h0, hs, hc⟩
    rw [hWsz] at hs
    rw [hWn] at hc
    have hnf' : ¬ V'.IsFree u' := fun hf => by have := hf.2.2; omega
    have hnf : ¬ V.IsFree u' := fun hf => hnf' ((hfree' u').2 (Or.inl hf))
    have hum : u' ≠ m := fun e => hnf' ((hfree' u').2 (Or.inr e))
    rw [hi.free] at hnf
    by_cases hnew : ∃ l ∈ L, u' = B ^^^ l
    · obtain ⟨l, hl, rfl⟩ := hnew
      by_cases hmc : flag = true ∧ l = c
      · exfalso; apply hum; rw [← hm, ite_eq_left hmc.1, hmc.2]
      · exact ⟨B' ^^^ l, (h.oldKid hl hmc).1, rσ_moved hl hmc⟩
    · have hfree1 : ¬ s1.IsFree u' := fun hf => hnf (Or.inl ⟨hf, fun l hl e => hnew ⟨l, hl, e⟩⟩)
      have hocc1 : s1.Occ u' := ⟨h0, hs, by
        apply Classical.byContradiction; intro hlt; exact hfree1 ⟨h0, hs, by omega⟩⟩
      refine ⟨u', hocc1, rσ_unmoved ?_⟩
      rintro ⟨l, hl, hm', he⟩
      apply hnf; right
      refine ⟨l, hl, hm', he, fun ⟨hfl, hT⟩ => hum ?_⟩
      rw [← hm, ite_eq_right (by simp [hfl])]; exact hT
  have hcheck : ∀ u, s1.Occ u →
      (W.node (rσ B' B flag c L u)).check = ((rσ B' B flag c L (s1.par u) : Nat) : Int) :=
    fun u hu => by rw [hnW u (Or.inr hu), hi.node u (Or.inr hu), ite_eq_right hu.1]
  have hbase : ∀ u, (u = 0 ∨ (s1.Occ u ∧ ¬ s1.IsTerm u)) → 0 ≤ (W.node (rσ B' B flag c L u)).base ∧
      (u = 0 → (W.node (rσ B' B flag c L u)).base = 0) ∧
      (u ≠ 0 → 256 ≤ (W.node (rσ B' B flag c L u)).base ∧ (W.node (rσ B' B flag c L u)).base < W.size) ∧
      ∀ v, s1.Occ v → s1.par v = u → rσ B' B flag c L v = W.bse (rσ B' B flag c L u) ^^^ s1.lab v := by
    intro u hu
    have hu' : u = 0 ∨ s1.Occ u := hu.imp id (fun h' => h'.1)
    have hWb : (W.node (rσ B' B flag c L u)).base = if u = M then (B : Int) else (s1.node u).base := by
      rw [hnW u hu', hi.node u hu']
    have hWbse : W.bse (rσ B' B flag c L u) = if u = M then B else s1.bse u := by
      unfold bse; rw [hWb]
      by_cases huM : u = M
      · rw [ite_eq_left huM, ite_eq_left huM]; simp
      · rw [ite_eq_right huM, ite_eq_right huM]
    rw [hWb, hWbse, hWsz]
    by_cases huM : u = M
    · rw [ite_eq_left huM, ite_eq_left huM]
      refine ⟨Int.natCast_nonneg _, fun h0 => absurd (huM.symm.trans h0) h.M0,
        fun _ => ⟨by have := h.Blo; omega, by have := h.Bhi; omega⟩, fun v hv hpv => ?_⟩
      have hk := h.trie.kid_par h.alloc hv
      rw [hpv, huM] at hk
      obtain ⟨hlL, hlm⟩ := (h.kids _ (h.trie.parent v hv).2).1 hk
      have hv' : B' ^^^ s1.lab v = v := by
        have := (h.trie.par_base h.alloc hv).2.2.1
        rw [hpv, huM, h.bseM] at this; exact this
      have := rσ_moved (B' := B') (B := B) (flag := flag) (c := c) hlL hlm
      rw [hv'] at this; exact this
    · simp only [huM, ↓reduceIte]
      have hfb := h.trie.fb_base h.alloc (hu.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))
      refine ⟨hfb.1, fun h0 => by rw [h0]; exact h.trie.rootBase, fun hu0 => ?_, fun v hv hpv => ?_⟩
      · rcases hu with h0 | ⟨h1, h2⟩
        · exact absurd h0 hu0
        · have := h.trie.branch u h1 h2 (by simp); exact ⟨this.1, this.2.1⟩
      · have hunm : rσ B' B flag c L v = v := rσ_unmoved (by
          rintro ⟨l, hl, hm', rfl⟩
          exact huM (hpv.symm.trans (h.oldKid hl hm').2.1))
        rw [hunm]
        have := (h.trie.par_base h.alloc hv).2.2.1
        rw [hpv] at this; exact this.symm
  have hterm : ∀ u, s1.IsTerm u → (W.node (rσ B' B flag c L u)).base = (s1.node u).base := fun u hu => by
    rw [hnW u (Or.inr hu.1), hi.node u (Or.inr hu.1)]
    have huM : u ≠ M := fun e => h.Mnt (e ▸ hu)
    simp [huM]
  have hfreeInfo : ∀ u', (W.IsFree u' ∨ W.size ≤ u') → W.info u' = default := by
    intro u' hu'
    have hnot : ¬ ∃ u, (u = 0 ∨ s1.Occ u) ∧ rσ B' B flag c L u = u' := by
      rintro ⟨u, hu, rfl⟩
      rcases hu' with hf | hs
      · rcases hu with h0 | hu
        · rw [h0, hσ0] at hf; exact hf.1 rfl
        · have := (hocc u hu).2.2; have := hf.2.2; omega
      · have := h.rσ_lt hsub hu; rw [hWsz] at hs; omega
    rw [hWoth u' hnot]
    by_cases hum : u' = m
    · rw [hum]; exact hinfoE'
    · rw [hinfo' u' hum]
      apply hi.freeInfo
      rcases hu' with hf | hs
      · rcases (hfree' u').1 ((hWF u').1 hf) with h1 | h1
        · exact Or.inl h1
        · exact absurd h1 hum
      · exact Or.inr (by rw [hWsz, ← hsz] at hs; exact hs)
  obtain ⟨hWt, hWwalk, _, hWcont⟩ := TrieCore.iso h.trie h.alloc hWa (rσ B' B flag c L)
    (by rw [hWf.reduced, hframe'.reduced]; exact hr) hσ0 (fun u v hu hv e => h.rσ_inj hsub hu hv e)
    hocc hocc' hcheck hbase hterm hWimg hfreeInfo
  -- the children of a branch and of its image
  have hkidW : ∀ u, s1.Occ u → ¬ s1.IsTerm u → ∀ l, l < 256 →
      (W.Kid (rσ B' B flag c L u) l ↔ s1.Kid u l) := by
    intro u hu hnt l hl
    obtain ⟨hb1, _, hb2, hb3⟩ := hbase u (Or.inr ⟨hu, hnt⟩)
    refine kid_iso h.trie h.alloc hWa _ hσ0 (fun u v hu hv e => h.rσ_inj hsub hu hv e) hocc' hcheck hu hnt ?_
      (fun v hv hpv => hb3 v hv hpv) hl
    have := hb2 hu.1
    unfold bse; omega
  have hw' : W.walk 0 P = some (rσ B' B flag c L n) := by rw [hWwalk P hP, hw]; rfl
  -- `W` gains the new edge
  have hA : Added W V (rσ B' B flag c L n) m c := by
    refine ⟨by rw [hWf.reduced, hframe'.reduced], by rw [hWf.size, hframe'.size], fun t => ?_, hmnode,
      by rw [hnW n (Or.inr h.nocc)], fun t ht1 _ htf => ?_, fun t htp => ?_, fun t htm htk => ?_,
      by rw [hWf.entries, hframe'.entries]⟩
    · rw [hWF, hfree' t]
      constructor
      · intro hf; exact ⟨Or.inl hf, fun e => hmF (e ▸ hf)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
    · rw [hWn, hnode' t ht1 (fun hf => htf ((hWF t).2 ((hfree' t).2 (Or.inl hf))))]
    · by_cases himg : ∃ u, (u = 0 ∨ s1.Occ u) ∧ rσ B' B flag c L u = t
      · obtain ⟨u, hu, rfl⟩ := himg
        have hun : u ≠ n := fun e => htp (by rw [e])
        rw [hWimg u hu]; exact hi.child u hu hun
      · rw [hWoth t himg]
        by_cases htm : t = m
        · rw [htm, hinfoE', hmchild]; rfl
        · rw [hinfo' t htm]
    · by_cases himg : ∃ u, (u = 0 ∨ s1.Occ u) ∧ rσ B' B flag c L u = t
      · obtain ⟨u, hu, rfl⟩ := himg
        rw [hWimg u hu]
        by_cases hmv : ∃ l ∈ L, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l
        · obtain ⟨l, hl, hm', rfl⟩ := hmv
          by_cases hfl : flag = true
          · -- a child of `M = n` is a child of the new edge's parent
            exfalso
            have hMn := (h.flagM hfl).1
            have hk : s1.Kid M l := (h.kids l (h.lt l hl)).2 ⟨hl, hm'⟩
            have hkW : W.Kid (rσ B' B flag c L n) l := by
              rw [← hMn]; exact (hkidW M h.Mocc h.Mnt l (h.lt l hl)).2 hk
            apply htk l (h.lt l hl) (Or.inr hkW)
            rw [rσ_moved hl hm', hbseV n (Or.inr h.nocc), ite_eq_left hMn.symm]
          · have hfl' : flag = false := by simpa using hfl
            rw [rσ_moved hl hm', hi.sibNew l hl]
            exact h.next hfl' l hl
        · by_cases hc : flag = false ∧ s1.Occ u ∧ s1.par u = n
          · -- a child of `n` is a child of the new edge's parent
            exfalso
            obtain ⟨hfl, hu1, hpu⟩ := hc
            have hk := h.trie.kid_par h.alloc hu1
            rw [hpu] at hk
            have hl := (h.trie.parent u hu1).2
            apply htk (s1.lab u) hl (Or.inr ((hkidW n h.nocc h.nnt _ hl).2 hk))
            rw [rσ_unmoved hmv, hbseV n (Or.inr h.nocc), ite_eq_right (hnM' (by simp [hfl]))]
            have := (h.trie.par_base h.alloc hu1).2.2.1; rw [hpu] at this; exact this.symm
          · exact hi.sibOld u hu hmv hc
      · rw [hWoth t himg, hinfo' t htm]
  have hmc : m = V.bse (rσ B' B flag c L n) ^^^ c := by
    rw [hbseV n (Or.inr h.nocc), ← hm]
    by_cases hfl : flag = true
    · rw [ite_eq_left hfl, ite_eq_left (h.flagM hfl).1.symm]
    · rw [ite_eq_right hfl, ite_eq_right (hnM' hfl), h.Tslot]
  have hbaseP : 0 ≤ (V.node (rσ B' B flag c L n)).base ∧
      (rσ B' B flag c L n = 0 → (V.node (rσ B' B flag c L n)).base = 0) ∧
      (rσ B' B flag c L n ≠ 0 → 256 ≤ (V.node (rσ B' B flag c L n)).base ∧
        (V.node (rσ B' B flag c L n)).base < W.size) := by
    obtain ⟨b1, _, b3, _⟩ := hbase n (Or.inr ⟨h.nocc, h.nnt⟩)
    rw [hnW n (Or.inr h.nocc)] at b1 b3
    exact ⟨b1, fun e => absurd e hσn0, fun _ => b3 h.n0⟩
  have hchain : ∃ rest', V.Tail (V.bse (rσ B' B flag c L n)) (V.info (rσ B' B flag c L n)).child rest' ∧
      ((V.info (rσ B' B flag c L n)).child :: rest').Nodup ∧
      (∀ l ∈ (V.info (rσ B' B flag c L n)).child :: rest', l < 256) ∧
      ∀ l, l < 256 → (l ∈ (V.info (rσ B' B flag c L n)).child :: rest' ↔ l = c ∨ W.Kid (rσ B' B flag c L n) l) := by
    by_cases hfl : flag = true
    · have hMn := (h.flagM hfl).1
      have hcL := (h.flagM hfl).2
      have hσn : rσ B' B flag c L n = M := by rw [← hMn]; exact h.rσ_M hsub
      have hLne : L ≠ [] := fun e => by rw [e] at hcL; simp at hcL
      have hbM : V.bse M = B := by
        have := hbseV M (Or.inr h.Mocc); rwa [h.rσ_M hsub, ite_eq_left rfl] at this
      rw [hσn, hi.childM, hbM]
      have hht := headD_cons_tail L hLne
      refine ⟨L.tail, Tail.of_nextOf L hLne h.nodup hL0 hi.sibNew, by rw [hht]; exact h.nodup,
        by rw [hht]; exact h.lt, fun l hl => ?_⟩
      have hkM : W.Kid M l ↔ s1.Kid M l := by
        have := hkidW M h.Mocc h.Mnt l hl; rwa [h.rσ_M hsub] at this
      rw [hht, hkM, h.kids l hl]
      constructor
      · intro hlL
        by_cases hlc : l = c
        · exact Or.inl hlc
        · exact Or.inr ⟨hlL, fun ⟨_, e⟩ => hlc e⟩
      · rintro (hlc | ⟨hlL, _⟩)
        · rw [hlc]; exact hcL
        · exact hlL
    · have hfl' : flag = false := by simpa using hfl
      obtain ⟨rest', ht, hnd, h256, hk⟩ := hi.nchain hfl'
      rw [hbseV n (Or.inr h.nocc), ite_eq_right (hnM' hfl)]
      refine ⟨rest', ht, hnd, h256, fun l hl => ?_⟩
      rw [hk l hl, hkidW n h.nocc h.nnt l hl]
      constructor
      · rintro (h1 | ⟨_, h1⟩)
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro (h1 | h1)
        · exact Or.inr ⟨hmL.2 hfl', h1⟩
        · exact Or.inl h1
  have hpfb : rσ B' B flag c L n = 0 ∨ (W.Occ (rσ B' B flag c L n) ∧ ¬ W.IsTerm (rσ B' B flag c L n)) :=
    hWt.walk_fb hWa hw' hP (h.trie.walk_zero_free h.alloc hw (Or.inr ⟨h.nocc, h.nnt⟩))
  obtain ⟨hVt, _, hVw, hVc⟩ := hWt.add hWa hi.alloc hA (Or.inl rfl) hpfb ((hWF m).2 ((hfree' m).2 (Or.inr rfl)))
    h.cL hmc hbaseP (fun _ => by rw [hnW n (Or.inr h.nocc)]) hchain
  refine ⟨hi.alloc, hVt, by rw [hmnode], hmchild, hVw P hw', fun k => ?_, hi.entries⟩
  rw [hVc k, hWcont k]
  by_cases hkP : k = P
  · subst hkP; simp [hw']
  · have : ¬ W.walk 0 k = some (rσ B' B flag c L n) := fun h' => hkP (walk_inj hWa.rootCheck k h' hw')
    simp [hkP, this]

end Edge

/-! ## `follow` when the slot is taken -/

/-- A slot of block 0 is a child of the root. -/
theorem TrieCore.par_zero_of_lt {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) {t : Nat}
    (ht : s.Occ t) (hlt : t < 256) : s.par t = 0 := by
  rcases h.par_branch ht with h0 | ⟨h1, h2, h3⟩
  · exact h0
  · exfalso
    have hb := (h.branch _ h1 h2 h3).1
    have hx := (h.par_base ha ht).2.2.1
    have hl := (h.parent t ht).2
    have := xor_div (s.bse (s.par t)) hl
    rw [hx] at this
    have hbse : 256 ≤ s.bse (s.par t) := by simp only [bse]; omega
    omega

/-- `find_place` for a single label, `find_places` for several: every requested slot is free at the
returned base, and nothing the trie can see changes. -/
theorem findSlots_trie {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {L : List Nat} (hL : L ≠ [])
    (h256 : ∀ l ∈ L, l < 256) {F : Cedar × Int}
    (hF : (if L.length == 1 then s.findPlace else s.findPlaces L) = F) :
    F.1.AllocOK ∧ F.1.TrieOK ∧ 0 ≤ F.2 ∧ 256 ≤ F.2.toNat ∧ (∀ l ∈ L, F.1.IsFree (F.2.toNat ^^^ L.headD 0 ^^^ l)) ∧
    F.1.reduced = s.reduced ∧ F.1.entries = s.entries ∧ (∀ t, t < s.size → F.1.node t = s.node t) ∧
    (∀ t, F.1.info t = s.info t) ∧ (∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → F.1.walk n P = s.walk n P) ∧
    (∀ k, F.1.contents k = s.contents k) ∧ (∀ t, F.1.Occ t ↔ s.Occ t) := by
  subst hF
  by_cases h1 : L.length = 1
  · obtain ⟨l0, rfl⟩ : ∃ l0, L = [l0] := by
      match L, h1 with
      | [a], _ => exact ⟨a, rfl⟩
      | [], h1 => simp at h1
      | _ :: _ :: _, h1 => simp at h1
    simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := findPlace_trie h ha
    refine ⟨a1, a2, a5, a4, fun l hl => ?_, a6, a7, a8, a9, a10, a11, a12⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.headD_cons]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact a3
  · have h1' : (L.length == 1) = false := by simpa using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c0, rest, rfl⟩ := List.exists_cons_of_ne_nil hL
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := findPlaces_trie h ha h256
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-- **`follow` when the slot is taken by a child of another node**: `resolve` relocates one of the
two sibling sets, and the new child is attached. -/
theorem follow_conflict_edge {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {P : List Nat} {n c : Nat}
    (hw : s.walk 0 P = some n) (hP : Bytes P) (hn : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n)) (hc : c < 256)
    (hT : s.Occ (s.bse n ^^^ c)) (hTn : s.par (s.bse n ^^^ c) ≠ n) :
    NewEdge s P c (s.follow n c) := by
  have hr := h.reduced
  have hsh := ha.shape
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hTn
    refine h.par_zero_of_lt ha hT ?_
    rw [bse_zero h]; simpa using hc
  obtain ⟨hno, hnnt⟩ : s.Occ n ∧ ¬ s.IsTerm n := hn.resolve_left hn0
  have hfbn := h.fb_base ha (Or.inr ⟨hno, hnnt, by simp⟩)
  have hbN : s.baseOf n = (s.bse n : Int) := by rw [baseOf_default s hr]; exact bse_cast hfbn.1
  have hT256 : 256 ≤ s.bse n ^^^ c := by
    have := xor_div (s.bse n) hc; have := hfbn.2.2.2 hn0; omega
  generalize hTd : s.bse n ^^^ c = T at hT hTn hT256
  generalize hpd : s.par T = p at hTn
  have hpT : (s.node T).check = (p : Int) := by rw [← hpd]; exact hT.check
  have hp0 : p ≠ 0 := fun e => by
    have hx := (h.par_base ha hT).2.2.1
    rw [hpd, e, bse_zero h, Nat.zero_xor] at hx
    have := (h.parent T hT).2
    omega
  obtain ⟨hpo, hpnt⟩ : s.Occ p ∧ ¬ s.IsTerm p := by
    rcases (h.parent T hT).1 with h0 | h1
    · rw [hpd] at h0; exact absurd h0 hp0
    · rw [hpd] at h1; exact h1
  have hfbp := h.fb_base ha (Or.inr ⟨hpo, hpnt, by simp⟩)
  have hbP : s.baseOf p = (s.bse p : Int) := by rw [baseOf_default s hr]; exact bse_cast hfbp.1
  have hxT : ixor (s.bse n : Int) (c : Int) = (T : Int) := by rw [ixor_ofNat, hTd]
  -- `follow` calls `resolve`
  have hfol : s.follow n c = s.resolve n (s.bse n : Int) c := by
    unfold follow
    simp only [hbN, hxT, Int.toNat_natCast, hpT]
    have h1 : ((s.bse n : Int) < 0 || decide ((p : Int) < 0)) = false := by simp
    have h2 : ((p : Int) != (n : Int)) = true := by
      rw [bne_iff_ne]; exact fun e => hTn (by exact_mod_cast e)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rw [hfol]
  unfold resolve
  simp only [hxT, Int.toNat_natCast, hpT, hbP]
  generalize hflag : s.consult (s.bse n : Int) (s.bse p : Int) (s.info n).child (s.info p).child = flag
  -- the node whose children move
  obtain ⟨M, hM⟩ : ∃ M, M = if flag = true then n else p := ⟨_, rfl⟩
  have hMn : flag = true → M = n := fun hf => by rw [hM, ite_eq_left hf]
  have hMp : flag = false → M = p := fun hf => by rw [hM, ite_eq_right (by simp [hf])]
  have hMo : s.Occ M ∧ ¬ s.IsTerm M := by
    by_cases hf : flag = true
    · rw [hMn hf]; exact ⟨hno, hnnt⟩
    · rw [hMp (by simpa using hf)]; exact ⟨hpo, hpnt⟩
  have hfrm : (if flag = true then (n : Int) else (p : Int)) = (M : Int) := by
    rw [hM]; by_cases hf : flag = true <;> simp [hf]
  have hbase' : (if flag = true then (s.bse n : Int) else (s.bse p : Int)) = (s.bse M : Int) := by
    rw [hM]; by_cases hf : flag = true <;> simp [hf]
  have hLM : (if flag = true then s.setChildren (s.bse n : Int) (s.info n).child c true
      else s.setChildren (s.bse p : Int) (s.info p).child 255 false) =
      s.setChildren (s.bse M : Int) (s.info M).child (if flag = true then c else 255) flag := by
    rw [hM]; by_cases hf : flag = true
    · simp [hf]
    · have hf' : flag = false := by simpa using hf
      simp [hf']
  rw [hLM, hfrm, hbase']
  simp only [Int.toNat_natCast]
  -- the sibling set that moves
  have hfbM := h.fb_base ha (Or.inr ⟨hMo.1, hMo.2, by simp⟩)
  obtain ⟨rest, htM, hndM, h256M, hkM⟩ := (h.branch M hMo.1 hMo.2 (by simp)).2.2
  have hlen : rest.length ≤ 256 := by
    have := pigeonhole 256 _ hndM h256M; simp at this; omega
  have hcK : flag = true → c ∉ (s.info M).child :: rest := fun hf hcm => by
    have hk := (hkM c hc).1 hcm
    rw [hMn hf] at hk
    rcases hk with ⟨h0, _⟩ | hk
    · exact hn0 h0
    · rw [hTd, hpT] at hk; exact hTn (by exact_mod_cast hk)
  obtain ⟨A, Bs, hLeq, hAB, hL0⟩ := setChildren_spec htM hlen (if flag = true then c else 255) flag
  generalize hL : s.setChildren (s.bse M : Int) (s.info M).child (if flag = true then c else 255) flag = L
    at hLeq hL0 ⊢
  have hmid : (if flag = true then [if flag = true then c else 255] else []) = (if flag = true then [c] else []) := by
    by_cases hf : flag = true
    · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hf]
    · rw [ite_eq_right hf, ite_eq_right hf]
  rw [hmid] at hLeq hL0
  have hLtail0 : ∀ x ∈ L.tail, x ≠ 0 := by
    rw [hLeq]; exact hL0 (fun hf => by rw [ite_eq_left hf]; exact hcK hf)
  have hLmem : ∀ l, l ∈ L ↔ l ∈ (s.info M).child :: rest ∨ (flag = true ∧ l = c) := by
    intro l
    rw [hLeq, ← hAB, List.mem_append, List.mem_append, List.mem_append]
    by_cases hf : flag = true
    · rw [ite_eq_left hf, List.mem_singleton]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr ⟨hf, h1⟩
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | ⟨_, h1⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
        · exact Or.inl (Or.inr h1)
    · rw [ite_eq_right hf]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl (Or.inl h1)
        · simp at h1
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | ⟨h2, _⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
        · exact absurd h2 hf
  have hLc : flag = false → L = (s.info M).child :: rest := fun hf => by
    rw [hLeq, ite_eq_right (by simp [hf]), List.append_nil, hAB]
  have hLnd : L.Nodup := by
    rw [hLeq]
    by_cases hf : flag = true
    · rw [ite_eq_left hf, List.append_assoc, List.singleton_append,
        (List.perm_middle (a := c) (l₁ := A) (l₂ := Bs)).nodup_iff, List.nodup_cons, hAB]
      exact ⟨hcK hf, hndM⟩
    · rw [ite_eq_right hf, List.append_nil, hAB]; exact hndM
  have hL256 : ∀ l ∈ L, l < 256 := fun l hl => by
    rcases (hLmem l).1 hl with h1 | ⟨_, h1⟩
    · exact h256M l h1
    · rw [h1]; exact hc
  have hLne : L ≠ [] := fun e => by
    have := (hLmem (s.info M).child).2 (Or.inl List.mem_cons_self); rw [e] at this; simp at this
  have hLhd : L.headD 0 ∈ L := by
    obtain ⟨a, L', hL'⟩ := List.exists_cons_of_ne_nil hLne; rw [hL']; simp
  -- the free region
  generalize hF : (if (L.length == 1) = true then s.findPlace else s.findPlaces L) = F
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := findSlots_trie h ha hLne hL256 hF
  obtain ⟨s1, e⟩ := F
  simp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 ⊢
  obtain ⟨eN, rfl⟩ : ∃ eN : Nat, e = (eN : Int) := ⟨e.toNat, (Int.toNat_of_nonneg f3).symm⟩
  rw [Int.toNat_natCast] at f4 f5
  simp only [ixor_ofNat]
  generalize hB : eN ^^^ L.headD 0 = B at f5 ⊢
  have hred1 : (if (flag && L.headD 0 == c) = true then s1.setChild M c else s1).reduced = false := by
    split
    · exact f6.trans hr
    · exact f6.trans hr
  rw [hred1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm2 : (if flag = true then ((B ^^^ c : Nat) : Int) else (T : Int)) =
      ((if flag = true then B ^^^ c else T : Nat) : Int) := by
    by_cases hf : flag = true <;> simp [hf]
  rw [hm2]
  generalize hR : relocLoop (B : Int) (M : Int) (s.bse M : Int) (T : Int) flag c L
    ((if (flag && L.headD 0 == c) = true then s1.setChild M c else s1).setBase M (B : Int)) n = R
  obtain ⟨V, fN⟩ := R
  simp only
  -- `s1` agrees with `s` on everything the relocation reads
  have hpar1 : ∀ t, s.Occ t → s1.par t = s.par t := fun t ht => by simp only [par, f8 t ht.2.1]
  have hbse1 : ∀ t, t < s.size → s1.bse t = s.bse t := fun t ht => by simp only [bse, f8 t ht]
  have hlab1 : ∀ t, s.Occ t → s1.lab t = s.lab t := fun t ht => by
    have hpt : s.par t < s.size := by
      rcases (h.parent t ht).1 with h0 | h1
      · rw [h0]; have := hsh.sizeLo; omega
      · exact h1.1.2.1
    simp only [lab, hpar1 t ht, hbse1 _ hpt]
  have hterm1 : ∀ t, s.Occ t → (s1.IsTerm t ↔ s.IsTerm t) := fun t ht => by
    simp only [IsTerm, f12 t, hlab1 t ht]
  have hkid1 : ∀ u, s.Occ u → ¬ s.IsTerm u → ∀ l, l < 256 → (s1.Kid u l ↔ s.Kid u l) := by
    intro u hu hnt l hl
    have hb := (h.fb_base ha (Or.inr ⟨hu, hnt, by simp⟩)).2.2.1
    have hx : s.bse u ^^^ l < s.size := xor_lt_size hb hsh.sizeMod hl
    simp only [Kid, hbse1 u hu.2.1, f8 _ hx]
  have hS : s1.Setup M (s.bse M) B L flag c n T := by
    refine ⟨f2, f1, (f12 M).2 hMo.1, fun ht => hMo.2 ((hterm1 M hMo.1).1 ht),
      by rw [f8 M hMo.1.2.1]; exact bse_cast hfbM.1, hLnd, hL256, fun l hl => ?_, fun hf => ?_, fun hf hne => ?_,
      fun hf l hl => ?_, f5, ?_, ?_, (f12 n).2 hno, fun ht => hnnt ((hterm1 n hno).1 ht), hc, ?_,
      by rw [hbse1 n hno.2.1]; exact hTd.symm, (f12 T).2 hT, by rw [hpar1 T hT, hpd]; exact hTn,
      fun hf => ⟨hMn hf, (hLmem c).2 (Or.inr ⟨hf, rfl⟩)⟩, fun hf => by rw [hMp hf, hpar1 T hT, hpd]⟩
    · rw [hkid1 M hMo.1 hMo.2 l hl, ← hkM l hl, hLmem l]
      constructor
      · intro h1; exact ⟨Or.inl h1, fun ⟨hf, hlc⟩ => hcK hf (by rw [← hlc]; exact h1)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
    · rw [hLc hf, f9]; rfl
    · rw [f9]
      rw [hLeq, ite_eq_left hf] at hne ⊢
      cases A with
      | nil => simp at hne
      | cons a A' =>
        simp only [List.cons_append, List.headD_cons]
        simp only [List.cons_append] at hAB
        exact (List.cons.inj hAB).1
    · rw [f9]
      rw [hLc hf] at hl ⊢
      exact htM.nextOf_eq hndM l hl
    · rw [← hB]
      have := xor_div eN (hL256 _ hLhd)
      omega
    · exact lt_of_div_eq (f5 _ hLhd).2.1 f1.shape.sizeMod (xor_div B (hL256 _ hLhd)).symm
    · rw [hkid1 n hno hnnt c hc]
      rintro (⟨h0, _⟩ | hk)
      · exact hn0 h0
      · rw [hTd, hpT] at hk; exact hTn (by exact_mod_cast hk)
  have hw1 : s1.walk 0 P = some n := by rw [f10 P 0 hP (Or.inl rfl)]; exact hw
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := relocate_edge hS hLtail0 hw1 hP hR
  refine ⟨Int.natCast_nonneg _, r1, by rw [Int.toNat_natCast]; exact r2, by rw [Int.toNat_natCast]; exact r3,
    by rw [Int.toNat_natCast]; exact r4, by rw [Int.toNat_natCast]; exact r5, fun k => by rw [r6 k, f11 k],
    r7.trans f7⟩

/-! ## Inserting a new key -/

/-- **Inserting a new key** (default layout): `update_bytes` stores exactly that key, increments
`len` and preserves both invariants, whether the slot of the key's first missing edge is free or
taken by a child of another node (which `resolve` relocates). -/
theorem updateBytes_insert {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat} {v : Int}
    (hk : ValidKey key) (hb : Bytes key) (hv : ValidValue v) (hc : s.contents key = none) :
    ∃ s', s.updateBytes key v = .ok s' ∧ s'.TrieOK ∧ s'.AllocOK ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧ s'.entries = s.entries + 1 := by
  refine updateBytes_new_of h ha hk hb hv hc fun P c Q n heq hw hnone => ?_
  obtain ⟨hP, hc'⟩ := prefix_mem heq
  have hc256 : c < 256 := by
    rcases hc' with hc' | rfl
    · exact hb c hc'
    · decide
  have hPb : Bytes P := fun x hx => hb x (hP x hx)
  have hfb := h.walk_fb ha hw hPb (fun hx => hk.2 (hP 0 hx))
  have hfbb := h.fb_base ha (hfb.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩))
  have hslot : s.bse n ^^^ c < s.size := xor_lt_size hfbb.2.2.1 ha.shape.sizeMod hc256
  have hslot0 : s.bse n ^^^ c ≠ 0 := by
    rcases hfb with rfl | ⟨hno, _⟩
    · -- at the root, `c` is the key's first byte
      have hP0 : P = [] := walk_inj ha.rootCheck P hw (show s.walk 0 [] = some 0 from rfl)
      subst hP0
      rw [bse_zero h, Nat.zero_xor]
      obtain ⟨k0, key', rfl⟩ := List.exists_cons_of_ne_nil hk.1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rw [← heq.1]
      exact fun h0 => hk.2 (by rw [← h0]; exact List.mem_cons_self)
    · have := hfbb.2.2.2 hno.1
      have := xor_div (s.bse n) hc256
      omega
  by_cases hfree : s.IsFree (s.bse n ^^^ c)
  · exact follow_free_edge h ha hw hfb hc256 hfree
  · have hocc : s.Occ (s.bse n ^^^ c) := ⟨hslot0, hslot, by
      apply Classical.byContradiction; intro hlt; exact hfree ⟨hslot0, hslot, by omega⟩⟩
    refine follow_conflict_edge h ha hw hPb hfb hc256 hocc fun hpar => ?_
    rw [child_of_base h.reduced hfbb.1, ite_eq_left (by rw [hocc.check, hpar])] at hnone
    cases hnone

/-! ## The map interface -/

/-- **`update_bytes` is map insertion** (default layout): on a well-formed state a valid byte key and
value are stored, replacing any previous value, `len` counts the key once, and both invariants are
preserved. -/
theorem updateBytes_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat} {v : Int}
    (hk : ValidKey key) (hb : Bytes key) (hv : ValidValue v) :
    ∃ s', s.updateBytes key v = .ok s' ∧ s'.TrieOK ∧ s'.AllocOK ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧
      s'.entries = if s.contents key = none then s.entries + 1 else s.entries := by
  cases hc : s.contents key with
  | none =>
    obtain ⟨s', h1, h2, h3, h4, h5⟩ := updateBytes_insert h ha hk hb hv hc
    exact ⟨s', h1, h2, h3, h4, by simp [h5]⟩
  | some v₀ =>
    obtain ⟨s', h1, h2, h3, h4, h5⟩ := updateBytes_overwrite_trieOK h ha hc hv
    exact ⟨s', h1, h2, h3, h4, by simp [h5]⟩

/-- **`erase_bytes` is map deletion** (default layout): on a well-formed state the key is removed,
the result says whether it was stored, `len` counts it, and both invariants are preserved. -/
theorem eraseBytes_spec {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) (key : List Nat) :
    (s.eraseBytes key).1.TrieOK ∧ (s.eraseBytes key).1.AllocOK ∧
      (s.eraseBytes key).2 = (s.contents key).isSome ∧
      (∀ k, (s.eraseBytes key).1.contents k = if k = key then none else s.contents k) ∧
      (s.eraseBytes key).1.entries = if (s.contents key).isSome then s.entries - 1 else s.entries := by
  cases hc : s.contents key with
  | none =>
    rw [eraseBytes_absent h.reduced hc]
    refine ⟨h, ha, rfl, fun k => ?_, rfl⟩
    by_cases hk : k = key
    · rw [hk, hc]; simp
    · simp [hk]
  | some v =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := eraseBytes_erase h ha hc
    exact ⟨h2, h3, h1, h5, by simp [h4]⟩

/-- The states reachable from `Cedar::new()` (default layout) through `update_bytes` with byte keys
and `erase_bytes`. -/
inductive Reachable : Cedar → Prop
  | empty {ordered : Bool} {maxTrial : Int} : 0 < maxTrial → Reachable (empty false ordered maxTrial)
  | update {s s' : Cedar} {key : List Nat} {v : Int} : Bytes key → Reachable s →
      s.updateBytes key v = .ok s' → Reachable s'
  | erase {s : Cedar} (key : List Nat) : Reachable s → Reachable (s.eraseBytes key).1

/-- **Every state the mutation API can produce is well-formed**: it satisfies the trie and allocator
invariants, hence `SafeInv`, the hypothesis of `find_safe`. -/
theorem Reachable.invariants {s : Cedar} (h : s.Reachable) : s.TrieOK ∧ s.AllocOK ∧ s.SafeInv := by
  have : s.TrieOK ∧ s.AllocOK := by
    induction h with
    | empty hm => exact ⟨empty_trieOK, empty_allocOK hm⟩
    | @update s s' key v hb _ hu ih =>
      by_cases hval : ValidKey key ∧ ValidValue v
      · obtain ⟨s'', h1, h2, h3, _⟩ := updateBytes_spec ih.1 ih.2 hval.1 hb hval.2
        rw [h1] at hu; cases hu; exact ⟨h2, h3⟩
      · obtain ⟨e, he⟩ := updateBytes_invalid (s := s) hval
        rw [he] at hu; cases hu
    | erase key _ ih =>
      obtain ⟨h1, h2, _⟩ := eraseBytes_spec ih.1 ih.2 key
      exact ⟨h1, h2⟩
  exact ⟨this.1, this.2, this.1.safeInv this.2⟩

end Cedar
end Cedarwood
