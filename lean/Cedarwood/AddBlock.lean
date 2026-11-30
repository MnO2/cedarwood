/-
# `add_block`

`add_block` appends a fresh block: it doubles the vectors when they are full, writes the block's
cyclic free list `start → start + 1 → … → start + 255 → start`, and pushes the block onto the Open
list. `addBlock_spec` shows that this preserves the allocator invariant and makes exactly the new
block's 256 slots free; `TrieCore.addBlock` that it changes nothing the trie invariant or `contents`
can see.
-/
import Cedarwood.Insert

namespace Cedarwood
namespace Cedar

theorem getD_append_replicate {α} (xs : Array α) (n i : Nat) (d : α) :
    (xs ++ Array.replicate n d).getD i d = xs.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [Array.getElem?_replicate, Array.getElem?_eq_none (by omega)]
    split <;> rfl

/-- The first step of `add_block`: double the vectors when they are full. -/
def growArrays (s : Cedar) : Cedar :=
  if s.size == s.capacity then
    let cap := s.capacity + s.capacity
    { s with
      capacity := cap
      array := s.array ++ Array.replicate (cap - s.array.size) default
      ninfos := s.ninfos ++ Array.replicate (cap - s.ninfos.size) default
      blocks := s.blocks ++ Array.replicate (cap / 256 - s.blocks.size) Block.new }
  else s

section Grow
variable (s : Cedar)

theorem growArrays_node (t : Nat) : s.growArrays.node t = s.node t := by
  unfold growArrays; split
  · exact getD_append_replicate _ _ _ _
  · rfl

theorem growArrays_info (t : Nat) : s.growArrays.info t = s.info t := by
  unfold growArrays; split
  · exact getD_append_replicate _ _ _ _
  · rfl

theorem growArrays_blk (k : Nat) : s.growArrays.blk k = s.blk k := by
  unfold growArrays; split
  · exact getD_append_replicate _ _ _ _
  · rfl

theorem growArrays_rej (k : Nat) : s.growArrays.rej k = s.rej k := by
  unfold growArrays; split <;> rfl

theorem growArrays_fields : s.growArrays.size = s.size ∧ s.growArrays.reduced = s.reduced ∧
    s.growArrays.ordered = s.ordered ∧ s.growArrays.entries = s.entries ∧
    s.growArrays.maxTrial = s.maxTrial ∧ s.growArrays.headOpen = s.headOpen ∧
    s.growArrays.headClosed = s.headClosed ∧ s.growArrays.headFull = s.headFull ∧
    s.growArrays.reject = s.reject := by
  unfold growArrays; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem growArrays_shape (h : s.Shape) : s.growArrays.array.size = s.growArrays.capacity ∧
    s.growArrays.ninfos.size = s.growArrays.capacity ∧
    s.growArrays.blocks.size = s.growArrays.capacity / 256 ∧
    s.size + 256 ≤ s.growArrays.capacity ∧ s.growArrays.capacity % 256 = 0 := by
  have := h.sizeLo; have := h.sizeHi; have := h.sizeMod; have := h.capMod
  have := h.arraySize; have := h.ninfosSize; have := h.blocksSize
  unfold growArrays
  split
  · rename_i hc
    have hc' : s.size = s.capacity := by simpa using hc
    simp only [Array.size_append, Array.size_replicate]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rename_i hc
    have hc' : s.size ≠ s.capacity := by simpa using hc
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Grow

/-! ## `init_block` -/

theorem initBlock_eq (start : Nat) : ∀ (n : Nat) (s : Cedar),
    ∃ a, initBlock start n s = { s with array := a } ∧ a.size = s.array.size
  | 0, s => ⟨s.array, rfl, rfl⟩
  | n + 1, s => by
    obtain ⟨a, ha, hsz⟩ := initBlock_eq start n s
    refine ⟨a.setIfInBounds (start + n) (freshNode start n), ?_, by simp [hsz]⟩
    show (initBlock start n s).setNode (start + n) (freshNode start n) = _
    rw [ha]; rfl

theorem initBlock_node (start : Nat) : ∀ (n : Nat) (s : Cedar) (t : Nat),
    (initBlock start n s).node t =
      if start ≤ t ∧ t < start + n ∧ t < s.array.size then freshNode start (t - start) else s.node t
  | 0, s, t => by simp [initBlock]; omega
  | n + 1, s, t => by
    show ((initBlock start n s).setNode (start + n) (freshNode start n)).node t = _
    obtain ⟨a, ha, hsz⟩ := initBlock_eq start n s
    rw [node_setNode, initBlock_node start n s t]
    have hsz' : (initBlock start n s).array.size = s.array.size := by rw [ha]; exact hsz
    rw [hsz']
    by_cases h1 : start + n = t
    · subst h1
      by_cases h2 : start + n < s.array.size
      · simp [h2]
      · simp [h2]
    · by_cases h2 : start ≤ t ∧ t < start + n ∧ t < s.array.size
      · rw [ite_eq_right (fun h' => h1 h'.1), ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right (fun h' => h1 h'.1), ite_eq_right h2, ite_eq_right (by omega)]

/-! ## The state after `add_block` -/

/-- The state `add_block` produces. -/
def addBlockState (s : Cedar) : Cedar :=
  let s0 := s.growArrays
  let sz := s0.size
  let s1 := s0.modBlk (sz / 256) fun b => { b with eHead := sz }
  let s2 := initBlock sz 256 s1
  let s3 := s2.pushBlock (sz / 256 : Nat) .opened (s2.headOpen == 0)
  { s3 with size := sz + 256 }

theorem addBlock_eq (s : Cedar) :
    s.addBlock = (s.addBlockState, (((s.growArrays.size + 256) / 256 - 1 : Nat) : Int)) := rfl

/-- A cyclic run of consecutive slots. -/
theorem linked_run (f g : Nat → Nat) (lo hi : Nat) (hf : ∀ t, lo ≤ t → t < hi → f t = t + 1)
    (hg : ∀ t, lo + 1 ≤ t → t ≤ hi → g t = t - 1) :
    ∀ n a, lo ≤ a → a + n ≤ hi → Linked f g (List.range' a (n + 1)) := by
  intro n
  induction n with
  | zero => intro a _ _; simp [List.range']
  | succ n ih =>
    intro a ha han
    rw [List.range'_succ]
    have := ih (a + 1) (by omega) (by omega)
    rw [List.range'_succ] at this ⊢
    refine ⟨hf a ha (by omega), by rw [hg (a + 1) (by omega) (by omega)]; omega, ?_⟩
    rw [← List.range'_succ]; exact ih (a + 1) (by omega) (by omega)

/-- **`add_block`** appends a block whose 256 slots are free, keeps the allocator invariant, and
changes no other slot and no node info. -/
theorem addBlock_spec {s : Cedar} (ha : s.AllocOK) :
    let s' := s.addBlock.1
    s'.AllocOK ∧ s.addBlock.2 = ((s.size / 256 : Nat) : Int) ∧ s'.size = s.size + 256 ∧
    s'.reduced = s.reduced ∧ s'.ordered = s.ordered ∧ s'.entries = s.entries ∧
    s'.maxTrial = s.maxTrial ∧
    (∀ t, t < s.size → s'.node t = s.node t) ∧
    (∀ t, s.size ≤ t → t < s.size + 256 → s'.IsFree t) ∧
    (∀ t, s.size + 256 ≤ t → s'.node t = default) ∧
    (∀ t, s'.info t = s.info t) := by
  intro s'
  have hsh := ha.shape
  have hgf := growArrays_fields s
  have hgs := growArrays_shape s hsh
  have h2nd : s.addBlock.2 = ((s.size / 256 : Nat) : Int) := by
    rw [addBlock_eq, hgf.1]; congr 1; have := hsh.sizeMod; omega
  have hs' : s' = s.addBlockState := by simp only [s', addBlock_eq]
  rw [hs']
  suffices H : s.addBlockState.AllocOK ∧ s.addBlockState.size = s.size + 256 ∧
      s.addBlockState.reduced = s.reduced ∧ s.addBlockState.ordered = s.ordered ∧
      s.addBlockState.entries = s.entries ∧ s.addBlockState.maxTrial = s.maxTrial ∧
      (∀ t, t < s.size → s.addBlockState.node t = s.node t) ∧
      (∀ t, s.size ≤ t → t < s.size + 256 → s.addBlockState.IsFree t) ∧
      (∀ t, s.size + 256 ≤ t → s.addBlockState.node t = default) ∧
      (∀ t, s.addBlockState.info t = s.info t) from
    ⟨H.1, h2nd, H.2⟩
  unfold addBlockState
  simp only []
  have hmaxpos := ha.maxTrial
  have hinact := ha.inactive (s.size / 256) (Nat.le_refl _)
  generalize hsz : s.size = sz at hgf hgs hinact ⊢
  have hsz0 : s.growArrays.size = sz := hgf.1
  have h256 : 256 ≤ sz := hsz ▸ hsh.sizeLo
  have hmod : sz % 256 = 0 := hsz ▸ hsh.sizeMod
  rw [hsz0]
  generalize hk0 : sz / 256 = k0 at hinact ⊢
  have hk0pos : 0 < k0 := by omega
  have hk0s : (sz + 256) / 256 = k0 + 1 := by omega
  -- the stages
  generalize hS0 : s.growArrays = s0 at hgf hgs hsz0 ⊢
  have hn0 : ∀ t, s0.node t = s.node t := fun t => by rw [← hS0]; exact growArrays_node s t
  have hi0 : ∀ t, s0.info t = s.info t := fun t => by rw [← hS0]; exact growArrays_info s t
  have hb0 : ∀ k, s0.blk k = s.blk k := fun k => by rw [← hS0]; exact growArrays_blk s k
  have hk0b : k0 < s0.blocks.size := by rw [hgs.2.2.1]; omega
  generalize hS1 : s0.modBlk k0 (fun b => { b with eHead := sz }) = s1
  have hb1 : ∀ k, s1.blk k = if k0 = k then { s.blk k0 with eHead := sz } else s.blk k := by
    intro k; rw [← hS1, blk_modBlk _ _ _ hk0b, hb0, hb0]
  obtain ⟨a, ha2, hasz⟩ := initBlock_eq sz 256 s1
  generalize hS2 : initBlock sz 256 s1 = s2 at ha2
  have hn2 : ∀ t, s2.node t = if sz ≤ t ∧ t < sz + 256 then freshNode sz (t - sz) else s.node t := by
    intro t
    rw [← hS2, initBlock_node]
    have h1 : s1.array.size = s0.capacity := by rw [← hS1]; exact hgs.1
    rw [h1]
    by_cases ht : sz ≤ t ∧ t < sz + 256
    · rw [ite_eq_left ⟨ht.1, ht.2, by omega⟩, ite_eq_left ht]
    · rw [ite_eq_right (fun h' => ht ⟨h'.1, h'.2.1⟩), ite_eq_right ht, ← hS1]
      exact hn0 t
  have hb2 : ∀ k, s2.blk k = s1.blk k := fun k => by rw [ha2]; rfl
  have hf2 : s2.size = sz ∧ s2.reduced = s.reduced ∧ s2.ordered = s.ordered ∧ s2.entries = s.entries ∧
      s2.maxTrial = s.maxTrial ∧ s2.blocks.size = s0.blocks.size ∧ s2.array.size = s0.capacity ∧
      s2.ninfos.size = s0.capacity ∧ s2.capacity = s0.capacity := by
    rw [ha2, ← hS1]
    exact ⟨hsz0, hgf.2.1, hgf.2.2.1, hgf.2.2.2.1, hgf.2.2.2.2.1, by simp, by rw [hasz, ← hS1]; exact hgs.1,
      by simp; exact hgs.2.1, rfl⟩
  have hi2 : ∀ t, s2.info t = s.info t := fun t => by rw [ha2, ← hS1]; exact hi0 t
  have hh2 : ∀ u, s2.head u = s.head u := by
    intro u; rw [ha2, ← hS1]; cases u
    · exact hgf.2.2.2.2.2.1
    · exact hgf.2.2.2.2.2.2.1
    · exact hgf.2.2.2.2.2.2.2.1
  -- the lists before the push
  have hnp2 : ∀ k, (s2.blk k).next = (s.blk k).next ∧ (s2.blk k).prev = (s.blk k).prev := by
    intro k; rw [hb2, hb1]; split
    · rename_i h; subst h; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hlists2 : s2.ListsOK s.classify := ha.lists.congr (by rw [hf2.1, hsz])
    (fun k => (hnp2 k).1) (fun k => (hnp2 k).2) hh2
  obtain ⟨Lo, hLo⟩ := hlists2 .opened
  have hposL : ∀ t L, s2.ListOK s.classify t L → ∀ k ∈ L, 0 < k ∧ k < k0 := fun t L hL k hk => by
    have := (hL.mem k).1 hk
    refine ⟨this.1, ?_⟩
    have := this.2.1; rw [hf2.1, hk0] at this; exact this
  have hbs : ∀ t L, s2.ListOK s.classify t L → ∀ k ∈ cycleOf t L, k < s2.blocks.size := by
    intro t L hL k hk
    rw [hf2.2.2.2.2.2.1]
    rcases mem_cycleOf.1 hk with hk | ⟨_, rfl⟩
    · have := (hposL t L hL k hk).2; omega
    · omega
  have hidx : k0 ∉ cycleOf .opened Lo := fun h' => by
    have := (hposL _ _ hLo k0 h').2; omega
  have hemp : (s2.headOpen == 0) = decide (BlockType.opened ≠ .full ∧ Lo = []) := by
    have hh := hLo.head
    simp only [head] at hh
    rw [hh]
    cases Lo with
    | nil => simp
    | cons k L =>
      have := (hposL _ _ hLo k List.mem_cons_self).1
      simp; omega
  have hpush := pushBlock_list hLo.cycle hLo.head hLo.links (hbs _ _ hLo)
    (fun k hk => (hposL _ _ hLo k hk).1) hidx (by rw [hf2.2.2.2.2.2.1]; exact hk0b) hemp
  generalize hS3 : s2.pushBlock (k0 : Int) .opened (s2.headOpen == 0) = s3 at hpush ⊢
  obtain ⟨hc3, hhead3, hlinks3, hsame3, hheads3⟩ := hpush
  have hn3 : ∀ t, s3.node t = s2.node t := fun t => by rw [← hS3]; exact (pushBlock_node _ _ _ _ t).1
  have hi3 : ∀ t, s3.info t = s2.info t := fun t => by rw [← hS3]; exact (pushBlock_node _ _ _ _ t).2.1
  have hfl3 : ∀ k, (s3.blk k).num = (s2.blk k).num ∧ (s3.blk k).trial = (s2.blk k).trial ∧
      (s3.blk k).eHead = (s2.blk k).eHead := fun k => by
    rw [← hS3]; have := pushBlock_fields s2 (k0 : Int) .opened (s2.headOpen == 0) k
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hfr3 : s2.Frame s3 := by rw [← hS3]; exact pushBlock_frame _ _ _ _
  -- block counters
  have hnum : ∀ k, (s3.blk k).num = (s.blk k).num := fun k => by
    rw [(hfl3 k).1, hb2, hb1]; split
    · rename_i h; subst h; rfl
    · rfl
  have htrial : ∀ k, (s3.blk k).trial = (s.blk k).trial := fun k => by
    rw [(hfl3 k).2.1, hb2, hb1]; split
    · rename_i h; subst h; rfl
    · rfl
  have hehead : ∀ k, (s3.blk k).eHead = if k = k0 then (sz : Int) else (s.blk k).eHead := fun k => by
    rw [(hfl3 k).2.2, hb2, hb1]
    by_cases h : k = k0
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hmt3 : s3.maxTrial = s.maxTrial := hfr3.maxTrial.trans hf2.2.2.2.2.1
  -- the final state
  generalize hS4 : ({ s3 with size := sz + 256 } : Cedar) = s4
  have hn4 : ∀ t, s4.node t = if sz ≤ t ∧ t < sz + 256 then freshNode sz (t - sz) else s.node t :=
    fun t => by rw [← hS4]; exact (hn3 t).trans (hn2 t)
  have hb4 : ∀ k, s4.blk k = s3.blk k := fun k => by rw [← hS4]; rfl
  have hsize4 : s4.size = sz + 256 := by rw [← hS4]
  have hmt4 : s4.maxTrial = s.maxTrial := by rw [← hS4]; exact hmt3
  have hcl4 : ∀ k, s4.classify k = if k = k0 then .opened else s.classify k := by
    intro k
    simp only [classify, hb4, hnum, htrial, hmt4]
    by_cases hk : k = k0
    · subst hk
      rw [ite_eq_left rfl, hinact.1, hinact.2]
      have : (0 : Int) ≠ s.maxTrial := by omega
      simp [this]
    · rw [ite_eq_right hk]
  have hfresh : ∀ t, sz ≤ t → t < sz + 256 → s4.node t = freshNode sz (t - sz) := fun t h1 h2 => by
    rw [hn4, ite_eq_left ⟨h1, h2⟩]
  have hold : ∀ t, t < sz → s4.node t = s.node t := fun t ht => by
    rw [hn4, ite_eq_right (by omega)]
  have hfreeNew : ∀ t, sz ≤ t → t < sz + 256 → s4.IsFree t := by
    intro t h1 h2
    refine ⟨by omega, by rw [hsize4]; exact h2, ?_⟩
    rw [hfresh t h1 h2]; simp only [freshNode]; omega
  have hhigh : ∀ t, sz + 256 ≤ t → s4.node t = default := fun t ht => by
    rw [hn4, ite_eq_right (by omega)]; exact ha.inactiveNode t (by omega)
  have hfnext : ∀ t, sz ≤ t → t < sz + 256 → s4.fnext t = sz + (t - sz + 1) % 256 := by
    intro t h1 h2; simp only [fnext, hfresh t h1 h2, freshNode, Int.neg_neg, Int.toNat_natCast]
  have hfprev : ∀ t, sz ≤ t → t < sz + 256 → s4.fprev t = sz + (t - sz + 255) % 256 := by
    intro t h1 h2; simp only [fprev, hfresh t h1 h2, freshNode, Int.neg_neg, Int.toNat_natCast]
  -- the free list of the new block
  have hnewFree : s4.FreeOK k0 (List.range' sz 256) := by
    refine ⟨⟨List.nodup_range', ?_, ?_⟩, fun t => ?_, ?_, ?_, fun t ht => ?_⟩
    · exact linked_run _ _ sz (sz + 255) (fun t h1 h2 => by rw [hfnext t h1 (by omega)]; omega)
        (fun t h1 h2 => by rw [hfprev t (by omega) (by omega)]; omega) 255 sz (Nat.le_refl _) (by omega)
    · intro h t hh ht
      have h1 : h = sz := by
        rw [show (256 : Nat) = 255 + 1 from rfl, List.range'_succ] at hh; cases hh; rfl
      have h2 : t = sz + 255 := by
        have := getLast?_range' sz 255; rw [this] at ht; cases ht; rfl
      subst h1; subst h2
      rw [hfnext _ (by omega) (by omega), hfprev _ (Nat.le_refl _) (by omega)]
      constructor <;> omega
    · rw [List.mem_range'_1]
      constructor
      · intro ht; exact ⟨hfreeNew t ht.1 ht.2, by omega⟩
      · intro ht; have := ht.2; omega
    · simp only [freeCount, hb4, hnum, hinact.1, ite_eq_right (by omega : k0 ≠ 0)]; simp
    · intro h hh
      have h1 : h = sz := by
        rw [show (256 : Nat) = 255 + 1 from rfl, List.range'_succ] at hh; cases hh; rfl
      rw [hb4, hehead, ite_eq_left rfl, h1]
    · rw [List.mem_range'_1] at ht
      rw [hfresh t ht.1 ht.2]; simp only [freshNode]; omega
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hf2
  have hfs4 : s4.reduced = s.reduced ∧ s4.ordered = s.ordered ∧ s4.entries = s.entries ∧
      s4.array.size = s0.capacity ∧ s4.ninfos.size = s0.capacity ∧ s4.blocks.size = s0.blocks.size ∧
      s4.capacity = s0.capacity := by
    rw [← hS4]
    exact ⟨hfr3.reduced.trans f2, hfr3.ordered.trans f3, hfr3.entries.trans f4, hfr3.arraySize.trans f7,
      hfr3.ninfosSize.trans f8, hfr3.blocksSize.trans f6, hfr3.capacity.trans f9⟩
  have hshape4 : s4.Shape := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hfs4
    exact ⟨by rw [g4, g7], by rw [g5, g7], by rw [g6, g7]; exact hgs.2.2.1, by rw [hsize4]; omega,
      by rw [hsize4, g7]; exact hgs.2.2.2.1, by rw [hsize4]; omega, by rw [g7]; exact hgs.2.2.2.2⟩
  have hfree4 : ∀ k < s4.size / 256, ∃ L, s4.FreeOK k L := by
    intro k hk
    rw [hsize4, hk0s] at hk
    by_cases hkk : k = k0
    · rw [hkk]; exact ⟨_, hnewFree⟩
    · have hk' : k < s.size / 256 := by rw [hsz, hk0]; omega
      obtain ⟨L, hL⟩ := ha.free k hk'
      have hmemk : ∀ t ∈ L, t / 256 = k := fun t ht => ((hL.mem t).1 ht).2
      have hlt : ∀ t, t / 256 = k → t < sz := fun t ht => by omega
      refine ⟨L, hL.cycle.congr (fun u hu => by simp only [fnext, hold u (hlt u (hmemk u hu))])
        (fun v hv => by simp only [fprev, hold v (hlt v (hmemk v hv))]), fun t => ?_, ?_, ?_,
        fun t ht => by rw [hold t (hlt t (hmemk t ht))]; exact hL.base t ht⟩
      · rw [hL.mem t]
        constructor
        · rintro ⟨⟨h1, _, h3⟩, h4⟩
          exact ⟨⟨h1, by rw [hsize4]; have := hlt t h4; omega, by rw [hold t (hlt t h4)]; exact h3⟩, h4⟩
        · rintro ⟨⟨h1, _, h3⟩, h4⟩
          exact ⟨⟨h1, by rw [hsz]; exact hlt t h4, by rw [hold t (hlt t h4)] at h3; exact h3⟩, h4⟩
      · simp only [freeCount, hb4, hnum]; exact hL.count
      · intro x hx; rw [hb4, hehead, ite_eq_right hkk]; exact hL.head x hx
  have hhead4 : ∀ u, s4.head u = s3.head u := fun u => by rw [← hS4]; cases u <;> rfl
  have hlists4 : s4.ListsOK s4.classify := by
    intro t
    by_cases ht : t = .opened
    · subst ht
      refine ⟨k0 :: Lo, ?_, fun k => ?_, ?_, ?_⟩
      · exact hc3.congr (fun u _ => by simp only [bnext, hb4]) (fun v _ => by simp only [bprev, hb4])
      · simp only [InList, hsize4, hk0s, hcl4, List.mem_cons]
        constructor
        · rintro (rfl | hk)
          · exact ⟨hk0pos, by omega, by simp⟩
          · obtain ⟨h1, h2, h3⟩ := (hLo.mem k).1 hk
            rw [f1, hk0] at h2
            exact ⟨h1, by omega, by rw [ite_eq_right (by omega)]; exact h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hkk : k = k0
          · exact Or.inl hkk
          · right; rw [ite_eq_right hkk] at h3
            exact (hLo.mem k).2 ⟨h1, by rw [f1, hk0]; omega, h3⟩
      · rw [hhead4, hhead3]; rfl
      · intro k hk; rw [hb4]; exact hlinks3 k hk
    · obtain ⟨Lt, hLt⟩ := hlists2 t
      have hdisj : ∀ k ∈ cycleOf t Lt, k ∉ cycleOf .opened (k0 :: Lo) := by
        intro k hk hk'
        have hk'' : k = k0 ∨ k ∈ Lo := by simpa [cycleOf] using hk'
        rcases mem_cycleOf.1 hk with hk | ⟨_, rfl⟩
        · have hkt := (hLt.mem k).1 hk
          rcases hk'' with rfl | hk''
          · have := hkt.2.1; rw [f1, hk0] at this; omega
          · exact ht (hkt.2.2.symm.trans ((hLo.mem k).1 hk'').2.2)
        · rcases hk'' with h0 | hk''
          · omega
          · exact absurd ((hLo.mem 0).1 hk'').1 (by omega)
      refine ⟨Lt, hLt.cycle.congr (fun u hu => ?_) (fun v hv => ?_), fun k => ?_, ?_, fun k hk => ?_⟩
      · simp only [bnext, hb4, (hsame3 u (hdisj u hu)).1]
      · simp only [bprev, hb4, (hsame3 v (hdisj v hv)).2]
      · rw [hLt.mem k]
        simp only [InList, hsize4, hk0s, hcl4, f1, hk0]
        by_cases hkk : k = k0
        · rw [hkk, ite_eq_left rfl]
          constructor
          · rintro ⟨_, h2, _⟩; omega
          · rintro ⟨_, _, h3⟩; exact absurd h3.symm ht
        · rw [ite_eq_right hkk]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rw [hhead4, hheads3 t ht]; exact hLt.head
      · rw [hb4, (hsame3 k (hdisj k hk)).1, (hsame3 k (hdisj k hk)).2]; exact hLt.links k hk
  have hnum4 : ∀ k < s4.size / 256, 0 ≤ (s4.blk k).num := by
    intro k hk; rw [hsize4, hk0s] at hk; rw [hb4, hnum]
    by_cases hkk : k = k0
    · rw [hkk, hinact.1]; decide
    · exact ha.num k (by rw [hsz, hk0]; omega)
  have htrial4 : ∀ k < s4.size / 256, 0 ≤ (s4.blk k).trial ∧ (s4.blk k).trial ≤ s4.maxTrial := by
    intro k hk; rw [hsize4, hk0s] at hk; rw [hb4, htrial, hmt4]
    by_cases hkk : k = k0
    · rw [hkk, hinact.2]; omega
    · exact ha.trial k (by rw [hsz, hk0]; omega)
  have hinact4 : ∀ k, s4.size / 256 ≤ k → (s4.blk k).num = 256 ∧ (s4.blk k).trial = 0 := by
    intro k hk; rw [hsize4, hk0s] at hk; rw [hb4, hnum, htrial]
    exact ha.inactive k (by rw [hsz, hk0]; omega)
  have hroot4 : (s4.node 0).check = -1 := by rw [hold 0 (by omega)]; exact ha.rootCheck
  refine ⟨⟨hshape4, hfree4, hlists4, hnum4, htrial4, by rw [hmt4]; exact ha.maxTrial, hinact4,
    fun t ht => hhigh t (by rw [hsize4] at ht; exact ht), hroot4⟩, rfl, hfr3.reduced.trans f2,
    hfr3.ordered.trans f3, hfr3.entries.trans f4, hmt3, hold, hfreeNew, hhigh, fun t => ?_⟩
  rw [← hS4]; exact (hi3 t).trans (hi2 t)

/-! ## `add_block` and the trie -/

/-- Appending free slots changes nothing the trie invariant or `contents` can see. -/
theorem TrieCore.extend {s s' : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK)
    (ha' : s'.AllocOK) (hred : s'.reduced = s.reduced) (hsz : s.size ≤ s'.size)
    (hold : ∀ t, t < s.size → s'.node t = s.node t)
    (hnew : ∀ t, s.size ≤ t → t < s'.size → s'.IsFree t)
    (hhigh : ∀ t, s'.size ≤ t → s'.node t = default) (hinfo : ∀ t, s'.info t = s.info t) :
    s'.TrieCore x ∧ (∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → s'.walk n P = s.walk n P) ∧
    (∀ k, s'.contents k = s.contents k) := by
  have hnn : ∀ n : Nat, (0 : Int) ≤ n := fun n => Int.natCast_nonneg n
  have hd0 : (default : Node).check = 0 := rfl
  have hOcc : ∀ t, s'.Occ t ↔ s.Occ t := by
    intro t
    by_cases ht : t < s.size
    · simp only [Occ, hold t ht]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, ht, h3⟩
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega, h3⟩
    · refine ⟨fun h' => ?_, fun h' => absurd h'.2.1 ht⟩
      have := (hnew t (by omega) h'.2.1).2.2; have := h'.2.2; omega
  have hpar : ∀ t, s.Occ t → s'.par t = s.par t := fun t ht => by simp only [par, hold t ht.2.1]
  have hlt0 : 0 < s.size := by have := ha.shape.sizeLo; omega
  have hbse : ∀ t, (t = 0 ∨ s.Occ t) → s'.bse t = s.bse t := by
    rintro t (rfl | ht)
    · simp only [bse, hold 0 hlt0]
    · simp only [bse, hold t ht.2.1]
  have hparOcc : ∀ t, s.Occ t → s.par t = 0 ∨ s.Occ (s.par t) := fun t ht =>
    ((h.parent t ht).1).imp id (fun h' => h'.1)
  have hlab : ∀ t, s.Occ t → s'.lab t = s.lab t := fun t ht => by
    simp only [lab, hpar t ht, hbse _ (hparOcc t ht)]
  have hTerm : ∀ t, s'.IsTerm t ↔ s.IsTerm t := fun t => by
    simp only [IsTerm, hOcc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← hlab t h1]; exact h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [hlab t h1]; exact h2⟩⟩
  -- checks of slots that are not old slots are never a node index other than the root
  have hcheckNew : ∀ u, s.size ≤ u → ∀ n : Nat, n ≠ 0 → (s'.node u).check ≠ n := by
    intro u hu n hn e
    by_cases hu' : u < s'.size
    · have := (hnew u hu hu').2.2; have := hnn n; omega
    · rw [hhigh u (by omega), hd0] at e; exact hn (by exact_mod_cast e.symm)
  -- full branches: their children are old slots
  have hfbSlot : ∀ n l, (n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)) → l < 256 →
      s.bse n ^^^ l < s.size := by
    intro n l hn hl
    have hb := h.fb_base ha hn
    rcases hn with rfl | _
    · rw [bse_zero h, Nat.zero_xor]; have := ha.shape.sizeLo; omega
    · exact xor_lt_size hb.2.2.1 ha.shape.sizeMod hl
  have hKid : ∀ n l, (n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)) → l < 256 →
      (s'.Kid n l ↔ s.Kid n l) := by
    intro n l hn hl
    simp only [Kid, hbse n (hn.imp id (fun h' => h'.1)), hold _ (hfbSlot n l hn hl)]
  have hChain : ∀ n, (n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)) → (s'.ChainOK n ↔ s.ChainOK n) := by
    intro n hn
    have hTail : ∀ b y L, s'.Tail b y L ↔ s.Tail b y L := fun b y L =>
      ⟨fun h' => h'.congr fun z _ => by rw [hinfo], fun h' => h'.congr fun z _ => by rw [hinfo]⟩
    simp only [ChainOK, hinfo, hbse n (hn.imp id (fun h' => h'.1)), hTail]
    constructor
    · rintro ⟨rest, h1, h2, h3, h4⟩; exact ⟨rest, h1, h2, h3, fun l hl => by rw [h4 l hl, hKid n l hn hl]⟩
    · rintro ⟨rest, h1, h2, h3, h4⟩; exact ⟨rest, h1, h2, h3, fun l hl => by rw [h4 l hl, hKid n l hn hl]⟩
  -- transitions along bytes
  have hchild : ∀ n c, (n = 0 ∨ s.Occ n) → c < 256 → s'.child n c = s.child n c := by
    intro n c hn hc
    by_cases hfb : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)
    · have hb := (h.fb_base ha hfb).1
      have hb' : 0 ≤ (s'.node n).base := by
        rcases hn with rfl | hn
        · rw [hold 0 hlt0]; exact hb
        · rw [hold n hn.2.1]; exact hb
      rw [child_of_base h.reduced hb, child_of_base (hred.trans h.reduced) hb', hbse n hn,
        hold _ (hfbSlot n c hfb hc)]
    · -- a terminal or the exceptional node has no children in either state
      have hnk : ∀ u, (s.node u).check ≠ n := by
        rcases hn with rfl | hn
        · exact absurd (Or.inl rfl) hfb
        · by_cases ht : s.IsTerm n
          · exact h.noKids_term ha ht
          · have hx : x = some n := by
              apply Decidable.byContradiction; intro hx; exact hfb (Or.inr ⟨hn, ht, hx⟩)
            exact h.noKids_exc hx
      have hn0 : n ≠ 0 := fun e => hfb (Or.inl e)
      have hnk' : ∀ u, (s'.node u).check ≠ n := by
        intro u
        by_cases hu : u < s.size
        · rw [hold u hu]; exact hnk u
        · exact hcheckNew u (by omega) n hn0
      rw [child_none_of_noKids hnk, child_none_of_noKids hnk']
  have hwalk : ∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → s'.walk n P = s.walk n P := by
    intro P
    induction P with
    | nil => intro _ _ _; rfl
    | cons c cs ih =>
      intro n hb hn
      have hc := hb c List.mem_cons_self
      rw [walk_cons, walk_cons, hchild n c hn hc]
      cases hch : s.child n c with
      | none => rfl
      | some m =>
        exact ih m (fun d hd => hb d (List.mem_cons_of_mem c hd)) (Or.inr (h.child_some ha hch hc).1)
  have hcore : s'.TrieCore x := by
    refine ⟨hred.trans h.reduced, by rw [hold 0 hlt0]; exact h.rootBase, by rw [hinfo]; exact h.rootChild,
      (hChain 0 (Or.inl rfl)).2 h.rootChain, fun t ht => ?_, fun n hn hnt hx => ?_, fun t ht => ?_,
      fun d hd => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hOcc] at ht
      rw [hpar t ht, hlab t ht, hOcc, hTerm]; exact h.parent t ht
    · rw [hOcc] at hn; rw [hTerm] at hnt
      have hb := h.branch n hn hnt hx
      rw [hold n hn.2.1]
      exact ⟨hb.1, by omega, (hChain n (Or.inr ⟨hn, hnt, hx⟩)).2 hb.2.2⟩
    · rw [hTerm] at ht; rw [hold t ht.1.2.1, hinfo]; exact h.term t ht
    · obtain ⟨h1, h2, h3⟩ := h.exc d hd
      refine ⟨(hOcc d).2 h1, fun h' => h2 ((hTerm d).1 h'), fun u => ?_⟩
      by_cases hu : u < s.size
      · rw [hold u hu]; exact h3 u
      · exact hcheckNew u (by omega) d h1.1
    · rw [hinfo]
      apply h.freeInfo
      by_cases htl : t < s.size
      · left
        rcases ht with ht | ht
        · exact ⟨ht.1, htl, by rw [← hold t htl]; exact ht.2.2⟩
        · omega
      · right; omega
    · rw [hOcc] at ht
      obtain ⟨P, hP⟩ := h.reach t ht
      exact ⟨P, by rw [hwalk P 0 (h.walk_node_bytes ha P hP (Or.inr ht)) (Or.inl rfl)]; exact hP⟩
  refine ⟨hcore, hwalk, fun k => ?_⟩
  by_cases hb : Bytes k
  · have hterm : ∀ n, (n = 0 ∨ s.Occ n) → s'.termValue n = s.termValue n := by
      intro n hn
      rw [termValue_eq (hred.trans h.reduced), termValue_eq h.reduced, hbse n hn]
      by_cases hu : s.bse n < s.size
      · rw [hold _ hu]
      · by_cases hn0 : n = 0
        · subst hn0; rw [bse_zero h] at hu; omega
        · rw [ite_eq_right (fun h' => hcheckNew _ (by omega) n hn0 h'.1)]
          rw [ite_eq_right]
          intro h'
          -- the slot is not an old slot, so it is inactive in `s`
          rw [ha.inactiveNode _ (by omega), hd0] at h'
          exact hn0 (by exact_mod_cast h'.1.symm)
    unfold contents
    split
    · rw [hwalk k 0 hb (Or.inl rfl)]
      cases hw : s.walk 0 k with
      | none => rfl
      | some n =>
        simp only [Option.bind_some]
        exact hterm n ((h.walk_bytes ha k hb hw).imp (fun h' => h'.2) id)
    · rfl
  · rw [hcore.contents_nonbytes ha' hb, h.contents_nonbytes ha hb]

/-- **`add_block`** keeps the trie invariant and changes neither `contents` nor any walk along bytes. -/
theorem TrieCore.addBlock {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) :
    s.addBlock.1.TrieCore x ∧ s.addBlock.1.AllocOK ∧
    (∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → s.addBlock.1.walk n P = s.walk n P) ∧
    (∀ k, s.addBlock.1.contents k = s.contents k) := by
  obtain ⟨ha', _, hsz, hred, _, _, _, hold, hnew, hhigh, hinfo⟩ := addBlock_spec ha
  have := h.extend ha ha' hred (by omega) hold (fun t h1 h2 => hnew t h1 (by omega))
    (fun t ht => hhigh t (by omega)) hinfo
  exact ⟨this.1, ha', this.2.1, this.2.2⟩

end Cedar
end Cedarwood
