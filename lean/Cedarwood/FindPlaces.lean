/-
# `find_places`

`find_places(child)` scans the Open list for a block with a free slot `e` such that every
`e ^ child[0] ^ c` is free, raising the block's `reject` and `trial` counters (and moving it to the
Closed list at `max_trial`) when it fails; when no block fits it appends one. `findPlaces_spec`:
the allocator invariant is preserved, nothing the trie can see changes, and every requested slot is
free.
-/
import Cedarwood.Update

namespace Cedarwood

/-- A cyclic list can start anywhere. -/
theorem IsCycle.rotate {next prev : Nat → Nat} {A B : List Nat} (h : IsCycle next prev (A ++ B)) :
    IsCycle next prev (B ++ A) := by
  have hnd := h.nodup
  have hsplit := Linked.append_iff.1 h.linked
  cases A with
  | nil => simpa using h
  | cons a A =>
    cases B with
    | nil => simpa using h
    | cons b B =>
      have hLa : a :: A ≠ [] := by simp
      have hLb : b :: B ≠ [] := by simp
      have hlA := getLast_mem_some hLa
      have hlB := getLast_mem_some hLb
      have hjoin := hsplit.2.2 _ b hlA rfl
      have hwrap := h.wrap a ((b :: B).getLast hLb) (by simp)
        (by rw [List.getLast?_append, hlB]; rfl)
      refine ⟨?_, Linked.append_iff.2 ⟨hsplit.2.1, hsplit.1, fun x y hx hy => ?_⟩, fun x y hx hy => ?_⟩
      · rw [List.nodup_append] at hnd ⊢
        exact ⟨hnd.2.1, hnd.1, fun u hu v hv e => hnd.2.2 v hv u hu e.symm⟩
      · have hx' : x = (b :: B).getLast hLb := Option.some.inj (hx.symm.trans hlB)
        have hy' : y = a := (Option.some.inj hy).symm
        subst hx'; subst hy'; exact hwrap
      · have hx' : x = b := (Option.some.inj hx).symm
        have hy' : y = (a :: A).getLast hLa := by
          rw [List.getLast?_append, hlA] at hy; exact (Option.some.inj hy).symm
        subst hx'; subst hy'; exact hjoin

namespace Cedar

/-- A free list stays valid when `e_head` moves to another member. -/
theorem FreeOK.rehead {s s' : Cedar} {k e : Nat} {L : List Nat} (h : s.FreeOK k L) (he : e ∈ L)
    (hnode : ∀ t, s'.node t = s.node t) (hnum : (s'.blk k).num = (s.blk k).num)
    (hhead : (s'.blk k).eHead = (e : Int)) (hsize : s'.size = s.size) :
    ∃ L', s'.FreeOK k L' := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  have hc : IsCycle s.fnext s.fprev ((e :: B) ++ A) := by simpa using h.cycle.rotate
  have hperm : ((e :: B) ++ A).Perm (A ++ e :: B) := List.perm_append_comm
  have hfree : ∀ t, s'.IsFree t ↔ s.IsFree t := fun t => by simp only [IsFree, hnode, hsize]
  refine ⟨(e :: B) ++ A, hc.congr (fun u _ => by simp [fnext, hnode]) (fun v _ => by simp [fprev, hnode]),
    fun t => ?_, ?_, fun x hx => ?_, fun t ht => ?_⟩
  · rw [hperm.mem_iff, h.mem t, hfree]
  · have := h.count; simp only [freeCount] at this ⊢; rw [hnum, hperm.length_eq]; exact this
  · simp at hx; rw [hhead, hx]
  · rw [hnode]; exact h.base t (hperm.mem_iff.1 ht)

/-- Changes to block bookkeeping that the allocator invariant does not look at (`reject`, the
global `reject` table) preserve it. -/
theorem AllocOK.of_blk {s s' : Cedar} (h : s.AllocOK) (hf : s.Frame s') (hn : ∀ t, s'.node t = s.node t)
    (hb : ∀ k, (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).trial = (s.blk k).trial ∧
      (s'.blk k).eHead = (s.blk k).eHead ∧ (s'.blk k).next = (s.blk k).next ∧ (s'.blk k).prev = (s.blk k).prev)
    (hh : ∀ t, s'.head t = s.head t) : s'.AllocOK := by
  have hcl : s'.classify = s.classify := by
    funext k'; simp [classify, (hb k').1, (hb k').2.1, hf.maxTrial]
  refine ⟨?_, fun k' hk' => ?_, ?_, fun k' hk' => ?_, fun k' hk' => ?_, by rw [hf.maxTrial]; exact h.maxTrial,
    fun k' hk' => ?_, fun t ht => ?_, by rw [hn]; exact h.rootCheck⟩
  · have hs := h.shape
    exact ⟨hf.arraySize.trans (hs.arraySize.trans hf.capacity.symm),
      hf.ninfosSize.trans (hs.ninfosSize.trans hf.capacity.symm),
      hf.blocksSize.trans (hs.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hs.sizeLo,
      hf.size ▸ hf.capacity ▸ hs.sizeHi, hf.size ▸ hs.sizeMod, hf.capacity ▸ hs.capMod⟩
  · rw [hf.size] at hk'
    obtain ⟨L, hL⟩ := h.free k' hk'
    exact ⟨L, hL.congr (fun t _ => hn t) (hb k').1 (hb k').2.2.1 hf.size⟩
  · rw [hcl]
    exact h.lists.congr hf.size (fun k' => (hb k').2.2.2.1) (fun k' => (hb k').2.2.2.2) hh
  · rw [hf.size] at hk'; rw [(hb k').1]; exact h.num k' hk'
  · rw [hf.size] at hk'; rw [(hb k').2.1, hf.maxTrial]; exact h.trial k' hk'
  · rw [hf.size] at hk'; rw [(hb k').1, (hb k').2.1]; exact h.inactive k' hk'
  · rw [hf.size] at ht; rw [hn]; exact h.inactiveNode t ht

theorem allFree_iff (s : Cedar) (base : Int) :
    ∀ cs, s.allFree base cs = true ↔ ∀ c ∈ cs, (s.node (ixor base c).toNat).check < 0
  | [] => by simp [allFree]
  | c :: cs => by simp [allFree, allFree_iff s base cs]

/-- The inner loop of `find_places` walks the free cycle of a block. -/
theorem scanFree_spec {s : Cedar} {k : Nat} {L : List Nat} (hL : s.FreeOK k L) (c0 : Nat) (rest : List Nat)
    (eHead : Int) : ∀ (fuel eN : Nat) (r : Int), eN ∈ L → s.scanFree c0 rest eHead fuel eN = some r →
      ∃ rN ∈ L, r = rN ∧ s.allFree (ixor (rN : Int) c0) rest = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [scanFree] at h
  | succ fuel ih =>
    intro eN r he h
    simp only [scanFree] at h
    split at h
    · rename_i hall; cases h; exact ⟨eN, he, rfl, hall⟩
    · have hck : (s.node eN).check < 0 := ((hL.mem eN).1 he).1.2.2
      have hnx : -(s.node ((eN : Int).toNat)).check = ((s.fnext eN : Nat) : Int) := by
        simp only [Int.toNat_natCast, fnext]; omega
      rw [hnx] at h
      split at h
      · cases h
      · exact ih _ r (hL.cycle.next_mem he) h

/-- Moving `e_head` of a block to another member of its free list preserves the allocator invariant. -/
theorem AllocOK.rehead {s : Cedar} (h : s.AllocOK) {k e : Nat} {L : List Nat} (hk : k < s.size / 256)
    (hL : s.FreeOK k L) (he : e ∈ L) :
    (s.modBlk k fun b => { b with eHead := (e : Int) }).AllocOK := by
  have hkb : k < s.blocks.size := Nat.lt_of_lt_of_le hk h.shape.blocks_le
  generalize hs' : (s.modBlk k fun b => { b with eHead := (e : Int) }) = s'
  have hb : ∀ k', s'.blk k' = if k = k' then { s.blk k with eHead := (e : Int) } else s.blk k' := by
    intro k'; rw [← hs', blk_modBlk _ _ _ hkb]
  have hf : s.Frame s' := by rw [← hs']; exact frame_modBlk _ _ _
  have hn : ∀ t, s'.node t = s.node t := fun t => by rw [← hs']; rfl
  have hfields : ∀ k', (s'.blk k').num = (s.blk k').num ∧ (s'.blk k').trial = (s.blk k').trial ∧
      (s'.blk k').next = (s.blk k').next ∧ (s'.blk k').prev = (s.blk k').prev := by
    intro k'; rw [hb]; split
    · rename_i hkk; subst hkk; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  have hcl : s'.classify = s.classify := by
    funext k'; simp [classify, (hfields k').1, (hfields k').2.1, hf.maxTrial]
  refine ⟨?_, fun k' hk' => ?_, ?_, fun k' hk' => ?_, fun k' hk' => ?_, by rw [hf.maxTrial]; exact h.maxTrial,
    fun k' hk' => ?_, fun t ht => ?_, by rw [hn]; exact h.rootCheck⟩
  · have hs := h.shape
    exact ⟨hf.arraySize.trans (hs.arraySize.trans hf.capacity.symm),
      hf.ninfosSize.trans (hs.ninfosSize.trans hf.capacity.symm),
      hf.blocksSize.trans (hs.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hs.sizeLo,
      hf.size ▸ hf.capacity ▸ hs.sizeHi, hf.size ▸ hs.sizeMod, hf.capacity ▸ hs.capMod⟩
  · rw [hf.size] at hk'
    by_cases hkk : k' = k
    · subst hkk
      exact hL.rehead he hn (hfields k').1 (by rw [hb, ite_eq_left rfl]) hf.size
    · obtain ⟨L', hL'⟩ := h.free k' hk'
      exact ⟨L', hL'.congr (fun t _ => hn t) (hfields k').1 (by rw [hb, ite_eq_right (Ne.symm hkk)]) hf.size⟩
  · rw [hcl]
    exact h.lists.congr hf.size (fun k' => (hfields k').2.2.1) (fun k' => (hfields k').2.2.2)
      (fun t => by rw [← hs']; simp)
  · rw [hf.size] at hk'; rw [(hfields k').1]; exact h.num k' hk'
  · rw [hf.size] at hk'; rw [(hfields k').2.1, hf.maxTrial]; exact h.trial k' hk'
  · rw [hf.size] at hk'; rw [(hfields k').1, (hfields k').2.1]; exact h.inactive k' hk'
  · rw [hf.size] at ht; rw [hn]; exact h.inactiveNode t ht

theorem findPlacesLoop_succ (child : List Nat) (nc bz : Int) (fuel : Nat) (s : Cedar) (idx : Int) :
    findPlacesLoop child nc bz (fuel + 1) s idx =
      match (if (s.blk idx.toNat).num ≥ nc && nc < (s.blk idx.toNat).reject then
          match child with
          | c0 :: rest => s.scanFree c0 rest (s.blk idx.toNat).eHead 257 (s.blk idx.toNat).eHead
          | [] => none
        else none) with
      | some e => (s.modBlk idx.toNat fun b => { b with eHead := e }, some e)
      | none =>
        let s := s.modBlk idx.toNat fun b => { b with reject := nc }
        let num := (s.blk idx.toNat).num
        let s :=
          if (s.blk idx.toNat).reject < s.rej num.toNat then s.setRej num.toNat (s.blk idx.toNat).reject
          else s
        let idx' := (s.blk idx.toNat).next
        let s := s.modBlk idx.toNat fun b => { b with trial := b.trial + 1 }
        let s :=
          if (s.blk idx.toNat).trial == s.maxTrial then
            s.transferBlock idx .opened .closed (s.headClosed == 0)
          else s
        if idx == bz then (s, none) else findPlacesLoop child nc bz fuel s idx' := rfl

/-- A variant of `AllocOK.of_blk` for a change of `trial` that keeps the classification. -/
theorem AllocOK.of_trial {s s' : Cedar} (h : s.AllocOK) (hf : s.Frame s') (hn : ∀ t, s'.node t = s.node t)
    (hb : ∀ k, (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).eHead = (s.blk k).eHead ∧
      (s'.blk k).next = (s.blk k).next ∧ (s'.blk k).prev = (s.blk k).prev)
    (hh : ∀ t, s'.head t = s.head t) (hcl : s'.classify = s.classify)
    (htr : ∀ k < s.size / 256, 0 ≤ (s'.blk k).trial ∧ (s'.blk k).trial ≤ s.maxTrial)
    (hin : ∀ k, s.size / 256 ≤ k → (s'.blk k).trial = (s.blk k).trial) : s'.AllocOK := by
  refine ⟨?_, fun k' hk' => ?_, ?_, fun k' hk' => ?_, fun k' hk' => ?_, by rw [hf.maxTrial]; exact h.maxTrial,
    fun k' hk' => ?_, fun t ht => ?_, by rw [hn]; exact h.rootCheck⟩
  · have hs := h.shape
    exact ⟨hf.arraySize.trans (hs.arraySize.trans hf.capacity.symm),
      hf.ninfosSize.trans (hs.ninfosSize.trans hf.capacity.symm),
      hf.blocksSize.trans (hs.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hs.sizeLo,
      hf.size ▸ hf.capacity ▸ hs.sizeHi, hf.size ▸ hs.sizeMod, hf.capacity ▸ hs.capMod⟩
  · rw [hf.size] at hk'
    obtain ⟨L, hL⟩ := h.free k' hk'
    exact ⟨L, hL.congr (fun t _ => hn t) (hb k').1 (hb k').2.1 hf.size⟩
  · rw [hcl]
    exact h.lists.congr hf.size (fun k' => (hb k').2.2.1) (fun k' => (hb k').2.2.2) hh
  · rw [hf.size] at hk'; rw [(hb k').1]; exact h.num k' hk'
  · rw [hf.size] at hk'; rw [hf.maxTrial]; exact htr k' hk'
  · rw [hf.size] at hk'; rw [(hb k').1, hin k' hk']; exact h.inactive k' hk'
  · rw [hf.size] at ht; rw [hn]; exact h.inactiveNode t ht

/-- The state after a failed attempt at block `iN`. -/
def failStep (s : Cedar) (iN : Nat) (nc : Int) : Cedar :=
  let s1 := s.modBlk iN fun b => { b with reject := nc }
  let s2 := if (s1.blk iN).reject < s1.rej (s1.blk iN).num.toNat then
      s1.setRej (s1.blk iN).num.toNat (s1.blk iN).reject else s1
  let s3 := s2.modBlk iN fun b => { b with trial := b.trial + 1 }
  if (s3.blk iN).trial == s3.maxTrial then s3.transferBlock (iN : Int) .opened .closed (s3.headClosed == 0) else s3

/-- The block after `iN` in the scan, read before `iN` may be moved to the Closed list. -/
def failNext (s : Cedar) (iN : Nat) (nc : Int) : Int :=
  let s1 := s.modBlk iN fun b => { b with reject := nc }
  let s2 := if (s1.blk iN).reject < s1.rej (s1.blk iN).num.toNat then
      s1.setRej (s1.blk iN).num.toNat (s1.blk iN).reject else s1
  (s2.blk iN).next

theorem findPlacesLoop_succ' (child : List Nat) (nc bz : Int) (fuel : Nat) (s : Cedar) (iN : Nat) :
    findPlacesLoop child nc bz (fuel + 1) s iN =
      match (if (s.blk iN).num ≥ nc && nc < (s.blk iN).reject then
          match child with
          | c0 :: rest => s.scanFree c0 rest (s.blk iN).eHead 257 (s.blk iN).eHead
          | [] => none
        else none) with
      | some e => (s.modBlk iN fun b => { b with eHead := e }, some e)
      | none =>
        if (iN : Int) == bz then (failStep s iN nc, none)
        else findPlacesLoop child nc bz fuel (failStep s iN nc) (failNext s iN nc) := rfl

/-- A failed attempt at an Open block: raise its `reject` and `trial`, and close it at `max_trial`. -/
theorem findPlaces_fail {s : Cedar} (ha : s.AllocOK) {iN : Nat} (hi : s.InList s.classify .opened iN)
    (nc : Int) :
    let s1 := s.modBlk iN fun b => { b with reject := nc }
    let s2 := if (s1.blk iN).reject < s1.rej (s1.blk iN).num.toNat then
        s1.setRej (s1.blk iN).num.toNat (s1.blk iN).reject else s1
    let s3 := s2.modBlk iN fun b => { b with trial := b.trial + 1 }
    let s4 := if (s3.blk iN).trial == s3.maxTrial then
        s3.transferBlock (iN : Int) .opened .closed (s3.headClosed == 0) else s3
    s4.AllocOK ∧ (∀ t, s4.node t = s.node t) ∧ (∀ t, s4.info t = s.info t) ∧ s.Frame s4 ∧
      (s2.blk iN).next = (s.blk iN).next ∧ (∀ k, k ≠ iN → s4.classify k = s.classify k) ∧
      s4 = failStep s iN nc ∧ (s2.blk iN).next = failNext s iN nc := by
  intro s1 s2 s3 s4
  have hsh := ha.shape
  obtain ⟨hi0, his, hic⟩ := hi
  have hib : iN < s.blocks.size := Nat.lt_of_lt_of_le his hsh.blocks_le
  -- reject changes
  have hb1 : ∀ k, s1.blk k = if iN = k then { s.blk iN with reject := nc } else s.blk k := fun k => by
    simp only [s1]; exact blk_modBlk _ _ _ hib
  have hf1 : s.Frame s1 := frame_modBlk _ _ _
  have hfl1 : ∀ k, (s1.blk k).num = (s.blk k).num ∧ (s1.blk k).trial = (s.blk k).trial ∧
      (s1.blk k).eHead = (s.blk k).eHead ∧ (s1.blk k).next = (s.blk k).next ∧ (s1.blk k).prev = (s.blk k).prev := by
    intro k; rw [hb1]; split
    · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ha1 : s1.AllocOK := ha.of_blk hf1 (fun _ => rfl) hfl1 (fun t => by simp [s1])
  have hs2 : s2.blk = s1.blk ∧ (∀ t, s2.node t = s1.node t) ∧ (∀ t, s2.info t = s1.info t) ∧ s1.Frame s2 ∧
      (∀ t, s2.head t = s1.head t) := by
    simp only [s2]; split
    · exact ⟨rfl, fun _ => rfl, fun _ => rfl, frame_setRej _ _ _, fun t => by cases t <;> rfl⟩
    · exact ⟨rfl, fun _ => rfl, fun _ => rfl, Frame.refl _, fun _ => rfl⟩
  obtain ⟨hb2, hn2, hi2, hf2, hh2⟩ := hs2
  have ha2 : s2.AllocOK := ha1.of_blk hf2 hn2 (fun k => by rw [hb2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hh2
  -- trial changes
  have hib2 : iN < s2.blocks.size := by rw [hf2.blocksSize, hf1.blocksSize]; exact hib
  have hb3 : ∀ k, s3.blk k = if iN = k then { s2.blk iN with trial := (s2.blk iN).trial + 1 } else s2.blk k :=
    fun k => by simp only [s3]; exact blk_modBlk _ _ _ hib2
  have hf3 : s2.Frame s3 := frame_modBlk _ _ _
  have hn3 : ∀ t, s3.node t = s.node t := fun t => (hn2 t)
  have hi3 : ∀ t, s3.info t = s.info t := fun t => (hi2 t)
  have hh3 : ∀ t, s3.head t = s.head t := fun t => by simp only [s3, head_modBlk]; rw [hh2]; simp [s1]
  have hcls : s.classify iN = .opened := hic
  have hnum0 : (s.blk iN).num ≠ 0 := by intro h0; simp [classify, h0] at hcls
  have hnum1 : (s.blk iN).num ≠ 1 := by intro h0; simp [classify, h0] at hcls
  have htrm : (s.blk iN).trial ≠ s.maxTrial := by
    intro h0; simp only [classify, hnum0, ↓reduceIte, h0, or_true] at hcls; cases hcls
  have htr := ha.trial iN (by omega)
  have hblk3 : ∀ k, (s3.blk k).num = (s.blk k).num ∧ (s3.blk k).eHead = (s.blk k).eHead ∧
      (s3.blk k).next = (s.blk k).next ∧ (s3.blk k).prev = (s.blk k).prev ∧
      (s3.blk k).trial = if k = iN then (s.blk iN).trial + 1 else (s.blk k).trial := by
    intro k
    rw [hb3, hb2]
    by_cases hk : k = iN
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨(hfl1 k).1, (hfl1 k).2.2.1, (hfl1 k).2.2.2.1, (hfl1 k).2.2.2.2, by rw [(hfl1 k).2.1]⟩
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]
      exact ⟨(hfl1 k).1, (hfl1 k).2.2.1, (hfl1 k).2.2.2.1, (hfl1 k).2.2.2.2, (hfl1 k).2.1⟩
  have hmt3 : s3.maxTrial = s.maxTrial := (hf1.trans (hf2.trans hf3)).maxTrial
  have hf13 : s.Frame s3 := hf1.trans (hf2.trans hf3)
  have hcl3 : ∀ k, k ≠ iN → s3.classify k = s.classify k := fun k hk => by
    simp [classify, (hblk3 k).1, (hblk3 k).2.2.2.2, hk, hmt3]
  by_cases hT : (s3.blk iN).trial = s3.maxTrial
  · -- the block reached `max_trial`: move it to the Closed list
    have hlists3 : s3.ListsOK s.classify := ha.lists.congr hf13.size (fun k => (hblk3 k).2.2.1)
      (fun k => (hblk3 k).2.2.2.1) hh3
    have htrans := transferBlock_spec hlists3 (idx := iN) (fr := .opened) (to := .closed)
      ⟨hi0, by rw [hf13.size]; exact his, hcls⟩ (by decide)
      ⟨fun h => (by cases h), fun h => absurd (by rw [(hblk3 iN).1] at h; exact h) hnum0⟩
      (by rw [hf13.size]; exact hsh.sizeLo) (by rw [hf13.size, hf13.blocksSize]; exact hsh.blocks_le)
    simp only [head] at htrans
    have hs4 : s4 = s3.transferBlock (iN : Int) .opened .closed (s3.headClosed == 0) := by
      simp only [s4, beq_iff_eq.mpr hT, ↓reduceIte]
    rw [hs4]
    obtain ⟨hl4, hfl4, hn4, hf4⟩ := htrans
    have hcl4 : (s3.transferBlock (iN : Int) .opened .closed (s3.headClosed == 0)).classify =
        reassign s.classify iN .closed := by
      funext k
      simp only [classify, (hfl4 k).1, (hfl4 k).2.1, hf4.maxTrial, reassign]
      by_cases hk : k = iN
      · subst hk; rw [ite_eq_left rfl, (hblk3 k).1, hT]
        simp [hnum0]
      · rw [ite_eq_right hk, (hblk3 k).1, (hblk3 k).2.2.2.2, ite_eq_right hk, hmt3]
    have ha4 : (s3.transferBlock (iN : Int) .opened .closed (s3.headClosed == 0)).AllocOK := by
      refine ⟨?_, fun k hk => ?_, by rw [hcl4]; exact hl4, fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_,
        fun t ht => ?_, ?_⟩
      · have hf := hf13.trans hf4
        exact ⟨hf.arraySize.trans (hsh.arraySize.trans hf.capacity.symm),
          hf.ninfosSize.trans (hsh.ninfosSize.trans hf.capacity.symm),
          hf.blocksSize.trans (hsh.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hsh.sizeLo,
          hf.size ▸ hf.capacity ▸ hsh.sizeHi, hf.size ▸ hsh.sizeMod, hf.capacity ▸ hsh.capMod⟩
      · rw [hf4.size, hf13.size] at hk
        obtain ⟨L, hL⟩ := ha.free k hk
        exact ⟨L, hL.congr (fun t _ => by rw [(hn4 t).1, hn3]) (by rw [(hfl4 k).1, (hblk3 k).1])
          (by rw [(hfl4 k).2.2.1, (hblk3 k).2.1]) (hf4.size.trans hf13.size)⟩
      · rw [hf4.size, hf13.size] at hk; rw [(hfl4 k).1, (hblk3 k).1]; exact ha.num k hk
      · rw [hf4.size, hf13.size] at hk; rw [(hfl4 k).2.1, (hblk3 k).2.2.2.2, hf4.maxTrial, hmt3]
        split
        · rename_i hk'; subst hk'; omega
        · exact ha.trial k hk
      · rw [hf4.maxTrial, hmt3]; exact ha.maxTrial
      · rw [hf4.size, hf13.size] at hk
        rw [(hfl4 k).1, (hfl4 k).2.1, (hblk3 k).1, (hblk3 k).2.2.2.2, ite_eq_right (by omega)]
        exact ha.inactive k hk
      · rw [hf4.size, hf13.size] at ht; rw [(hn4 t).1, hn3]; exact ha.inactiveNode t ht
      · rw [(hn4 0).1, hn3]; exact ha.rootCheck
    refine ⟨ha4, fun t => by rw [(hn4 t).1, hn3], fun t => by rw [(hn4 t).2.1, hi3], hf13.trans hf4,
      by rw [hb2]; exact (hfl1 iN).2.2.2.1, fun k hk => ?_, by rw [← hs4]; rfl, rfl⟩
    rw [hcl4]; simp only [reassign, ite_eq_right hk]
  · have hs4 : s4 = s3 := by simp only [s4, beq_iff_eq, hT, ↓reduceIte]
    rw [hs4]
    have hcl : s3.classify = s.classify := by
      funext k
      by_cases hk : k = iN
      · subst hk
        rw [hcls]
        simp only [classify, (hblk3 k).1, (hblk3 k).2.2.2.2, hnum0, hnum1, hmt3,
          ↓reduceIte, false_or]
        rw [hmt3] at hT; rw [(hblk3 k).2.2.2.2, ite_eq_left rfl] at hT
        simp [hT]
      · exact hcl3 k hk
    refine ⟨ha.of_trial hf13 hn3 (fun k => ⟨(hblk3 k).1, (hblk3 k).2.1, (hblk3 k).2.2.1, (hblk3 k).2.2.2.1⟩) hh3 hcl
      (fun k hk => ?_) (fun k hk => ?_), hn3, hi3, hf13, by rw [hb2]; exact (hfl1 iN).2.2.2.1,
      fun k _ => by rw [hcl], by rw [← hs4]; rfl, rfl⟩
    · rw [(hblk3 k).2.2.2.2]
      split
      · rename_i hk'; subst hk'
        rw [hmt3] at hT; rw [(hblk3 k).2.2.2.2, ite_eq_left rfl] at hT
        omega
      · exact ha.trial k hk
    · rw [(hblk3 k).2.2.2.2, ite_eq_right (by omega)]

/-- An Open block has a nonempty free list, headed by `e_head`. -/
theorem open_free {s : Cedar} (ha : s.AllocOK) {iN : Nat} (hi : s.InList s.classify .opened iN) :
    ∃ L h0, s.FreeOK iN L ∧ h0 ∈ L ∧ (s.blk iN).eHead = (h0 : Int) := by
  obtain ⟨hi0, his, hic⟩ := hi
  obtain ⟨L, hL⟩ := ha.free iN his
  cases L with
  | nil =>
    exfalso
    have hc := hL.count
    simp only [freeCount, List.length_nil, ite_eq_right (by omega : iN ≠ 0)] at hc
    have h0 : (s.blk iN).num = 0 := by simp at hc; omega
    simp [classify, h0] at hic
  | cons h0 L => exact ⟨_, h0, hL, List.mem_cons_self, hL.head h0 rfl⟩

/-- **The scan of `find_places`** over the Open list, starting at an Open block `idx` and stopping
at the Open block `bz`. -/
theorem findPlacesLoop_spec {c0 : Nat} {rest : List Nat} (h256 : ∀ l ∈ c0 :: rest, l < 256) (nc bz : Int) :
    ∀ (fuel : Nat) (s : Cedar) (iN : Nat), s.AllocOK → s.InList s.classify .opened iN →
      ((iN : Int) = bz ∨ ∃ bN : Nat, bz = bN ∧ s.InList s.classify .opened bN) →
      (findPlacesLoop (c0 :: rest) nc bz fuel s iN).1.AllocOK ∧
      (∀ t, (findPlacesLoop (c0 :: rest) nc bz fuel s iN).1.node t = s.node t) ∧
      (∀ t, (findPlacesLoop (c0 :: rest) nc bz fuel s iN).1.info t = s.info t) ∧
      s.Frame (findPlacesLoop (c0 :: rest) nc bz fuel s iN).1 ∧
      (∀ e, (findPlacesLoop (c0 :: rest) nc bz fuel s iN).2 = some e → 0 ≤ e ∧ 256 ≤ e.toNat ∧
        ∀ l ∈ c0 :: rest, (findPlacesLoop (c0 :: rest) nc bz fuel s iN).1.IsFree (e.toNat ^^^ c0 ^^^ l)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s iN ha _ _
    exact ⟨ha, fun _ => rfl, fun _ => rfl, Frame.refl _, fun e he => by simp [findPlacesLoop] at he⟩
  | succ fuel ih =>
    intro s iN ha hi hbz
    rw [findPlacesLoop_succ']
    obtain ⟨L, h0, hL, hh0, hhead⟩ := open_free ha hi
    have hsh := ha.shape
    obtain ⟨hi0, his, hic⟩ := hi
    split
    · -- a fit: `e_head` moves to it
      rename_i e hfound
      have hscan : s.scanFree c0 rest (s.blk iN).eHead 257 (s.blk iN).eHead = some e := by
        split at hfound
        · exact hfound
        · cases hfound
      rw [hhead] at hscan
      obtain ⟨rN, hrN, rfl, hall⟩ := scanFree_spec hL c0 rest (h0 : Int) 257 h0 e hh0 hscan
      have hfreeR := ((hL.mem rN).1 hrN)
      dsimp only
      refine ⟨ha.rehead his hL hrN, fun t => rfl, fun t => rfl, frame_modBlk _ _ _, fun e' he' => ?_⟩
      simp only [Option.some.injEq] at he'
      subst he'
      rw [Int.toNat_natCast]
      have hblk : rN / 256 = iN := hfreeR.2
      have hsz : s.size % 256 = 0 := hsh.sizeMod
      refine ⟨Int.natCast_nonneg _, by omega, fun l hl => ?_⟩
      have hl256 := h256 l hl
      have hc256 := h256 c0 List.mem_cons_self
      have hdiv : (rN ^^^ c0 ^^^ l) / 256 = iN := by rw [xor_div _ hl256, xor_div _ hc256, hblk]
      rcases List.mem_cons.1 hl with rfl | hl'
      · rw [xor_xor_cancel]
        exact ⟨hfreeR.1.1, hfreeR.1.2.1, hfreeR.1.2.2⟩
      · have := (allFree_iff s _ rest).1 hall l hl'
        rw [ixor_ofNat, ixor_ofNat, Int.toNat_natCast] at this
        refine ⟨fun h0 => by rw [h0] at hdiv; omega, ?_, this⟩
        show rN ^^^ c0 ^^^ l < s.size
        omega
    · -- no fit: raise the counters and continue with the next Open block
      have hfail := findPlaces_fail ha ⟨hi0, his, hic⟩ nc
      simp only at hfail
      obtain ⟨ha4, hn4, hi4, hf4, hnext, hcl4, hs4, hnext'⟩ := hfail
      rw [hs4] at ha4 hn4 hi4 hf4 hcl4
      rw [hnext'] at hnext
      split
      · exact ⟨ha4, hn4, hi4, hf4, fun e he => by cases he⟩
      · rename_i hne
        have hbz' : ∃ bN : Nat, bz = bN ∧ s.InList s.classify .opened bN := by
          rcases hbz with h | h
          · exact absurd (by rw [h]; simp) hne
          · exact h
        obtain ⟨bN, rfl, hbN⟩ := hbz'
        have hbNi : bN ≠ iN := fun e => hne (by rw [e]; simp)
        -- the next block is in the Open list too
        obtain ⟨Lo, hLo⟩ := ha.lists .opened
        have hiLo : iN ∈ Lo := (hLo.mem iN).2 ⟨hi0, his, hic⟩
        have hbLo : bN ∈ Lo := (hLo.mem bN).2 hbN
        have hcyc : IsCycle s.bnext s.bprev Lo := hLo.cycle
        have hnLo : s.bnext iN ∈ Lo := hcyc.next_mem hiLo
        have hlen : 2 ≤ Lo.length := by
          have := hLo.cycle.nodup
          cases Lo with
          | nil => simp at hiLo
          | cons a Lo' =>
            cases Lo' with
            | nil => simp at hiLo hbLo; exact absurd (hbLo.trans hiLo.symm) hbNi
            | cons b Lo'' => simp
        have hnei : s.bnext iN ≠ iN := hcyc.next_ne hiLo hlen
        have hnextNat : (s.blk iN).next = ((s.bnext iN : Nat) : Int) := by
          simp only [bnext]; rw [Int.toNat_of_nonneg (hLo.links iN hiLo).1]
        rw [hnext, hnextNat]
        have hIn4 : ∀ k, k ≠ iN → s.InList s.classify .opened k →
            (failStep s iN nc).InList (failStep s iN nc).classify .opened k := fun k hk hki =>
          ⟨hki.1, by rw [hf4.size]; exact hki.2.1, by rw [hcl4 k hk]; exact hki.2.2⟩
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (failStep s iN nc) (s.bnext iN) ha4
          (hIn4 _ hnei ((hLo.mem _).1 hnLo)) (Or.inr ⟨bN, rfl, hIn4 bN hbNi hbN⟩)
        exact ⟨i1, fun t => by rw [i2, hn4], fun t => by rw [i3, hi4], hf4.trans i4, i5⟩

/-- States with the same nodes, infos, size and layout have the same walks and contents. -/
theorem walk_of_view {s s' : Cedar} (hred : s'.reduced = s.reduced) (hn : ∀ j, s'.node j = s.node j) :
    ∀ P n, s'.walk n P = s.walk n P := by
  have hbo : ∀ n, s'.baseOf n = s.baseOf n := fun n => by simp only [baseOf, hred, hn]
  exact walk_congr fun n c => by unfold child; rw [hbo, hn]

/-- **`find_places(child)`**: every requested slot is free at the returned base, the allocator and
trie invariants are preserved, and nothing the trie can see changes. -/
theorem findPlaces_trie {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) {c0 : Nat}
    {rest : List Nat} (h256 : ∀ l ∈ c0 :: rest, l < 256) :
    (s.findPlaces (c0 :: rest)).1.AllocOK ∧ (s.findPlaces (c0 :: rest)).1.TrieCore x ∧
    0 ≤ (s.findPlaces (c0 :: rest)).2 ∧ 256 ≤ (s.findPlaces (c0 :: rest)).2.toNat ∧
    (∀ l ∈ c0 :: rest, (s.findPlaces (c0 :: rest)).1.IsFree ((s.findPlaces (c0 :: rest)).2.toNat ^^^ c0 ^^^ l)) ∧
    (s.findPlaces (c0 :: rest)).1.reduced = s.reduced ∧ (s.findPlaces (c0 :: rest)).1.entries = s.entries ∧
    (∀ t, t < s.size → (s.findPlaces (c0 :: rest)).1.node t = s.node t) ∧
    (∀ t, (s.findPlaces (c0 :: rest)).1.info t = s.info t) ∧
    (∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → (s.findPlaces (c0 :: rest)).1.walk n P = s.walk n P) ∧
    (∀ k, (s.findPlaces (c0 :: rest)).1.contents k = s.contents k) ∧
    (∀ t, (s.findPlaces (c0 :: rest)).1.Occ t ↔ s.Occ t) ∧ s.size ≤ (s.findPlaces (c0 :: rest)).1.size := by
  -- the scan of the Open list
  have hscan : ∃ s1 r, (s.findPlaces (c0 :: rest)) = (match r with
        | some e => (s1, e)
        | none => (s1.addBlock.1, s1.addBlock.2 * 256)) ∧
      s1.AllocOK ∧ (∀ t, s1.node t = s.node t) ∧ (∀ t, s1.info t = s.info t) ∧ s.Frame s1 ∧
      (∀ e, r = some e → 0 ≤ e ∧ 256 ≤ e.toNat ∧ ∀ l ∈ c0 :: rest, s1.IsFree (e.toNat ^^^ c0 ^^^ l)) := by
    by_cases ho : s.headOpen = 0
    · refine ⟨s, none, ?_, ha, fun _ => rfl, fun _ => rfl, Frame.refl _, fun e he => by cases he⟩
      simp only [findPlaces, ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨Lo, hLo⟩ := ha.lists .opened
      have hh := hLo.head
      simp only [head] at hh
      cases Lo with
      | nil => simp at hh; exact absurd hh ho
      | cons h0 Lo' =>
        simp only [List.head?_cons, Option.getD_some] at hh
        have hi : s.InList s.classify .opened h0 := (hLo.mem h0).1 List.mem_cons_self
        have hpm : s.bprev h0 ∈ h0 :: Lo' := hLo.cycle.prev_mem List.mem_cons_self
        have hbz : (s.blk h0).prev = ((s.bprev h0 : Nat) : Int) := by
          simp only [bprev]; rw [Int.toNat_of_nonneg (hLo.links h0 List.mem_cons_self).2]
        have hl := findPlacesLoop_spec h256 ((c0 :: rest).length : Int) (s.blk h0).prev
          (s.blocks.size + 1) s h0 ha hi (Or.inr ⟨s.bprev h0, hbz, (hLo.mem _).1 hpm⟩)
        refine ⟨_, _, ?_, hl⟩
        have hne : ((h0 : Int) != 0) = true := by
          have := hi.1; simp only [bne_iff_ne, ne_eq]; omega
        simp only [findPlaces, hh, Int.toNat_natCast, hne, ↓reduceIte]
        split
        · rename_i e he; rw [he]
        · rename_i he; rw [he]
  obtain ⟨s1, r, heq, ha1, hn1, hi1, hf1, hr1⟩ := hscan
  rw [heq]
  have h1 : s1.TrieCore x := h.of_view hf1.reduced hf1.size hn1 hi1
  have hw1 := walk_of_view hf1.reduced hn1
  have hocc1 : ∀ t, s1.Occ t ↔ s.Occ t := fun t => by simp only [Occ, hn1, hf1.size]
  cases r with
  | some e =>
    obtain ⟨he0, he256, hfree⟩ := hr1 e rfl
    exact ⟨ha1, h1, he0, he256, hfree, hf1.reduced, hf1.entries, fun t _ => hn1 t, hi1,
      fun P n _ _ => hw1 P n, contents_of_view hf1.reduced hn1, hocc1, Nat.le_of_eq hf1.size.symm⟩
  | none =>
    dsimp only
    obtain ⟨ha2, h2, hsz2, hred2, _, hent2, _, hold2, hnew2, _, hinfo2⟩ := addBlock_spec ha1
    obtain ⟨ht2, _, hwalk2, hcont2⟩ := h1.addBlock ha1
    have hmod := ha1.shape.sizeMod
    have hlo := ha1.shape.sizeLo
    have he : s1.addBlock.2 * 256 = (s1.size : Int) := by rw [h2]; omega
    rw [he, Int.toNat_natCast]
    refine ⟨ha2, ht2, Int.natCast_nonneg _, hlo, fun l hl => ?_, hred2.trans hf1.reduced,
      hent2.trans hf1.entries, fun t ht => by rw [hold2 t (by rw [hf1.size]; exact ht), hn1],
      fun t => by rw [hinfo2, hi1], fun P n hP hn => by rw [hwalk2 P n hP ((hocc1 n).2 |> fun f => hn.imp id f), hw1],
      fun k => by rw [hcont2, contents_of_view hf1.reduced hn1], fun t => ?_, by rw [hsz2, hf1.size]; omega⟩
    · have hl256 := h256 l hl
      have hc256 := h256 c0 List.mem_cons_self
      have hdiv : (s1.size ^^^ c0 ^^^ l) / 256 = s1.size / 256 := by rw [xor_div _ hl256, xor_div _ hc256]
      exact hnew2 _ (by omega) (by omega)
    · rw [← hocc1 t]
      by_cases ht : t < s1.size
      · simp only [Occ, hold2 t ht, hsz2]
        constructor
        · rintro ⟨a, _, c⟩; exact ⟨a, ht, c⟩
        · rintro ⟨a, _, c⟩; exact ⟨a, by omega, c⟩
      · refine ⟨fun h' => ?_, fun h' => absurd h'.2.1 ht⟩
        by_cases ht2 : t < s1.size + 256
        · have := (hnew2 t (by omega) ht2).2.2; have := h'.2.2; omega
        · have := h'.2.1; rw [hsz2] at this; omega

end Cedar
end Cedarwood
