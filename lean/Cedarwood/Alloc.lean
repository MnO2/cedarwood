/-
# The slot allocator

`AllocOK s` is the allocator invariant that `validate_loaded_state` checks at load time:

* the free slots of every active block form one cyclic doubly linked list (`base`/`check` hold the
  negated predecessor/successor), its length is the block's free count (`num`, minus the reserved
  root in block 0) and `e_head` is a member whenever the list is nonempty;
* every active non-root block is in exactly the Open, Closed or Full list that its counters
  classify it into (`ListsOK s s.classify`);
* the counters are in range.

This file proves that `pop_e_node` and `push_e_node` preserve it, and what they do to slots.
-/
import Cedarwood.Blocks

namespace Cedarwood
namespace Cedar

/-- Free-list successor of a free slot. -/
def fnext (s : Cedar) (t : Nat) : Nat := (-(s.node t).check).toNat
/-- Free-list predecessor of a free slot. -/
def fprev (s : Cedar) (t : Nat) : Nat := (-(s.node t).base).toNat

/-- A free slot: active, not the root, negative `check`. -/
def IsFree (s : Cedar) (t : Nat) : Prop := t ≠ 0 ∧ t < s.size ∧ (s.node t).check < 0

/-- Actual free slots of block `k` (block 0's `num` counts the reserved root). -/
def freeCount (s : Cedar) (k : Nat) : Int := (s.blk k).num - if k = 0 then 1 else 0

/-- The free list of block `k` is `L`. -/
structure FreeOK (s : Cedar) (k : Nat) (L : List Nat) : Prop where
  cycle : IsCycle s.fnext s.fprev L
  mem : ∀ t, t ∈ L ↔ s.IsFree t ∧ t / 256 = k
  count : (L.length : Int) = s.freeCount k
  head : ∀ h, L.head? = some h → (s.blk k).eHead = h
  base : ∀ t ∈ L, (s.node t).base < 0

/-- The block list a block belongs in. -/
def classify (s : Cedar) (k : Nat) : BlockType :=
  if (s.blk k).num = 0 then .full
  else if (s.blk k).num = 1 ∨ (s.blk k).trial = s.maxTrial then .closed
  else .opened

/-- Array shape. -/
structure Shape (s : Cedar) : Prop where
  arraySize : s.array.size = s.capacity
  ninfosSize : s.ninfos.size = s.capacity
  blocksSize : s.blocks.size = s.capacity / 256
  sizeLo : 256 ≤ s.size
  sizeHi : s.size ≤ s.capacity
  sizeMod : s.size % 256 = 0
  capMod : s.capacity % 256 = 0

/-- The allocator invariant. -/
structure AllocOK (s : Cedar) : Prop where
  shape : s.Shape
  free : ∀ k < s.size / 256, ∃ L, s.FreeOK k L
  lists : s.ListsOK s.classify
  num : ∀ k < s.size / 256, 0 ≤ (s.blk k).num
  trial : ∀ k < s.size / 256, 0 ≤ (s.blk k).trial ∧ (s.blk k).trial ≤ s.maxTrial
  maxTrial : 0 < s.maxTrial
  inactive : ∀ k, s.size / 256 ≤ k → (s.blk k).num = 256 ∧ (s.blk k).trial = 0
  inactiveNode : ∀ t, s.size ≤ t → s.node t = default
  rootCheck : (s.node 0).check = -1

theorem Shape.blocks_le {s : Cedar} (h : s.Shape) : s.size / 256 ≤ s.blocks.size := by
  rw [h.blocksSize]; exact Nat.div_le_div_right h.sizeHi

theorem Shape.lt_array {s : Cedar} (h : s.Shape) {t : Nat} (ht : t < s.size) : t < s.array.size := by
  rw [h.arraySize]; exact Nat.lt_of_lt_of_le ht h.sizeHi

theorem Shape.lt_ninfos {s : Cedar} (h : s.Shape) {t : Nat} (ht : t < s.size) : t < s.ninfos.size := by
  rw [h.ninfosSize]; exact Nat.lt_of_lt_of_le ht h.sizeHi

theorem Shape.blk_lt {s : Cedar} (h : s.Shape) {t : Nat} (ht : t < s.size) : t / 256 < s.blocks.size :=
  Nat.lt_of_lt_of_le (Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero h.sizeMod) ht) h.blocks_le

/-- `ListsOK` only looks at the assignment of active non-root blocks. -/
theorem ListsOK.congr_assign {s : Cedar} {a b : Nat → BlockType} (h : s.ListsOK a)
    (hab : ∀ k, 0 < k → k < s.size / 256 → a k = b k) : s.ListsOK b := by
  intro t
  obtain ⟨L, hL⟩ := h t
  refine ⟨L, hL.cycle, fun k => ?_, hL.head, hL.links⟩
  rw [hL.mem k]
  simp only [InList]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hab k h1 h2).symm.trans h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hab k h1 h2).trans h3⟩

end Cedar
end Cedarwood

namespace Cedarwood
namespace Cedar

/-! ## Reads after writes, for the derived views -/

@[simp] theorem node_setBase (s : Cedar) (i j : Nat) (b : Int) :
    (s.setBase i b).node j = if i = j ∧ i < s.array.size then { s.node i with base := b } else s.node j := by
  simp [setBase]

@[simp] theorem node_setCheck (s : Cedar) (i j : Nat) (c : Int) :
    (s.setCheck i c).node j = if i = j ∧ i < s.array.size then { s.node i with check := c } else s.node j := by
  simp [setCheck]

@[simp] theorem setBase_arraySize (s : Cedar) (i : Nat) (b : Int) : (s.setBase i b).array.size = s.array.size := by
  simp [setBase]
@[simp] theorem setCheck_arraySize (s : Cedar) (i : Nat) (c : Int) : (s.setCheck i c).array.size = s.array.size := by
  simp [setCheck]
@[simp] theorem modBlk_arraySize (s : Cedar) (i : Nat) (f : Block → Block) :
    (s.modBlk i f).array.size = s.array.size := rfl
@[simp] theorem node_modBlk (s : Cedar) (i j : Nat) (f : Block → Block) : (s.modBlk i f).node j = s.node j := rfl
@[simp] theorem info_modBlk (s : Cedar) (i j : Nat) (f : Block → Block) : (s.modBlk i f).info j = s.info j := rfl
@[simp] theorem blk_setBase (s : Cedar) (i j : Nat) (b : Int) : (s.setBase i b).blk j = s.blk j := rfl
@[simp] theorem blk_setCheck (s : Cedar) (i j : Nat) (c : Int) : (s.setCheck i c).blk j = s.blk j := rfl
@[simp] theorem info_setBase (s : Cedar) (i j : Nat) (b : Int) : (s.setBase i b).info j = s.info j := rfl
@[simp] theorem info_setCheck (s : Cedar) (i j : Nat) (c : Int) : (s.setCheck i c).info j = s.info j := rfl
@[simp] theorem setBase_size (s : Cedar) (i : Nat) (b : Int) : (s.setBase i b).size = s.size := rfl
@[simp] theorem setCheck_size (s : Cedar) (i : Nat) (c : Int) : (s.setCheck i c).size = s.size := rfl
@[simp] theorem setBase_maxTrial (s : Cedar) (i : Nat) (b : Int) : (s.setBase i b).maxTrial = s.maxTrial := rfl
@[simp] theorem setCheck_maxTrial (s : Cedar) (i : Nat) (c : Int) : (s.setCheck i c).maxTrial = s.maxTrial := rfl
@[simp] theorem modBlk_maxTrial (s : Cedar) (i : Nat) (f : Block → Block) : (s.modBlk i f).maxTrial = s.maxTrial := rfl
@[simp] theorem setBase_head (s : Cedar) (i : Nat) (b : Int) (t : BlockType) : (s.setBase i b).head t = s.head t := by
  cases t <;> rfl
@[simp] theorem setCheck_head (s : Cedar) (i : Nat) (c : Int) (t : BlockType) : (s.setCheck i c).head t = s.head t := by
  cases t <;> rfl

theorem frame_setBase (s : Cedar) (i : Nat) (b : Int) : s.Frame (s.setBase i b) := frame_setNode _ _ _
theorem frame_setCheck (s : Cedar) (i : Nat) (c : Int) : s.Frame (s.setCheck i c) := frame_setNode _ _ _
theorem frame_modBlk (s : Cedar) (i : Nat) (f : Block → Block) : s.Frame (s.modBlk i f) := frame_setBlk _ _ _

/-- Free lists only depend on the nodes and the counters of their own block. -/
theorem FreeOK.congr {s s' : Cedar} {k : Nat} {L : List Nat} (h : s.FreeOK k L)
    (hnode : ∀ t, t / 256 = k → s'.node t = s.node t) (hnum : (s'.blk k).num = (s.blk k).num)
    (hhead : (s'.blk k).eHead = (s.blk k).eHead) (hsize : s'.size = s.size) : s'.FreeOK k L := by
  have hmemk : ∀ t ∈ L, t / 256 = k := fun t ht => ((h.mem t).1 ht).2
  refine ⟨h.cycle.congr (fun u hu => ?_) (fun v hv => ?_), fun t => ?_, ?_, ?_, ?_⟩
  · simp [fnext, hnode u (hmemk u hu)]
  · simp [fprev, hnode v (hmemk v hv)]
  · rw [h.mem t]
    simp only [IsFree, hsize]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨a, b, by rw [hnode t d]; exact c⟩, d⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨a, b, by rw [hnode t d] at c; exact c⟩, d⟩
  · simp only [freeCount, hnum]; exact h.count
  · intro x hx; rw [hhead]; exact h.head x hx
  · intro t ht; rw [hnode t (hmemk t ht)]; exact h.base t ht

end Cedar
end Cedarwood

namespace Cedarwood
namespace Cedar

/-! ## `pop_e_node`, split at the chosen slot -/

/-- The middle of `pop_e_node`: take slot `e` out of its block's free list and fix the block
counters and lists. -/
def unlinkAt (s : Cedar) (e : Int) : Cedar :=
  let i := e / 256
  let nBase := (s.node e.toNat).base
  let nCheck := (s.node e.toNat).check
  let s := s.modBlk i.toNat fun b => { b with num := b.num - 1 }
  if (s.blk i.toNat).num == (if i == 0 then 1 else 0) then
    if i != 0 then s.transferBlock i .closed .full (s.headFull == 0) else s
  else
    let s := s.setCheck (-nBase).toNat nCheck
    let s := s.setBase (-nCheck).toNat nBase
    let s := if e == (s.blk i.toNat).eHead then s.modBlk i.toNat fun b => { b with eHead := -nCheck } else s
    if i != 0 && (s.blk i.toNat).num == 1 && (s.blk i.toNat).trial != s.maxTrial then
      s.transferBlock i .opened .closed (s.headClosed == 0)
    else s

/-- The end of `pop_e_node`: initialise the claimed slot and, for a parent without a base, set it. -/
def occupyAt (s : Cedar) (e base : Int) (label : Nat) (frm : Int) : Cedar :=
  if s.reduced then
    let s := s.setBase e.toNat VALUE_LIMIT
    let s := s.setCheck e.toNat frm
    if base < 0 then s.setBase frm.toNat (-(ixor e label) - 1) else s
  else
    let s := s.setBase e.toNat (if label != 0 then -1 else 0)
    let s := s.setCheck e.toNat frm
    if base < 0 then s.setBase frm.toNat (ixor e label) else s

theorem popENode_eq (s : Cedar) (base : Int) (label : Nat) (frm : Int) :
    s.popENode base label frm =
      (((if base < 0 then s.findPlace else (s, ixor base label)).1.unlinkAt
          (if base < 0 then s.findPlace else (s, ixor base label)).2).occupyAt
          (if base < 0 then s.findPlace else (s, ixor base label)).2 base label frm,
        (if base < 0 then s.findPlace else (s, ixor base label)).2) := by
  unfold popENode
  generalize (if base < 0 then s.findPlace else (s, ixor base label)) = r
  obtain ⟨s', e⟩ := r
  rfl

theorem ediv256_natCast (e : Nat) : ((e : Int) / 256) = ((e / 256 : Nat) : Int) := by
  omega

/-- What removing a free slot does. `L` is the free list of the slot's block. -/
theorem classify_congr {s s' : Cedar} {k : Nat} (hnum : (s'.blk k).num = (s.blk k).num)
    (htrial : (s'.blk k).trial = (s.blk k).trial) (hmt : s'.maxTrial = s.maxTrial) :
    s'.classify k = s.classify k := by
  simp [classify, hnum, htrial, hmt]

/-- `unlinkAt` on a natural-number slot, with its conditions as propositions. -/
def unlinkAt' (s : Cedar) (e : Nat) : Cedar :=
  let k := e / 256
  let s1 := s.modBlk k fun b => { b with num := b.num - 1 }
  if (s1.blk k).num = (if k = 0 then 1 else 0) then
    if k ≠ 0 then s1.transferBlock (k : Nat) .closed .full (s1.headFull == 0) else s1
  else
    let s2 := (s1.setCheck (s.fprev e) (s.node e).check).setBase (s.fnext e) (s.node e).base
    let s3 := if (e : Int) = (s2.blk k).eHead then s2.modBlk k fun b => { b with eHead := -(s.node e).check } else s2
    if k ≠ 0 ∧ (s3.blk k).num = 1 ∧ (s3.blk k).trial ≠ s3.maxTrial then
      s3.transferBlock (k : Nat) .opened .closed (s3.headClosed == 0)
    else s3

theorem unlinkAt_eq (s : Cedar) (e : Nat) : s.unlinkAt e = s.unlinkAt' e := by
  have hi_int : ((e : Int) / 256) = ((e / 256 : Nat) : Int) := ediv256_natCast e
  have hci : (((e / 256 : Nat) : Int) == 0) = decide (e / 256 = 0) := by
    by_cases h : e / 256 = 0 <;> simp [h] <;> omega
  simp only [unlinkAt, unlinkAt', Int.toNat_natCast, hi_int, hci, fprev, fnext, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true, Int.natCast_eq_zero, and_assoc]
  congr

/-- What taking the free slot `e` out of its list does to the state. -/
structure Unlinked (s s' : Cedar) (e : Nat) : Prop where
  frame : s.Frame s'
  checkSign : ∀ t, (s'.node t).check = (s.node t).check ∨ ((s'.node t).check < 0 ∧ (s.node t).check < 0)
  occupied : ∀ t, ¬s.IsFree t → s'.node t = s.node t
  info : ∀ t, s'.info t = s.info t
  rej : ∀ t, s'.rej t = s.rej t
  otherBlk : ∀ k, k ≠ e / 256 → (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).trial = (s.blk k).trial ∧
    (s'.blk k).eHead = (s.blk k).eHead
  otherNode : ∀ t, t / 256 ≠ e / 256 → s'.node t = s.node t
  list : ∃ L', IsCycle s'.fnext s'.fprev L' ∧ (∀ t, t ∈ L' ↔ s.IsFree t ∧ t / 256 = e / 256 ∧ t ≠ e) ∧
    (L'.length : Int) = s'.freeCount (e / 256) ∧
    (∀ h, L'.head? = some h → (s'.blk (e / 256)).eHead = h) ∧ (∀ t ∈ L', (s'.node t).base < 0)
  trial : (s'.blk (e / 256)).trial = (s.blk (e / 256)).trial
  num : (s'.blk (e / 256)).num = (s.blk (e / 256)).num - 1
  lists : s'.ListsOK s'.classify

theorem unlinkAt_spec {s : Cedar} (ha : s.AllocOK) {e : Nat} (he : s.IsFree e) :
    s.Unlinked (s.unlinkAt e) e := by
  have hsh := ha.shape
  obtain ⟨he0, hes, hec⟩ := he
  have hi : e / 256 < s.size / 256 := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hsh.sizeMod) hes
  have hib : e / 256 < s.blocks.size := hsh.blk_lt hes
  obtain ⟨L, hL⟩ := ha.free (e / 256) hi
  have heL : e ∈ L := (hL.mem e).2 ⟨⟨he0, hes, hec⟩, rfl⟩
  have hcount := hL.count
  have hnum : (s.blk (e / 256)).num = L.length + (if e / 256 = 0 then 1 else 0) := by
    simp only [freeCount] at hcount
    by_cases h : e / 256 = 0 <;> simp only [h, ↓reduceIte] at hcount ⊢ <;> omega
  have hlen1 : 1 ≤ L.length := List.length_pos_of_mem heL
  have hnB : (s.node e).base < 0 := hL.base e heL
  rw [unlinkAt_eq]
  unfold unlinkAt'
  dsimp only
  -- the state after decrementing `num`
  generalize hs1 : (s.modBlk (e / 256) fun b => { b with num := b.num - 1 }) = s1
  have hs1node : ∀ t, s1.node t = s.node t := fun t => by rw [← hs1]; rfl
  have hs1info : ∀ t, s1.info t = s.info t := fun t => by rw [← hs1]; rfl
  have hs1rej : ∀ t, s1.rej t = s.rej t := fun t => by rw [← hs1]; rfl
  have hs1blk : ∀ k, s1.blk k = if e / 256 = k then { s.blk (e / 256) with num := (s.blk (e / 256)).num - 1 }
      else s.blk k := fun k => by rw [← hs1]; exact blk_modBlk _ _ _ hib
  have hs1frame : s.Frame s1 := hs1 ▸ frame_modBlk _ _ _
  have hlists1 : s1.ListsOK s.classify := ha.lists.congr (hs1 ▸ rfl)
    (fun k => by rw [hs1blk]; split <;> simp_all) (fun k => by rw [hs1blk]; split <;> simp_all)
    (fun t => by rw [← hs1]; simp)
  have hother1 : ∀ k, k ≠ e / 256 → s1.blk k = s.blk k := fun k hk => by
    rw [hs1blk, ite_eq_right (Ne.symm hk)]
  have hk1 : s1.blk (e / 256) = { s.blk (e / 256) with num := (s.blk (e / 256)).num - 1 } := by
    rw [hs1blk, ite_eq_left rfl]
  have hsize1 : s1.size = s.size := hs1frame.size
  have hmt1 : s1.maxTrial = s.maxTrial := hs1frame.maxTrial
  have hbs1 : s1.size / 256 ≤ s1.blocks.size := by
    rw [hsize1, hs1frame.blocksSize]; exact hsh.blocks_le
  by_cases hlast : L.length = 1
  · -- `e` is the last free slot of its block
    have hLe : L = [e] := by
      cases L with
      | nil => simp at hlast
      | cons a L' =>
        cases L' with
        | nil => simp at heL; simp [heL]
        | cons _ _ => simp at hlast
    have hnofree : ∀ t, s.IsFree t → t / 256 = e / 256 → t = e := fun t ht hk => by
      have := (hL.mem t).2 ⟨ht, hk⟩; rw [hLe] at this; simpa using this
    have hc : (s1.blk (e / 256)).num = (if e / 256 = 0 then 1 else 0) := by
      rw [hk1]; simp only [hnum, hlast]; split <;> omega
    rw [ite_eq_left hc]
    have hlist_empty : ∀ (s' : Cedar), (s'.blk (e / 256)).num = (s1.blk (e / 256)).num →
        ∃ L', IsCycle s'.fnext s'.fprev L' ∧ (∀ t, t ∈ L' ↔ s.IsFree t ∧ t / 256 = e / 256 ∧ t ≠ e) ∧
          (L'.length : Int) = s'.freeCount (e / 256) ∧
          (∀ h, L'.head? = some h → (s'.blk (e / 256)).eHead = h) ∧ (∀ t ∈ L', (s'.node t).base < 0) := by
      intro s' hn'
      refine ⟨[], IsCycle.nil, fun t => ?_, ?_, by simp, by simp⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro ht hk htne; exact htne (hnofree t ht hk)
      · simp only [freeCount, hn', hc, List.length_nil]; split <;> simp
    by_cases hk0 : e / 256 = 0
    · rw [ite_eq_right (by simp [hk0])]
      refine ⟨hs1frame, fun t => Or.inl (by rw [hs1node]), fun t _ => hs1node t, hs1info, hs1rej,
        fun k hk => by rw [hother1 k hk]; exact ⟨rfl, rfl, rfl⟩, fun t _ => hs1node t,
        hlist_empty s1 rfl, by rw [hk1], by rw [hk1], ?_⟩
      exact hlists1.congr_assign fun k hk _ => by
        rw [classify_congr (s := s1) (s' := s) (by rw [hother1 k (by omega)])
          (by rw [hother1 k (by omega)]) hmt1.symm]
    · rw [ite_eq_left hk0]
      have hcls : s.classify (e / 256) = .closed := by simp [classify, hnum, hlast, hk0]
      have htr := transferBlock_spec hlists1 (idx := e / 256) (fr := .closed) (to := .full)
        ⟨Nat.pos_of_ne_zero hk0, hsize1 ▸ hi, hcls⟩ (by decide)
        (by simp [hk1, hnum, hlast, hk0]) (hsize1 ▸ hsh.sizeLo) hbs1
      simp only [head] at htr
      obtain ⟨hlists', hfields', hnodes', hframe'⟩ := htr
      have hnodeE : ∀ t, (s1.transferBlock (e / 256 : Nat) .closed .full (s1.headFull == 0)).node t = s.node t :=
        fun t => (hnodes' t).1.trans (hs1node t)
      refine ⟨hs1frame.trans hframe', fun t => Or.inl (by rw [hnodeE]), fun t _ => hnodeE t,
        fun t => (hnodes' t).2.1.trans (hs1info t), fun t => (hnodes' t).2.2.trans (hs1rej t), ?_,
        fun t _ => hnodeE t, hlist_empty _ (hfields' _).1, ?_, ?_, ?_⟩
      · intro k hk
        have := hfields' k; rw [hother1 k hk] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
      · rw [(hfields' _).2.1, hk1]
      · rw [(hfields' _).1, hk1]
      · refine hlists'.congr_assign fun k hk _ => ?_
        simp only [reassign]
        split
        · rename_i hke
          subst hke
          have h0 := (hfields' (e / 256)).1
          have hk0' : ¬ e < 256 := by omega
          simp only [classify, h0, hk1]
          simp [hnum, hlast, hk0']
        · rename_i hne
          have := hfields' k
          rw [hother1 k hne] at this
          exact (classify_congr this.1 this.2.1 (hframe'.maxTrial.trans hmt1)).symm
  · -- other free slots remain in the block
    have hlen2 : 2 ≤ L.length := by omega
    have hc : ¬ (s1.blk (e / 256)).num = (if e / 256 = 0 then 1 else 0) := by
      rw [hk1]; simp only [hnum]; split <;> omega
    rw [ite_eq_right hc]
    have hcyc := hL.cycle
    have huL : s.fprev e ∈ L := hcyc.prev_mem heL
    have hwL : s.fnext e ∈ L := hcyc.next_mem heL
    have huF := ((hL.mem _).1 huL).1
    have hwF := ((hL.mem _).1 hwL).1
    have hneC : (s.node e).check < 0 := hec
    have hCe : (s.node e).check = -((s.fnext e : Nat) : Int) := by simp only [fnext]; omega
    have hBe : (s.node e).base = -((s.fprev e : Nat) : Int) := by simp only [fprev]; omega
    generalize hs2 : (s1.setCheck (s.fprev e) (s.node e).check).setBase (s.fnext e) (s.node e).base = s2
    have huA : s.fprev e < s.array.size := hsh.lt_array huF.2.1
    have hwA : s.fnext e < s.array.size := hsh.lt_array hwF.2.1
    have hs2check : ∀ t, (s2.node t).check = if t = s.fprev e then (s.node e).check else (s.node t).check := by
      intro t; rw [← hs2]
      simp only [node_setBase, node_setCheck, setCheck_arraySize, hs1node, hs1frame.arraySize, huA, hwA,
        and_true]
      by_cases h1 : s.fnext e = t
      · subst h1
        by_cases h2 : s.fprev e = s.fnext e
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · by_cases h2 : s.fprev e = t
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h2]
    have hs2base : ∀ t, (s2.node t).base = if t = s.fnext e then (s.node e).base else (s.node t).base := by
      intro t; rw [← hs2]
      simp only [node_setBase, node_setCheck, setCheck_arraySize, hs1node, hs1frame.arraySize, huA, hwA,
        and_true]
      by_cases h1 : s.fnext e = t
      · subst h1; simp
      · by_cases h2 : s.fprev e = t
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1]
    have hs2blk : ∀ k, s2.blk k = s1.blk k := fun k => by rw [← hs2]; rfl
    have hs2info : ∀ t, s2.info t = s.info t := fun t => by rw [← hs2]; exact hs1info t
    have hs2rej : ∀ t, s2.rej t = s.rej t := fun t => by rw [← hs2]; exact hs1rej t
    have hs2frame : s.Frame s2 := hs2 ▸ (hs1frame.trans (frame_setCheck _ _ _)).trans (frame_setBase _ _ _)
    have hs2head : ∀ t, s2.head t = s1.head t := fun t => by rw [← hs2]; simp
    have hs2fnext : ∀ t, s2.fnext t = if t = s.fprev e then s.fnext e else s.fnext t := by
      intro t; simp only [fnext, hs2check]; split <;> simp []
    have hs2fprev : ∀ t, s2.fprev t = if t = s.fnext e then s.fprev e else s.fprev t := by
      intro t; simp only [fprev, hs2base]; split <;> simp []
    -- the free list without `e`
    obtain ⟨A, B, hAB⟩ := List.append_of_mem heL
    have hcycAB : IsCycle s2.fnext s2.fprev (A ++ B) :=
      (hAB ▸ hcyc).remove (fun u _ => hs2fnext u) (fun v _ => hs2fprev v)
    have hndL : L.Nodup := hcyc.nodup
    have heA : e ∉ A := fun hm => by
      rw [hAB, List.nodup_append] at hndL; exact hndL.2.2 e hm e (by simp) rfl
    have heB : e ∉ B := by
      rw [hAB, List.nodup_append] at hndL; exact (List.nodup_cons.1 hndL.2.1).1
    have hmemAB : ∀ t, t ∈ A ++ B ↔ s.IsFree t ∧ t / 256 = e / 256 ∧ t ≠ e := by
      intro t
      have := hL.mem t
      rw [hAB] at this
      simp only [List.mem_append, List.mem_cons] at this ⊢
      constructor
      · rintro (h | h)
        · exact ⟨(this.1 (Or.inl h)).1, (this.1 (Or.inl h)).2, fun e' => heA (e' ▸ h)⟩
        · exact ⟨(this.1 (Or.inr (Or.inr h))).1, (this.1 (Or.inr (Or.inr h))).2, fun e' => heB (e' ▸ h)⟩
      · rintro ⟨h1, h2, h3⟩
        rcases this.2 ⟨h1, h2⟩ with h | h | h
        · exact Or.inl h
        · exact absurd h h3
        · exact Or.inr h
    have hlenAB : (A ++ B).length + 1 = L.length := by rw [hAB]; simp; omega
    -- `e_head`
    generalize hs3 : (if (e : Int) = (s2.blk (e / 256)).eHead then
        s2.modBlk (e / 256) fun b => { b with eHead := -(s.node e).check } else s2) = s3
    have hs3node : ∀ t, s3.node t = s2.node t := fun t => by rw [← hs3]; split <;> rfl
    have hs3info : ∀ t, s3.info t = s2.info t := fun t => by rw [← hs3]; split <;> rfl
    have hs3rej : ∀ t, s3.rej t = s2.rej t := fun t => by rw [← hs3]; split <;> rfl
    have hs3frame : s2.Frame s3 := by rw [← hs3]; split; exact frame_modBlk _ _ _; exact Frame.refl _
    have hs3head : ∀ t, s3.head t = s2.head t := fun t => by rw [← hs3]; split <;> simp
    have hs2b : s.size / 256 ≤ s2.blocks.size := by rw [hs2frame.blocksSize]; exact hsh.blocks_le
    have hs3blk : ∀ k, s3.blk k = if k = e / 256 ∧ (e : Int) = (s.blk (e / 256)).eHead then
        { s1.blk (e / 256) with eHead := -(s.node e).check } else s1.blk k := by
      intro k; rw [← hs3]
      by_cases hh : (e : Int) = (s.blk (e / 256)).eHead
      · have : (e : Int) = (s2.blk (e / 256)).eHead := by rw [hs2blk, hk1]; exact hh
        rw [ite_eq_left this, blk_modBlk _ _ _ (by omega)]
        by_cases hk : k = e / 256
        · subst hk; simp [hh, hs2blk]
        · rw [ite_eq_right (Ne.symm hk), hs2blk]; simp [hk]
      · have : ¬ (e : Int) = (s2.blk (e / 256)).eHead := by rw [hs2blk, hk1]; exact hh
        rw [ite_eq_right this]; simp [hh, hs2blk]
    have hs3num : (s3.blk (e / 256)).num = (s.blk (e / 256)).num - 1 := by
      rw [hs3blk]; split <;> simp [hk1]
    have hs3trial : (s3.blk (e / 256)).trial = (s.blk (e / 256)).trial := by
      rw [hs3blk]; split <;> simp [hk1]
    have hs3other : ∀ k, k ≠ e / 256 → s3.blk k = s.blk k := by
      intro k hk; rw [hs3blk, ite_eq_right (fun h => hk h.1), hother1 k hk]
    have hs3ehead : ∀ h, (A ++ B).head? = some h → (s3.blk (e / 256)).eHead = h := by
      intro h hh
      have hhd := hL.head
      rw [hAB] at hhd
      cases A with
      | nil =>
        -- `e` was the head; the new head is its successor
        have he1 : (s.blk (e / 256)).eHead = e := hhd e rfl
        rw [hs3blk, ite_eq_left ⟨rfl, he1.symm⟩]
        simp only
        rw [hCe]
        have hl := (Linked.append_iff.1 (hAB ▸ hcyc).linked).2.1
        cases B with
        | nil => simp at hlen2 hAB; subst hAB; simp at hlen2
        | cons b B' =>
          have : s.fnext e = b := hl.1
          simp at hh; rw [this, hh]; simp
      | cons a A' =>
        have ha : (s.blk (e / 256)).eHead = a := hhd a rfl
        have hea : (e : Int) ≠ (s.blk (e / 256)).eHead := by
          rw [ha]; intro h'; apply heA; simp at h' ⊢; omega
        rw [hs3blk, ite_eq_right (fun h' => hea h'.2), hk1]
        simp at hh; rw [hh] at ha; exact ha
    have hlists3 : s3.ListsOK s.classify := hlists1.congr (hs3frame.size.trans (hs2frame.size.trans hsize1.symm))
      (fun k => by
        rw [hs3blk]; split
        · rename_i h; rw [h.1]
        · rfl)
      (fun k => by
        rw [hs3blk]; split
        · rename_i h; rw [h.1]
        · rfl)
      (fun t => by rw [hs3head, hs2head])
    have hnodes3 : ∀ t, (s3.node t) = if t = s.fprev e ∨ t = s.fnext e then s2.node t else s.node t := by
      intro t; rw [hs3node]
      split
      · rfl
      · rename_i h
        have h1 : t ≠ s.fprev e := fun e' => h (Or.inl e')
        have h2 : t ≠ s.fnext e := fun e' => h (Or.inr e')
        have := hs2check t; have := hs2base t
        rw [ite_eq_right h1] at *; rw [ite_eq_right h2] at *
        cases hn : s2.node t; cases hn' : s.node t; simp_all
    have huk : s.fprev e / 256 = e / 256 := ((hL.mem _).1 huL).2
    have hwk : s.fnext e / 256 = e / 256 := ((hL.mem _).1 hwL).2
    have hfinal : ∀ s', (∀ t, s'.node t = s3.node t) → (∀ t, s'.info t = s3.info t) →
        (∀ t, s'.rej t = s3.rej t) → s3.Frame s' →
        (∀ k, (s'.blk k).num = (s3.blk k).num ∧ (s'.blk k).trial = (s3.blk k).trial ∧
          (s'.blk k).eHead = (s3.blk k).eHead) →
        s'.ListsOK s'.classify → s.Unlinked s' e := by
      intro s' hn hi hr hf hb hl
      have hn2 : ∀ t, s'.node t = s2.node t := fun t => (hn t).trans (hs3node t)
      refine ⟨hs2frame.trans (hs3frame.trans hf), fun t => ?_, fun t ht => ?_, fun t => ?_, fun t => ?_,
        fun k hk => ?_, fun t ht => ?_, ⟨A ++ B, ?_, hmemAB, ?_, ?_, ?_⟩, ?_, ?_, hl⟩
      · rw [hn2, hs2check]
        split
        · rename_i h; subst h; exact Or.inr ⟨hec, huF.2.2⟩
        · exact Or.inl rfl
      · have h1 : t ≠ s.fprev e := fun e' => ht (e' ▸ huF)
        have h2 : t ≠ s.fnext e := fun e' => ht (e' ▸ hwF)
        rw [hn, hnodes3, ite_eq_right (fun h => h.elim h1 h2)]
      · rw [hi, hs3info, hs2info]
      · rw [hr, hs3rej, hs2rej]
      · rw [(hb k).1, (hb k).2.1, (hb k).2.2, hs3other k hk]; exact ⟨rfl, rfl, rfl⟩
      · have h1 : t ≠ s.fprev e := fun e' => ht (e' ▸ huk)
        have h2 : t ≠ s.fnext e := fun e' => ht (e' ▸ hwk)
        rw [hn, hnodes3, ite_eq_right (fun h => h.elim h1 h2)]
      · exact hcycAB.congr (fun u _ => by simp [fnext, hn2]) (fun v _ => by simp [fprev, hn2])
      · simp only [freeCount, (hb _).1, hs3num, hnum]
        split <;> omega
      · intro h hh; rw [(hb _).2.2]; exact hs3ehead h hh
      · intro t ht
        rw [hn2, hs2base]
        split
        · exact hnB
        · exact hL.base t (by rw [hAB]; simp at ht ⊢; rcases ht with h | h <;> simp [h])
      · rw [(hb _).2.1, hs3trial]
      · rw [(hb _).1, hs3num]
    have hsize3 : s3.size = s.size := hs3frame.size.trans hs2frame.size
    have hmt3 : s3.maxTrial = s.maxTrial := hs3frame.maxTrial.trans hs2frame.maxTrial
    split
    · -- the block drops to one free slot: Open → Closed
      rename_i hcond
      obtain ⟨hk0, hn1, htr⟩ := hcond
      have hcls : s.classify (e / 256) = .opened := by
        rw [hs3num] at hn1; rw [hs3trial, hmt3] at htr
        have h1 : (s.blk (e / 256)).num ≠ 0 := by omega
        have h2 : ¬ ((s.blk (e / 256)).num = 1 ∨ (s.blk (e / 256)).trial = s.maxTrial) := by
          rintro (h | h)
          · omega
          · exact htr h
        simp only [classify, h1, h2, ite_false]
      have htrs := transferBlock_spec hlists3 (idx := e / 256) (fr := .opened) (to := .closed)
        ⟨Nat.pos_of_ne_zero hk0, hsize3 ▸ hi, hcls⟩ (by decide) (by simp [hn1])
        (hsize3 ▸ hsh.sizeLo) (by rw [hsize3, hs3frame.blocksSize]; exact hs2b)
      simp only [head] at htrs
      obtain ⟨hlists', hfields', hnodes', hframe'⟩ := htrs
      refine hfinal _ (fun t => (hnodes' t).1) (fun t => (hnodes' t).2.1) (fun t => (hnodes' t).2.2) hframe'
        (fun k => ⟨(hfields' k).1, (hfields' k).2.1, (hfields' k).2.2.1⟩) ?_
      refine hlists'.congr_assign fun k hk _ => ?_
      simp only [reassign]
      split
      · rename_i hke
        subst hke
        have h0 := (hfields' (e / 256)).1
        simp only [classify, h0, hn1]
        simp
      · rename_i hne
        have := hfields' k
        rw [hs3other k hne] at this
        exact (classify_congr this.1 this.2.1 (hframe'.maxTrial.trans hmt3)).symm
    · rename_i hcond
      refine hfinal s3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Frame.refl _)
        (fun _ => ⟨rfl, rfl, rfl⟩) ?_
      refine hlists3.congr_assign fun k hk _ => ?_
      by_cases hke : k = e / 256
      · subst hke
        have hk0 : e / 256 ≠ 0 := by omega
        have hn' : (s.blk (e / 256)).num = L.length := by rw [hnum, ite_eq_right hk0]; simp
        have hns3 : (s3.blk (e / 256)).num = L.length - 1 := by rw [hs3num, hn']
        have hts3 : (s3.blk (e / 256)).trial = (s.blk (e / 256)).trial := hs3trial
        simp only [classify, hn', hns3, hts3, hmt3]
        by_cases hh : (L.length : Int) - 1 = 1
        · have htm : (s.blk (e / 256)).trial = s.maxTrial := by
            apply Decidable.byContradiction; intro hne
            exact hcond ⟨hk0, by rw [hns3]; exact hh, by rw [hts3, hmt3]; exact hne⟩
          have h2 : (L.length : Int) = 2 := by omega
          rw [h2]; simp [htm]
        · have h3 : (L.length : Int) ≠ 0 := by omega
          have h4 : (L.length : Int) ≠ 1 := by omega
          have h5 : (L.length : Int) - 1 ≠ 0 := by omega
          have hLne : L ≠ [] := List.ne_nil_of_mem heL
          simp [h4, h5, hh, hLne]
      · exact (classify_congr (hs3other k hke ▸ rfl) (hs3other k hke ▸ rfl) hmt3).symm

/-- A finer frame lemma: a free list depends on the sign of `check` in its block and on the nodes of
its own members. -/
theorem FreeOK.congr' {s s' : Cedar} {k : Nat} {L : List Nat} (h : s.FreeOK k L)
    (hsign : ∀ t, t / 256 = k → ((s'.node t).check < 0 ↔ (s.node t).check < 0))
    (hmem : ∀ t ∈ L, s'.node t = s.node t) (hnum : (s'.blk k).num = (s.blk k).num)
    (hhead : (s'.blk k).eHead = (s.blk k).eHead) (hsize : s'.size = s.size) : s'.FreeOK k L := by
  have hmemk : ∀ t ∈ L, t / 256 = k := fun t ht => ((h.mem t).1 ht).2
  refine ⟨h.cycle.congr (fun u hu => ?_) (fun v hv => ?_), fun t => ?_, ?_, ?_, ?_⟩
  · simp [fnext, hmem u hu]
  · simp [fprev, hmem v hv]
  · rw [h.mem t]
    simp only [IsFree, hsize]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨a, b, (hsign t d).2 c⟩, d⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨a, b, (hsign t d).1 c⟩, d⟩
  · simp only [freeCount, hnum]; exact h.count
  · intro x hx; rw [hhead]; exact h.head x hx
  · intro t ht; rw [hmem t ht]; exact h.base t ht

theorem classify_eq_of_blk {s s' : Cedar} (hb : ∀ k, s'.blk k = s.blk k) (hmt : s'.maxTrial = s.maxTrial) :
    s'.classify = s.classify := by
  funext k; simp [classify, hb, hmt]

/-- **`pop_e_node`** at a chosen free slot `e`, default layout. -/
theorem popAt_spec {s : Cedar} (ha : s.AllocOK) (hr : s.reduced = false) {e : Nat} (he : s.IsFree e)
    (base : Int) (label : Nat) {frm : Nat} (hfrm : ¬ s.IsFree frm) (hfrms : frm < s.size) :
    let s' := (s.unlinkAt e).occupyAt e base label frm
    s'.AllocOK ∧
    s'.node e = ⟨if label != 0 then -1 else 0, frm⟩ ∧
    (base < 0 → s'.node frm = { s.node frm with base := ixor e label }) ∧
    (∀ t, t ≠ e → (base < 0 → t ≠ frm) → ¬ s.IsFree t → s'.node t = s.node t) ∧
    (∀ t, s'.IsFree t ↔ s.IsFree t ∧ t ≠ e) ∧
    (∀ t, s'.info t = s.info t) ∧ (∀ t, s'.rej t = s.rej t) ∧ s.Frame s' ∧
    (∀ k, k ≠ e / 256 → (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).trial = (s.blk k).trial) := by
  intro s'
  have hU := unlinkAt_spec ha he
  generalize hs1 : s.unlinkAt e = s1 at hU
  have hsh := ha.shape
  have he' := he
  obtain ⟨he0, hes, hec⟩ := he'
  have hfe : frm ≠ e := fun h => hfrm (h ▸ he)
  have hr1 : s1.reduced = false := hU.frame.reduced.trans hr
  have hea : e < s1.array.size := by rw [hU.frame.arraySize]; exact hsh.lt_array hes
  have hfa : frm < s1.array.size := by rw [hU.frame.arraySize]; exact hsh.lt_array hfrms
  have hdef : s' = (if base < 0 then
      ((s1.setBase e (if label != 0 then -1 else 0)).setCheck e frm).setBase frm (ixor e label)
      else (s1.setBase e (if label != 0 then -1 else 0)).setCheck e frm) := by
    simp only [s', hs1, occupyAt, hr1, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
  generalize (if label != 0 then (-1 : Int) else 0) = v at hdef ⊢
  have hnode : ∀ t, s'.node t =
      if t = e then ⟨v, frm⟩
      else if base < 0 ∧ t = frm then { s1.node frm with base := ixor e label }
      else s1.node t := by
    intro t
    rw [hdef]
    by_cases hb : base < 0
    · rw [ite_eq_left hb]
      simp only [node_setBase, node_setCheck, setCheck_arraySize, setBase_arraySize, hea, hfa, and_true]
      by_cases h1 : t = e
      · subst h1; simp [hfe]
      · by_cases h2 : t = frm
        · subst h2; simp [h1, hb, Ne.symm h1]
        · simp [Ne.symm h1, Ne.symm h2, h1, h2]
    · rw [ite_eq_right hb]
      simp only [node_setBase, node_setCheck, setBase_arraySize, hea, and_true]
      by_cases h1 : t = e
      · subst h1; simp
      · simp [Ne.symm h1, h1, hb]
  have hframe : s1.Frame s' := by
    rw [hdef]; split
    · exact ((frame_setBase _ _ _).trans (frame_setCheck _ _ _)).trans (frame_setBase _ _ _)
    · exact (frame_setBase _ _ _).trans (frame_setCheck _ _ _)
  have hblk : ∀ k, s'.blk k = s1.blk k := fun k => by rw [hdef]; split <;> rfl
  have hhead : ∀ t, s'.head t = s1.head t := fun t => by rw [hdef]; split <;> simp
  have hinfo : ∀ t, s'.info t = s1.info t := fun t => by rw [hdef]; split <;> rfl
  have hrej : ∀ t, s'.rej t = s1.rej t := fun t => by rw [hdef]; split <;> rfl
  have hframe0 : s.Frame s' := hU.frame.trans hframe
  have hsize : s'.size = s.size := hframe0.size
  have hsign : ∀ t, t ≠ e → ((s'.node t).check < 0 ↔ (s.node t).check < 0) := by
    intro t h1
    rw [hnode, ite_eq_right h1]
    split
    · rename_i h; rw [h.2]; simp only; rw [hU.occupied frm hfrm]
    · rcases hU.checkSign t with h | h
      · rw [h]
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
  have hfree : ∀ t, s'.IsFree t ↔ s.IsFree t ∧ t ≠ e := by
    intro t
    by_cases h1 : t = e
    · subst h1
      simp only [IsFree, hnode]
      constructor
      · intro h; exact absurd h.2.2 (by simp)
      · intro h; exact absurd rfl h.2
    · simp only [IsFree, hsize, hsign t h1]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b, c⟩, h1⟩, fun ⟨⟨a, b, c⟩, _⟩ => ⟨a, b, c⟩⟩
  have hes' : e / 256 < s.size / 256 := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hsh.sizeMod) hes
  -- the allocator invariant
  have hshape : s'.Shape := by
    have f := hframe0
    exact ⟨f.arraySize.trans (hsh.arraySize.trans f.capacity.symm),
      f.ninfosSize.trans (hsh.ninfosSize.trans f.capacity.symm),
      f.blocksSize.trans (hsh.blocksSize.trans (by rw [f.capacity])), f.size ▸ hsh.sizeLo,
      f.size ▸ f.capacity ▸ hsh.sizeHi, f.size ▸ hsh.sizeMod, f.capacity ▸ hsh.capMod⟩
  have hfreeok : ∀ k < s'.size / 256, ∃ L, s'.FreeOK k L := by
    intro k hk
    rw [hsize] at hk
    by_cases hke : k = e / 256
    · subst hke
      obtain ⟨L', hc, hm, hcnt, hh, hb⟩ := hU.list
      have hnL : ∀ t ∈ L', s'.node t = s1.node t := by
        intro t ht
        have := (hm t).1 ht
        rw [hnode, ite_eq_right this.2.2]
        split
        · rename_i h; exact absurd (h.2 ▸ this.1) hfrm
        · rfl
      refine ⟨L', hc.congr (fun u hu => by simp [fnext, hnL u hu]) (fun v hv => by simp [fprev, hnL v hv]),
        fun t => ?_, ?_, ?_, fun t ht => by rw [hnL t ht]; exact hb t ht⟩
      · rw [hm t, hfree t]; exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
      · simp only [freeCount, hblk]; exact hcnt
      · intro x hx; rw [hblk]; exact hh x hx
    · obtain ⟨L, hL⟩ := ha.free k hk
      have hob := hU.otherBlk k hke
      have hL1 : s1.FreeOK k L :=
        hL.congr (fun t ht => hU.otherNode t (by omega)) hob.1 hob.2.2 hU.frame.size
      refine ⟨L, hL1.congr' (fun t ht => ?_) (fun t ht => ?_) (by rw [hblk]) (by rw [hblk]) hframe.size⟩
      · have hte : t ≠ e := by intro h; subst h; exact hke ht.symm
        rw [hsign t hte, hU.otherNode t (by omega)]
      · have hte : t ≠ e := fun h => hke (by subst h; exact ((hL1.mem _).1 ht).2.symm)
        rw [hnode, ite_eq_right hte]
        split
        · rename_i h
          exfalso; apply hfrm; rw [← h.2]
          obtain ⟨⟨a, b, c⟩, d⟩ := (hL1.mem t).1 ht
          refine ⟨a, hU.frame.size ▸ b, ?_⟩
          rw [hU.otherNode t (by omega)] at c; exact c
        · rfl
  have hlists : s'.ListsOK s'.classify := by
    have hcl : s'.classify = s1.classify := classify_eq_of_blk hblk hframe.maxTrial
    rw [hcl]
    exact hU.lists.congr hframe.size (fun k => by rw [hblk]) (fun k => by rw [hblk]) hhead
  have hnum : ∀ k < s'.size / 256, 0 ≤ (s'.blk k).num := by
    intro k hk
    rw [hsize] at hk
    rw [hblk]
    by_cases hke : k = e / 256
    · subst hke
      rw [hU.num]
      have := ha.num _ hk
      obtain ⟨L, hL⟩ := ha.free _ hk
      have heL : e ∈ L := (hL.mem e).2 ⟨he, rfl⟩
      have h1 := List.length_pos_of_mem heL
      have h2 := hL.count
      simp only [freeCount] at h2
      split at h2 <;> omega
    · rw [(hU.otherBlk k hke).1]; exact ha.num k hk
  have htrial : ∀ k < s'.size / 256, 0 ≤ (s'.blk k).trial ∧ (s'.blk k).trial ≤ s'.maxTrial := by
    intro k hk
    rw [hsize] at hk
    rw [hblk, hframe.maxTrial, hU.frame.maxTrial]
    by_cases hke : k = e / 256
    · subst hke; rw [hU.trial]; exact ha.trial _ hk
    · rw [(hU.otherBlk k hke).2.1]; exact ha.trial k hk
  have hinact : ∀ k, s'.size / 256 ≤ k → (s'.blk k).num = 256 ∧ (s'.blk k).trial = 0 := by
    intro k hk
    rw [hsize] at hk
    rw [hblk]
    have hne : k ≠ e / 256 := by omega
    rw [(hU.otherBlk k hne).1, (hU.otherBlk k hne).2.1]
    exact ha.inactive k hk
  have hinactN : ∀ t, s'.size ≤ t → s'.node t = default := by
    intro t ht
    rw [hsize] at ht
    rw [hnode, ite_eq_right (by omega)]
    split
    · rename_i h; omega
    · rw [hU.occupied t (fun hf => by have := hf.2.1; omega)]; exact ha.inactiveNode t ht
  have hroot : (s'.node 0).check = -1 := by
    rw [hnode, ite_eq_right (Ne.symm he0)]
    split
    · rename_i h
      simp only; rw [← h.2, hU.occupied 0 (fun hf => hf.1 rfl)]; exact ha.rootCheck
    · rw [hU.occupied 0 (fun hf => hf.1 rfl)]; exact ha.rootCheck
  have hmt : 0 < s'.maxTrial := by rw [hframe0.maxTrial]; exact ha.maxTrial
  refine ⟨⟨hshape, hfreeok, hlists, hnum, htrial, hmt, hinact, hinactN, hroot⟩, ?_, ?_, ?_, hfree,
    fun t => (hinfo t).trans (hU.info t), fun t => (hrej t).trans (hU.rej t), hframe0, ?_⟩
  · rw [hnode, ite_eq_left rfl]
  · intro hb
    rw [hnode, ite_eq_right hfe, ite_eq_left ⟨hb, rfl⟩, hU.occupied frm hfrm]
  · intro t h1 h2 h3
    rw [hnode, ite_eq_right h1]
    split
    · rename_i h; exact absurd h.2 (h2 h.1)
    · exact hU.occupied t h3
  · intro k hk
    rw [hblk]; exact ⟨(hU.otherBlk k hk).1, (hU.otherBlk k hk).2.1⟩

/-! ## `push_e_node` -/

/-- The main part of `push_e_node`, after `num` is incremented. -/
def pushMain (s1 : Cedar) (e : Nat) : Cedar :=
  let k := e / 256
  if (s1.blk k).num = 1 + (if k = 0 then 1 else 0) then
    let s := s1.modBlk k fun b => { b with eHead := e }
    let s := s.setNode e ⟨-(e : Int), -(e : Int)⟩
    if k ≠ 0 then s.transferBlock (k : Nat) .full .closed (s.headClosed == 0) else s
  else
    let prev := (s1.blk k).eHead
    let next := -(s1.node prev.toNat).check
    let s := s1.setNode e ⟨-prev, -next⟩
    let s := s.setCheck prev.toNat (-(e : Int))
    let s := s.setBase next.toNat (-(e : Int))
    let s :=
      if (s.blk k).num = 2 ∨ (s.blk k).trial = s.maxTrial then
        if k ≠ 0 then s.transferBlock (k : Nat) .closed .opened (s.headOpen == 0) else s
      else s
    s.modBlk k fun b => { b with trial := 0 }

/-- The end of `push_e_node`. -/
def pushTail (s2 : Cedar) (e : Nat) : Cedar :=
  let k := e / 256
  let s3 :=
    if (s2.blk k).reject < s2.rej (s2.blk k).num.toNat then
      s2.modBlk k fun b => { b with reject := s2.rej (s2.blk k).num.toNat }
    else s2
  s3.setInfo e default

/-- `push_e_node` on a natural-number slot, with its conditions as propositions. -/
def pushENode' (s : Cedar) (e : Nat) : Cedar :=
  pushTail (pushMain (s.modBlk (e / 256) fun b => { b with num := b.num + 1 }) e) e

theorem pushENode_eq (s : Cedar) (e : Nat) : s.pushENode e = s.pushENode' e := by
  have hi_int : ((e : Int) / 256) = ((e / 256 : Nat) : Int) := ediv256_natCast e
  have hci : (((e / 256 : Nat) : Int) == 0) = decide (e / 256 = 0) := by
    by_cases h : e / 256 = 0 <;> simp [h] <;> omega
  simp only [pushENode, pushENode', pushMain, pushTail, Int.toNat_natCast, hi_int, hci, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true, Int.natCast_eq_zero]

/-- The end of `push_e_node` (the reject relaxation and clearing the node info) does not touch the
allocator invariant. -/
theorem pushTail_spec' {s2 : Cedar} (h : s2.AllocOK) (k e : Nat) (hk : k < s2.blocks.size) :
    let s3 := if (s2.blk k).reject < s2.rej (s2.blk k).num.toNat then
      s2.modBlk k fun b => { b with reject := s2.rej (s2.blk k).num.toNat } else s2
    let s4 := s3.setInfo e default
    s4.AllocOK ∧ (∀ t, s4.node t = s2.node t) ∧ (e < s2.ninfos.size → s4.info e = default) ∧
      (∀ t, t ≠ e → s4.info t = s2.info t) ∧ (∀ t, s4.rej t = s2.rej t) ∧ s2.Frame s4 ∧
      (∀ k', (s4.blk k').num = (s2.blk k').num ∧ (s4.blk k').trial = (s2.blk k').trial ∧
        (s4.blk k').eHead = (s2.blk k').eHead) := by
  intro s3 s4
  have hb : ∀ k', (s4.blk k').num = (s2.blk k').num ∧ (s4.blk k').trial = (s2.blk k').trial ∧
      (s4.blk k').eHead = (s2.blk k').eHead ∧ (s4.blk k').next = (s2.blk k').next ∧
      (s4.blk k').prev = (s2.blk k').prev := by
    intro k'
    simp only [s4, s3, blk_setInfo]
    split
    · rw [blk_modBlk _ _ _ hk]; split <;> simp_all
    · simp
  have hn : ∀ t, s4.node t = s2.node t := fun t => by simp only [s4, s3]; split <;> rfl
  have hf : s2.Frame s4 := by
    simp only [s4, s3]; split
    · exact (frame_modBlk _ _ _).trans (frame_setInfo _ _ _)
    · exact frame_setInfo _ _ _
  have hh : ∀ t, s4.head t = s2.head t := fun t => by
    simp only [s4, s3]; split <;> cases t <;> rfl
  have hcl : s4.classify = s2.classify := by
    funext k'; simp [classify, (hb k').1, (hb k').2.1, hf.maxTrial]
  refine ⟨⟨?_, fun k' hk' => ?_, ?_, fun k' hk' => ?_, fun k' hk' => ?_, by rw [hf.maxTrial]; exact h.maxTrial,
    fun k' hk' => ?_, fun t ht => ?_, by rw [hn]; exact h.rootCheck⟩, hn, ?_, ?_, ?_, hf, fun k' => ⟨(hb k').1, (hb k').2.1, (hb k').2.2.1⟩⟩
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
  · intro he
    have : e < s3.ninfos.size := by simp only [s3]; split <;> exact he
    simp [s4, this]
  · intro t ht
    simp only [s4, info_setInfo, ite_eq_right (fun h' : e = t ∧ _ => ht h'.1.symm)]
    simp only [s3]; split <;> rfl
  · intro t; simp only [s4, s3]; split <;> rfl

/-- **`push_e_node`** frees the occupied slot `e`. In particular a block whose free list is empty
(including block 0 when every root label is in use, the case fixed in 0.6.1) gets the singleton
list `[e]`; it never follows a stale `e_head`. -/
theorem pushTail_spec {s2 : Cedar} (h : s2.AllocOK) (e : Nat) (hk : e / 256 < s2.blocks.size) :
    (s2.pushTail e).AllocOK ∧ (∀ t, (s2.pushTail e).node t = s2.node t) ∧
      (e < s2.ninfos.size → (s2.pushTail e).info e = default) ∧
      (∀ t, t ≠ e → (s2.pushTail e).info t = s2.info t) ∧ (∀ t, (s2.pushTail e).rej t = s2.rej t) ∧
      s2.Frame (s2.pushTail e) ∧
      (∀ k', ((s2.pushTail e).blk k').num = (s2.blk k').num ∧ ((s2.pushTail e).blk k').trial = (s2.blk k').trial ∧
        ((s2.pushTail e).blk k').eHead = (s2.blk k').eHead) :=
  pushTail_spec' h (e / 256) e hk

theorem pushMain_spec {s : Cedar} (ha : s.AllocOK) {e : Nat} (he0 : e ≠ 0) (hes : e < s.size)
    (hocc : 0 ≤ (s.node e).check) :
    let s2 := pushMain (s.modBlk (e / 256) fun b => { b with num := b.num + 1 }) e
    s2.AllocOK ∧ (∀ t, s2.IsFree t ↔ s.IsFree t ∨ t = e) ∧
      (∀ t, t ≠ e → ¬ s.IsFree t → s2.node t = s.node t) ∧ (∀ t, s2.info t = s.info t) ∧
      (∀ t, s2.rej t = s.rej t) ∧ s.Frame s2 ∧
      (∀ k, k ≠ e / 256 → (s2.blk k).num = (s.blk k).num ∧ (s2.blk k).trial = (s.blk k).trial) := by
  dsimp only
  have hsh := ha.shape
  have hi : e / 256 < s.size / 256 := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hsh.sizeMod) hes
  have hib : e / 256 < s.blocks.size := hsh.blk_lt hes
  have hea : e < s.array.size := hsh.lt_array hes
  obtain ⟨L, hL⟩ := ha.free (e / 256) hi
  have heL : e ∉ L := fun h => by have := ((hL.mem e).1 h).1.2.2; omega
  have hcount := hL.count
  have hnum : (s.blk (e / 256)).num = L.length + (if e / 256 = 0 then 1 else 0) := by
    simp only [freeCount] at hcount
    by_cases h : e / 256 = 0 <;> simp only [h, ↓reduceIte] at hcount ⊢ <;> omega
  have hnotfree : ¬ s.IsFree e := fun h => by have := h.2.2; omega
  unfold pushMain
  dsimp only
  generalize hs1 : (s.modBlk (e / 256) fun b => { b with num := b.num + 1 }) = s1
  have hs1node : ∀ t, s1.node t = s.node t := fun t => by rw [← hs1]; rfl
  have hs1info : ∀ t, s1.info t = s.info t := fun t => by rw [← hs1]; rfl
  have hs1rej : ∀ t, s1.rej t = s.rej t := fun t => by rw [← hs1]; rfl
  have hs1blk : ∀ k, s1.blk k = if e / 256 = k then { s.blk (e / 256) with num := (s.blk (e / 256)).num + 1 }
      else s.blk k := fun k => by rw [← hs1]; exact blk_modBlk _ _ _ hib
  have hs1frame : s.Frame s1 := hs1 ▸ frame_modBlk _ _ _
  have hother1 : ∀ k, k ≠ e / 256 → s1.blk k = s.blk k := fun k hk => by rw [hs1blk, ite_eq_right (Ne.symm hk)]
  have hk1 : s1.blk (e / 256) = { s.blk (e / 256) with num := (s.blk (e / 256)).num + 1 } := by
    rw [hs1blk, ite_eq_left rfl]
  have hlists1 : s1.ListsOK s.classify := ha.lists.congr (hs1 ▸ rfl)
    (fun k => by rw [hs1blk]; split <;> simp_all) (fun k => by rw [hs1blk]; split <;> simp_all)
    (fun t => by rw [← hs1]; simp)
  have hsize1 : s1.size = s.size := hs1frame.size
  have hmt1 : s1.maxTrial = s.maxTrial := hs1frame.maxTrial
  have hbs1 : s1.size / 256 ≤ s1.blocks.size := by rw [hsize1, hs1frame.blocksSize]; exact hsh.blocks_le
  have hea1 : e < s1.array.size := by rw [hs1frame.arraySize]; exact hea
  have hshape_of : ∀ s', s.Frame s' → s'.Shape := fun s' f =>
    ⟨f.arraySize.trans (hsh.arraySize.trans f.capacity.symm),
      f.ninfosSize.trans (hsh.ninfosSize.trans f.capacity.symm),
      f.blocksSize.trans (hsh.blocksSize.trans (by rw [f.capacity])), f.size ▸ hsh.sizeLo,
      f.size ▸ f.capacity ▸ hsh.sizeHi, f.size ▸ hsh.sizeMod, f.capacity ▸ hsh.capMod⟩
  -- facts shared by both cases, stated for any final state `s2`
  have hfinish : ∀ (s2 : Cedar) (M : List Nat), s.Frame s2 →
      (∀ t, t / 256 ≠ e / 256 → s2.node t = s.node t) →
      (∀ k, k ≠ e / 256 → (s2.blk k).num = (s.blk k).num ∧ (s2.blk k).trial = (s.blk k).trial ∧
        (s2.blk k).eHead = (s.blk k).eHead) →
      s2.FreeOK (e / 256) M → (∀ t, t ∈ M ↔ t ∈ L ∨ t = e) →
      (∀ t, t ≠ e → ¬ s.IsFree t → s2.node t = s.node t) →
      (∀ t, (s2.node t).check < 0 ↔ (s.node t).check < 0 ∨ t = e) →
      0 ≤ (s2.blk (e / 256)).trial → (s2.blk (e / 256)).trial ≤ s2.maxTrial →
      s2.ListsOK s2.classify →
      (∀ t, s2.info t = s.info t) → (∀ t, s2.rej t = s.rej t) →
      s2.AllocOK ∧ (∀ t, s2.IsFree t ↔ s.IsFree t ∨ t = e) ∧
        (∀ t, t ≠ e → ¬ s.IsFree t → s2.node t = s.node t) ∧ (∀ t, s2.info t = s.info t) ∧
        (∀ t, s2.rej t = s.rej t) ∧ s.Frame s2 ∧
        (∀ k, k ≠ e / 256 → (s2.blk k).num = (s.blk k).num ∧ (s2.blk k).trial = (s.blk k).trial) := by
    intro s2 M hf hon hob hM hMm hocc' hsgn ht0 ht1 hl hinf hrj
    have hsz : s2.size = s.size := hf.size
    have hfree2 : ∀ t, s2.IsFree t ↔ s.IsFree t ∨ t = e := by
      intro t
      simp only [IsFree, hsz, hsgn t]
      constructor
      · rintro ⟨a, b, c | c⟩
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr c
      · rintro (⟨a, b, c⟩ | rfl)
        · exact ⟨a, b, Or.inl c⟩
        · exact ⟨he0, hes, Or.inr rfl⟩
    refine ⟨⟨hshape_of s2 hf, fun k hk => ?_, hl, fun k hk => ?_, fun k hk => ?_,
      by rw [hf.maxTrial]; exact ha.maxTrial, fun k hk => ?_, fun t ht => ?_, ?_⟩, hfree2, hocc', hinf, hrj, hf,
      fun k hk => ⟨(hob k hk).1, (hob k hk).2.1⟩⟩
    · rw [hsz] at hk
      by_cases hke : k = e / 256
      · subst hke; exact ⟨M, hM⟩
      · obtain ⟨L', hL'⟩ := ha.free k hk
        exact ⟨L', hL'.congr (fun t ht => hon t (by omega)) (hob k hke).1 (hob k hke).2.2 hsz⟩
    · rw [hsz] at hk
      by_cases hke : k = e / 256
      · subst hke
        have := hM.count
        simp only [freeCount] at this
        split at this <;> omega
      · rw [(hob k hke).1]; exact ha.num k hk
    · rw [hsz] at hk
      by_cases hke : k = e / 256
      · subst hke; exact ⟨ht0, ht1⟩
      · rw [(hob k hke).2.1, hf.maxTrial]; exact ha.trial k hk
    · rw [hsz] at hk
      have hne : k ≠ e / 256 := by omega
      rw [(hob k hne).1, (hob k hne).2.1]; exact ha.inactive k hk
    · rw [hsz] at ht
      rw [hocc' t (by omega) (fun h => by have := h.2.1; omega)]; exact ha.inactiveNode t ht
    · rw [hocc' 0 (Ne.symm he0) (fun h => h.1 rfl)]; exact ha.rootCheck
  by_cases hA : (s1.blk (e / 256)).num = 1 + (if e / 256 = 0 then 1 else 0)
  · -- the block had no free slot: start the singleton list `[e]`
    rw [ite_eq_left hA]
    have hL0 : L = [] := by
      rw [hk1] at hA; simp only at hA
      have : L.length = 0 := by rw [hnum] at hA; omega
      exact List.eq_nil_of_length_eq_zero this
    have hnone : ∀ t, s.IsFree t → t / 256 = e / 256 → False := fun t ht hk => by
      have := (hL.mem t).2 ⟨ht, hk⟩; rw [hL0] at this; simp at this
    generalize hs1b : (s1.modBlk (e / 256) fun b => { b with eHead := e }).setNode e ⟨-(e : Int), -(e : Int)⟩ = s1b
    have hnode1b : ∀ t, s1b.node t = if t = e then ⟨-(e : Int), -(e : Int)⟩ else s.node t := by
      intro t; rw [← hs1b]; simp only [node_setNode, modBlk_arraySize, hea1, and_true, node_modBlk, hs1node]
      by_cases h : t = e
      · subst h; simp
      · simp [h, Ne.symm h]
    have hblk1b : ∀ k, s1b.blk k = if e / 256 = k then { s.blk (e / 256) with num := (s.blk (e / 256)).num + 1, eHead := e }
        else s.blk k := by
      intro k; rw [← hs1b]; simp only [blk_setNode]; rw [blk_modBlk _ _ _ (by rw [hs1frame.blocksSize]; exact hib)]
      split
      · rename_i h; subst h; rw [hk1]
      · rename_i h; rw [hs1blk, ite_eq_right h]
    have hframe1b : s.Frame s1b := hs1b ▸ (hs1frame.trans (frame_modBlk _ _ _)).trans (frame_setNode _ _ _)
    have hinfo1b : ∀ t, s1b.info t = s.info t := fun t => by rw [← hs1b]; exact hs1info t
    have hrej1b : ∀ t, s1b.rej t = s.rej t := fun t => by rw [← hs1b]; exact hs1rej t
    have hhead1b : ∀ t, s1b.head t = s.head t := fun t => by rw [← hs1b, ← hs1]; cases t <;> rfl
    have hlinks1b : ∀ k, (s1b.blk k).next = (s.blk k).next ∧ (s1b.blk k).prev = (s.blk k).prev := by
      intro k; rw [hblk1b]; split
      · rename_i h; subst h; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have hlists1b : s1b.ListsOK s.classify := ha.lists.congr hframe1b.size
      (fun k => (hlinks1b k).1) (fun k => (hlinks1b k).2) hhead1b
    have hnum1b : (s1b.blk (e / 256)).num = (s.blk (e / 256)).num + 1 := by rw [hblk1b, ite_eq_left rfl]
    have htrial1b : (s1b.blk (e / 256)).trial = (s.blk (e / 256)).trial := by rw [hblk1b, ite_eq_left rfl]
    have hfree1b : s1b.FreeOK (e / 256) [e] := by
      refine ⟨IsCycle.single.2 ⟨by simp [fnext, hnode1b], by simp [fprev, hnode1b]⟩, fun t => ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_singleton, IsFree, hframe1b.size, hnode1b]
        constructor
        · rintro rfl; simp only [↓reduceIte]; exact ⟨⟨he0, hes, by omega⟩, trivial⟩
        · rintro ⟨⟨a, b, c⟩, d⟩
          by_cases h : t = e
          · exact h
          · rw [ite_eq_right h] at c; exact (hnone t ⟨a, b, c⟩ d).elim
      · simp only [freeCount, hnum1b, hnum, hL0, List.length_nil, List.length_singleton]; split <;> simp
      · intro x hx; simp at hx; subst hx; rw [hblk1b, ite_eq_left rfl]
      · intro t ht; simp at ht; subst ht; rw [hnode1b, ite_eq_left rfl]; simp only; omega
    have hocc1b : ∀ t, t ≠ e → ¬ s.IsFree t → s1b.node t = s.node t := fun t h _ => by rw [hnode1b, ite_eq_right h]
    have hsgn1b : ∀ t, (s1b.node t).check < 0 ↔ (s.node t).check < 0 ∨ t = e := by
      intro t; rw [hnode1b]; split
      · rename_i h; rw [h]; simp only [or_true, iff_true]; omega
      · rename_i h; simp [h]
    have hon1b : ∀ t, t / 256 ≠ e / 256 → s1b.node t = s.node t := fun t h => by
      rw [hnode1b, ite_eq_right (by intro h'; subst h'; exact h rfl)]
    have hob1b : ∀ k, k ≠ e / 256 → s1b.blk k = s.blk k := fun k hk => by rw [hblk1b, ite_eq_right (Ne.symm hk)]
    have hMm : ∀ t, t ∈ [e] ↔ t ∈ L ∨ t = e := fun t => by rw [hL0]; simp
    by_cases hk0 : e / 256 ≠ 0
    · rw [ite_eq_left hk0]
      have hk0' : ¬ e < 256 := by omega
      have hcls : s.classify (e / 256) = .full := by
        simp only [classify, hnum, hL0, List.length_nil]; simp [hk0']
      have htr := transferBlock_spec hlists1b (idx := e / 256) (fr := .full) (to := .closed)
        ⟨Nat.pos_of_ne_zero hk0, by rw [hframe1b.size]; exact hi, hcls⟩ (by decide)
        (by rw [hnum1b, hnum, hL0]; simp [hk0'])
        (by rw [hframe1b.size]; exact hsh.sizeLo) (by rw [hframe1b.size, hframe1b.blocksSize]; exact hsh.blocks_le)
      simp only [head] at htr
      obtain ⟨hl', hf', hn', hfr'⟩ := htr
      refine hfinish _ [e] (hframe1b.trans hfr') (fun t ht => by rw [(hn' t).1, hon1b t ht])
        (fun k hk => by rw [(hf' k).1, (hf' k).2.1, (hf' k).2.2.1, hob1b k hk]; exact ⟨rfl, rfl, rfl⟩)
        (hfree1b.congr (fun t _ => (hn' t).1) (hf' _).1 (hf' _).2.2.1 hfr'.size) hMm
        (fun t h1 h2 => by rw [(hn' t).1, hocc1b t h1 h2])
        (fun t => by rw [(hn' t).1, hsgn1b t])
        (by rw [(hf' _).2.1, htrial1b]; exact (ha.trial _ hi).1)
        (by rw [(hf' _).2.1, htrial1b, hfr'.maxTrial, hframe1b.maxTrial]; exact (ha.trial _ hi).2)
        (hl'.congr_assign fun k hk _ => ?_)
        (fun t => by rw [(hn' t).2.1, hinfo1b]) (fun t => by rw [(hn' t).2.2, hrej1b])
      simp only [reassign]
      split
      · rename_i hke; subst hke
        have h0 := (hf' (e / 256)).1
        simp only [classify, h0, hnum1b, hnum, hL0, List.length_nil]
        simp [hk0']
      · rename_i hne
        have := hf' k
        rw [hob1b k hne] at this
        exact (classify_congr this.1 this.2.1 (hfr'.maxTrial.trans hframe1b.maxTrial)).symm
    · rw [ite_eq_right hk0]
      have hk0' : e / 256 = 0 := by simpa using hk0
      refine hfinish s1b [e] hframe1b hon1b
        (fun k hk => by rw [hob1b k hk]; exact ⟨rfl, rfl, rfl⟩) hfree1b hMm hocc1b hsgn1b
        (by rw [htrial1b]; exact (ha.trial _ hi).1)
        (by rw [htrial1b, hframe1b.maxTrial]; exact (ha.trial _ hi).2)
        (hlists1b.congr_assign fun k hk _ => ?_) hinfo1b hrej1b
      have hne : k ≠ e / 256 := by omega
      exact (classify_congr (by rw [hob1b k hne]) (by rw [hob1b k hne]) hframe1b.maxTrial).symm
  · -- insert `e` after the head of a nonempty free list
    rw [ite_eq_right hA]
    have hLne : L ≠ [] := by
      intro h; apply hA; rw [hk1]; simp only; rw [hnum, h]; simp; split <;> omega
    obtain ⟨h, M, hLhM⟩ : ∃ h M, L = h :: M := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons a M => exact ⟨a, M, rfl⟩
    have hhL : h ∈ L := by rw [hLhM]; simp
    have hhd : (s.blk (e / 256)).eHead = h := hL.head h (by rw [hLhM]; rfl)
    have hh1 : (s1.blk (e / 256)).eHead = h := by rw [hk1]; exact hhd
    have hhF := ((hL.mem h).1 hhL).1
    have hhk := ((hL.mem h).1 hhL).2
    have hnL : s.fnext h ∈ L := hL.cycle.next_mem hhL
    have hnF := ((hL.mem _).1 hnL).1
    have hnk := ((hL.mem _).1 hnL).2
    have hcn : (s1.node h).check = -((s.fnext h : Nat) : Int) := by
      rw [hs1node]; have := hhF.2.2; simp only [fnext]; omega
    rw [hh1]
    simp only [Int.toNat_natCast, hcn, Int.neg_neg]
    have heh : e ≠ h := fun h' => hnotfree (h' ▸ hhF)
    have hen : e ≠ s.fnext h := fun h' => hnotfree (h' ▸ hnF)
    have hha : h < s1.array.size := by rw [hs1frame.arraySize]; exact hsh.lt_array hhF.2.1
    have hna : s.fnext h < s1.array.size := by rw [hs1frame.arraySize]; exact hsh.lt_array hnF.2.1
    generalize hs1e : ((s1.setNode e { base := -↑h, check := -↑(s.fnext h) }).setCheck h (-↑e)).setBase
      (s.fnext h) (-↑e) = s1e
    have hchk : ∀ t, (s1e.node t).check = if t = h then -(e : Int) else if t = e then -((s.fnext h : Nat) : Int)
        else (s.node t).check := by
      intro t; rw [← hs1e]
      simp only [node_setBase, node_setCheck, node_setNode, setCheck_arraySize, setNode_arraySize, hea1, hha,
        hna, and_true, hs1node]
      grind
    have hbas : ∀ t, (s1e.node t).base = if t = s.fnext h then -(e : Int) else if t = e then -(h : Int)
        else (s.node t).base := by
      intro t; rw [← hs1e]
      simp only [node_setBase, node_setCheck, node_setNode, setCheck_arraySize, setNode_arraySize, hea1, hha,
        hna, and_true, hs1node]
      grind
    have hblk1e : ∀ k, s1e.blk k = s1.blk k := fun k => by rw [← hs1e]; rfl
    have hinfo1e : ∀ t, s1e.info t = s.info t := fun t => by rw [← hs1e]; exact hs1info t
    have hrej1e : ∀ t, s1e.rej t = s.rej t := fun t => by rw [← hs1e]; exact hs1rej t
    have hhead1e : ∀ t, s1e.head t = s.head t := fun t => by rw [← hs1e, ← hs1]; cases t <;> rfl
    have hframe1e : s.Frame s1e := hs1e ▸ ((hs1frame.trans (frame_setNode _ _ _)).trans (frame_setCheck _ _ _)).trans
      (frame_setBase _ _ _)
    have hlists1e : s1e.ListsOK s.classify :=
      hlists1.congr (by rw [hframe1e.size, hsize1]) (fun k => by rw [hblk1e]) (fun k => by rw [hblk1e])
        (fun t => by rw [hhead1e, ← hs1]; cases t <;> rfl)
    have hfn : ∀ t, s1e.fnext t = if t = h then e else if t = e then s.fnext h else s.fnext t := by
      intro t; show (-(s1e.node t).check).toNat = _; rw [hchk]; split
      · simp
      · split
        · simp
        · rfl
    have hfp : ∀ t, s1e.fprev t = if t = s.fnext h then e else if t = e then h else s.fprev t := by
      intro t; show (-(s1e.node t).base).toNat = _; rw [hbas]; split
      · simp
      · split
        · simp
        · rfl
    have hcyc' : IsCycle s1e.fnext s1e.fprev (h :: e :: M) :=
      (hLhM ▸ hL.cycle).insertAfterHead (by rw [← hLhM]; exact heL)
        (fun u _ => by rw [hfn])
        (fun v _ => by
          rw [hfp]
          by_cases h1 : v = e
          · rw [h1]; simp [hen]
          · by_cases h2 : v = s.fnext h
            · rw [h2]; simp [Ne.symm hen]
            · simp [h1, h2])
    have hMm : ∀ t, t ∈ h :: e :: M ↔ t ∈ L ∨ t = e := by
      intro t; rw [hLhM]; simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)
    have hsgn1e : ∀ t, (s1e.node t).check < 0 ↔ (s.node t).check < 0 ∨ t = e := by
      intro t; rw [hchk]
      by_cases h1 : t = h
      · rw [ite_eq_left h1]; exact iff_of_true (by omega) (Or.inl (h1 ▸ hhF.2.2))
      · rw [ite_eq_right h1]
        by_cases h2 : t = e
        · rw [ite_eq_left h2]; have := hnF.1; exact iff_of_true (by omega) (Or.inr h2)
        · rw [ite_eq_right h2]; simp [h2]
    have hocc1e : ∀ t, t ≠ e → ¬ s.IsFree t → s1e.node t = s.node t := by
      intro t h1 h2
      have hth : t ≠ h := fun e' => h2 (e' ▸ hhF)
      have htn : t ≠ s.fnext h := fun e' => h2 (e' ▸ hnF)
      have c := hchk t; have b := hbas t
      rw [ite_eq_right hth, ite_eq_right h1] at c; rw [ite_eq_right htn, ite_eq_right h1] at b
      cases hx : s1e.node t; cases hy : s.node t; simp_all
    have hon1e : ∀ t, t / 256 ≠ e / 256 → s1e.node t = s.node t := by
      intro t ht
      have hth : t ≠ h := fun e' => ht (e' ▸ hhk)
      have htn : t ≠ s.fnext h := fun e' => ht (e' ▸ hnk)
      have hte : t ≠ e := fun e' => ht (e' ▸ rfl)
      have c := hchk t; have b := hbas t
      rw [ite_eq_right hth, ite_eq_right hte] at c; rw [ite_eq_right htn, ite_eq_right hte] at b
      cases hx : s1e.node t; cases hy : s.node t; simp_all
    have hnum1e : (s1e.blk (e / 256)).num = (s.blk (e / 256)).num + 1 := by rw [hblk1e, hk1]
    have htrial1e : (s1e.blk (e / 256)).trial = (s.blk (e / 256)).trial := by rw [hblk1e, hk1]
    have hob1e : ∀ k, k ≠ e / 256 → s1e.blk k = s.blk k := fun k hk => by rw [hblk1e, hother1 k hk]
    have hmt1e : s1e.maxTrial = s.maxTrial := hframe1e.maxTrial
    -- the free list after the final `trial` reset, for any intermediate block-list state `X`
    have hfinB : ∀ X, s1e.Frame X → (∀ t, X.node t = s1e.node t) → (∀ t, X.info t = s1e.info t) →
        (∀ t, X.rej t = s1e.rej t) →
        (∀ k, (X.blk k).num = (s1e.blk k).num ∧ (X.blk k).trial = (s1e.blk k).trial ∧
          (X.blk k).eHead = (s1e.blk k).eHead) →
        X.ListsOK (fun k => if k = e / 256 then .opened else s.classify k) →
        let s2 := X.modBlk (e / 256) fun b => { b with trial := 0 }
        s2.AllocOK ∧ (∀ t, s2.IsFree t ↔ s.IsFree t ∨ t = e) ∧
          (∀ t, t ≠ e → ¬ s.IsFree t → s2.node t = s.node t) ∧ (∀ t, s2.info t = s.info t) ∧
          (∀ t, s2.rej t = s.rej t) ∧ s.Frame s2 ∧
          (∀ k, k ≠ e / 256 → (s2.blk k).num = (s.blk k).num ∧ (s2.blk k).trial = (s.blk k).trial) := by
      intro X hXf hXn hXi hXr hXb hXl s2
      have hXbs : e / 256 < X.blocks.size := by rw [hXf.blocksSize, hframe1e.blocksSize]; exact hib
      have hb2 : ∀ k, s2.blk k = if e / 256 = k then { X.blk (e / 256) with trial := 0 } else X.blk k :=
        fun k => blk_modBlk _ _ _ hXbs
      have hn2 : ∀ t, s2.node t = s1e.node t := fun t => hXn t
      have hf2 : s.Frame s2 := (hframe1e.trans hXf).trans (frame_modBlk _ _ _)
      have hfree2 : s2.FreeOK (e / 256) (h :: e :: M) := by
        refine ⟨hcyc'.congr (fun u _ => by simp [fnext, hn2]) (fun v _ => by simp [fprev, hn2]),
          fun t => ?_, ?_, ?_, ?_⟩
        · rw [hMm t]
          simp only [IsFree, hf2.size, hn2, hsgn1e]
          constructor
          · rintro (ht | rfl)
            · obtain ⟨⟨a, b, c⟩, d⟩ := (hL.mem t).1 ht; exact ⟨⟨a, b, Or.inl c⟩, d⟩
            · exact ⟨⟨he0, hes, Or.inr rfl⟩, rfl⟩
          · rintro ⟨⟨a, b, c | c⟩, d⟩
            · exact Or.inl ((hL.mem t).2 ⟨⟨a, b, c⟩, d⟩)
            · exact Or.inr c
        · have h1 : (s2.blk (e / 256)).num = (s.blk (e / 256)).num + 1 := by
            rw [hb2, ite_eq_left rfl]; simp only; rw [(hXb _).1, hnum1e]
          show (((h :: e :: M).length : Nat) : Int) = (s2.blk (e / 256)).num - (if e / 256 = 0 then 1 else 0)
          rw [h1, hnum, hLhM]; simp only [List.length_cons]; split <;> omega
        · intro x hx; simp at hx; subst hx; rw [hb2, ite_eq_left rfl]; simp only; rw [(hXb _).2.2, hblk1e, hk1]
          exact hhd
        · intro t ht
          rw [hn2, hbas]
          by_cases h1 : t = s.fnext h
          · rw [ite_eq_left h1]; omega
          · rw [ite_eq_right h1]
            by_cases h2 : t = e
            · rw [ite_eq_left h2]; have := hhF.1; omega
            · rw [ite_eq_right h2]
              exact hL.base t (by rw [hLhM]; simp at ht ⊢; rcases ht with h3 | h3 | h3 <;> simp_all)
      have hob2 : ∀ k, k ≠ e / 256 → (s2.blk k).num = (s.blk k).num ∧ (s2.blk k).trial = (s.blk k).trial ∧
          (s2.blk k).eHead = (s.blk k).eHead := by
        intro k hk
        rw [hb2, ite_eq_right (Ne.symm hk), (hXb k).1, (hXb k).2.1, (hXb k).2.2, hob1e k hk]
        exact ⟨rfl, rfl, rfl⟩
      have ht0 : 0 ≤ (s2.blk (e / 256)).trial := by rw [hb2, ite_eq_left rfl]; simp
      have ht1 : (s2.blk (e / 256)).trial ≤ s2.maxTrial := by
        rw [hb2, ite_eq_left rfl]; simp only; rw [hf2.maxTrial]; exact Int.le_of_lt ha.maxTrial
      have hinf2 : ∀ t, s2.info t = s.info t := fun t => by
        show X.info t = s.info t; rw [hXi t, hinfo1e]
      have hrej2 : ∀ t, s2.rej t = s.rej t := fun t => by
        show X.rej t = s.rej t; rw [hXr t, hrej1e]
      refine hfinish s2 (h :: e :: M) hf2 (fun t ht => by rw [hn2, hon1e t ht]) hob2 hfree2 hMm
        (fun t h1 h2 => by rw [hn2, hocc1e t h1 h2]) (fun t => by rw [hn2, hsgn1e]) ht0 ht1 ?_ hinf2 hrej2
      -- the block lists: block `e / 256` is now Open
      have hl2 : s2.ListsOK (fun k => if k = e / 256 then .opened else s.classify k) :=
        hXl.congr (frame_modBlk _ _ _).size
          (fun k => by rw [hb2]; split <;> simp_all) (fun k => by rw [hb2]; split <;> simp_all)
          (fun t => by simp [s2])
      refine hl2.congr_assign fun k hk _ => ?_
      by_cases hke : k = e / 256
      · subst hke
        rw [ite_eq_left rfl]
        have hk0 : e / 256 ≠ 0 := by omega
        have hn2 : (s2.blk (e / 256)).num = (L.length : Int) + 1 := by
          rw [hb2, ite_eq_left rfl]; simp only; rw [(hXb _).1, hnum1e, hnum, ite_eq_right hk0]; simp
        have ht2 : (s2.blk (e / 256)).trial = 0 := by rw [hb2, ite_eq_left rfl]
        have hlen : 1 ≤ L.length := by rw [hLhM]; simp
        have hmt := ha.maxTrial
        have hmt2 : s2.maxTrial = s.maxTrial := hf2.maxTrial
        simp only [classify, hn2, ht2, hmt2]
        rw [ite_eq_right (by omega), ite_eq_right (by intro h'; rcases h' with h' | h' <;> omega)]
      · rw [ite_eq_right hke]
        rw [classify_congr (s := s2) (s' := s) (by rw [hb2, ite_eq_right (Ne.symm hke), (hXb k).1, hob1e k hke])
          (by rw [hb2, ite_eq_right (Ne.symm hke), (hXb k).2.1, hob1e k hke]) (by rw [hf2.maxTrial])]
    have hlenL : 1 ≤ L.length := by rw [hLhM]; simp
    by_cases hT : (s1e.blk (e / 256)).num = 2 ∨ (s1e.blk (e / 256)).trial = s1e.maxTrial
    · rw [ite_eq_left hT]
      by_cases hk0 : e / 256 ≠ 0
      · rw [ite_eq_left hk0]
        have hcls : s.classify (e / 256) = .closed := by
          have hn' : (s.blk (e / 256)).num = L.length := by rw [hnum, ite_eq_right hk0]; simp
          rw [hnum1e, htrial1e, hmt1e, hn'] at hT
          simp only [classify, hn']
          rw [ite_eq_right (by omega), ite_eq_left (by rcases hT with h' | h'; exact Or.inl (by omega); exact Or.inr h')]
        have htr := transferBlock_spec hlists1e (idx := e / 256) (fr := .closed) (to := .opened)
          ⟨Nat.pos_of_ne_zero hk0, by rw [hframe1e.size]; exact hi, hcls⟩ (by decide)
          (by simp only [hnum1e, hnum, ite_eq_right hk0]; constructor <;> intro h' <;> first | cases h' | omega)
          (by rw [hframe1e.size]; exact hsh.sizeLo) (by rw [hframe1e.size, hframe1e.blocksSize]; exact hsh.blocks_le)
        simp only [head] at htr
        obtain ⟨hl', hf', hn', hfr'⟩ := htr
        exact hfinB _ hfr' (fun t => (hn' t).1) (fun t => (hn' t).2.1) (fun t => (hn' t).2.2)
          (fun k => ⟨(hf' k).1, (hf' k).2.1, (hf' k).2.2.1⟩) hl'
      · rw [ite_eq_right hk0]
        have hk0' : e / 256 = 0 := by simpa using hk0
        refine hfinB s1e (Frame.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
          (hlists1e.congr_assign fun k hk _ => ?_)
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hT]
      refine hfinB s1e (Frame.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
        (hlists1e.congr_assign fun k hk _ => ?_)
      by_cases hke : k = e / 256
      · subst hke
        rw [ite_eq_left rfl]
        have hk0 : e / 256 ≠ 0 := by omega
        have hn' : (s.blk (e / 256)).num = L.length := by rw [hnum, ite_eq_right hk0]; simp
        rw [hnum1e, htrial1e, hmt1e, hn'] at hT
        simp only [classify, hn']
        rw [ite_eq_right (by omega), ite_eq_right (by intro h'; rcases h' with h' | h'; exact hT (Or.inl (by omega)); exact hT (Or.inr h'))]
      · rw [ite_eq_right hke]

theorem pushENode_spec {s : Cedar} (ha : s.AllocOK) {e : Nat} (he0 : e ≠ 0) (hes : e < s.size)
    (hocc : 0 ≤ (s.node e).check) :
    let s' := s.pushENode e
    s'.AllocOK ∧ (∀ t, s'.IsFree t ↔ s.IsFree t ∨ t = e) ∧
    (∀ t, t ≠ e → ¬ s.IsFree t → s'.node t = s.node t) ∧
    s'.info e = default ∧ (∀ t, t ≠ e → s'.info t = s.info t) ∧ (∀ t, s'.rej t = s.rej t) ∧
    s.Frame s' ∧ (∀ k, k ≠ e / 256 → (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).trial = (s.blk k).trial) := by
  intro s'
  have hsh := ha.shape
  have hib : e / 256 < s.blocks.size := hsh.blk_lt hes
  have hs' : s' = s.pushENode' e := pushENode_eq s e
  rw [hs']
  unfold pushENode'
  have main := pushMain_spec ha he0 hes hocc
  generalize hs2 : pushMain (s.modBlk (e / 256) fun b => { b with num := b.num + 1 }) e = s2 at main
  obtain ⟨h2a, h2free, h2node, h2info, h2rej, h2frame, h2blk⟩ := main
  have hk2 : e / 256 < s2.blocks.size := by rw [h2frame.blocksSize]; exact hib
  have ht := pushTail_spec h2a e hk2
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ht
  refine ⟨t1, fun t => ?_, fun t h1 h2 => by rw [t2]; exact h2node t h1 h2, t3 ?_,
    fun t h => by rw [t4 t h, h2info], fun t => by rw [t5, h2rej], h2frame.trans t6,
    fun k hk => by rw [(t7 k).1, (t7 k).2.1]; exact h2blk k hk⟩
  · simp only [IsFree, t6.size, t2]; exact h2free t
  · rw [h2frame.ninfosSize]; exact hsh.lt_ninfos hes

end Cedar
end Cedarwood

namespace Cedarwood
namespace Cedar

/-! ## Choosing slots -/

/-- The head of a nonempty Open or Closed list is a non-root block with a free slot, and its
`e_head` is one. -/
theorem listHead_free {s : Cedar} (ha : s.AllocOK) {t : BlockType} (ht : t ≠ .full) (hh : s.head t ≠ 0) :
    s.IsFree (s.blk (s.head t).toNat).eHead.toNat ∧ 0 < (s.head t).toNat ∧
      (s.blk (s.head t).toNat).eHead.toNat / 256 = (s.head t).toNat ∧
      0 ≤ (s.blk (s.head t).toNat).eHead := by
  obtain ⟨L, hL⟩ := ha.lists t
  have hhead := hL.head
  cases hLc : L with
  | nil => rw [hLc] at hhead; simp at hhead; exact absurd hhead hh
  | cons k L' =>
    rw [hLc] at hhead
    simp only [List.head?_cons, Option.getD_some] at hhead
    rw [hhead, Int.toNat_natCast]
    have hk := (hL.mem k).1 (by rw [hLc]; simp)
    obtain ⟨hk0, hks, hkc⟩ := hk
    -- an Open or Closed block has a free slot
    have hnum : 1 ≤ (s.blk k).num := by
      have := ha.num k hks
      simp only [classify] at hkc
      by_cases h0 : (s.blk k).num = 0
      · rw [ite_eq_left h0] at hkc; exact absurd hkc.symm ht
      · omega
    obtain ⟨F, hF⟩ := ha.free k hks
    have hcnt := hF.count
    simp only [freeCount, ite_eq_right (Nat.pos_iff_ne_zero.1 hk0)] at hcnt
    cases hFc : F with
    | nil => rw [hFc] at hcnt; simp at hcnt; omega
    | cons x F' =>
      have hx := hF.head x (by rw [hFc]; rfl)
      have hxm := (hF.mem x).1 (by rw [hFc]; simp)
      rw [hx, Int.toNat_natCast]
      exact ⟨hxm.1, hk0, hxm.2, Int.natCast_nonneg x⟩

/-- **`find_place`** without growing the array: it returns the head slot of the Closed list or, if
that is empty, of the Open list. The slot is free and outside block 0, and the state is unchanged. -/
theorem findPlace_spec {s : Cedar} (ha : s.AllocOK) (hne : s.headClosed ≠ 0 ∨ s.headOpen ≠ 0) :
    s.findPlace.1 = s ∧ s.IsFree s.findPlace.2.toNat ∧ 256 ≤ s.findPlace.2.toNat ∧ 0 ≤ s.findPlace.2 := by
  by_cases hc : s.headClosed ≠ 0
  · obtain ⟨h1, h2, h3, h4⟩ := listHead_free ha (t := .closed) (by decide) hc
    simp only [head] at h1 h2 h3 h4
    have e1 : s.findPlace = (s, (s.blk s.headClosed.toNat).eHead) := by
      simp [findPlace, hc]
    rw [e1]
    exact ⟨rfl, h1, by omega, h4⟩
  · have ho : s.headOpen ≠ 0 := hne.resolve_left hc
    obtain ⟨h1, h2, h3, h4⟩ := listHead_free ha (t := .opened) (by decide) ho
    simp only [head] at h1 h2 h3 h4
    have hc' : s.headClosed = 0 := by simpa using hc
    have e1 : s.findPlace = (s, (s.blk s.headOpen.toNat).eHead) := by
      simp [findPlace, hc', ho]
    rw [e1]
    exact ⟨rfl, h1, by omega, h4⟩

/-- **`pop_e_node(base, label, from)`** for a parent that already has a base, default layout:
the slot `base ^ label` must be free; afterwards it is a child of `from`, the allocator invariant
still holds and no other occupied slot changed. -/
theorem popENode_spec {s : Cedar} (ha : s.AllocOK) (hr : s.reduced = false) {base : Int} (hb : 0 ≤ base)
    {label : Nat} {frm : Nat} (hfree : s.IsFree (ixor base label).toNat) (hfrm : ¬ s.IsFree frm)
    (hfrms : frm < s.size) :
    let r := s.popENode base label frm
    r.2 = ixor base label ∧ r.1.AllocOK ∧
    r.1.node (ixor base label).toNat = ⟨if label != 0 then -1 else 0, frm⟩ ∧
    (∀ t, t ≠ (ixor base label).toNat → ¬ s.IsFree t → r.1.node t = s.node t) ∧
    (∀ t, r.1.IsFree t ↔ s.IsFree t ∧ t ≠ (ixor base label).toNat) ∧
    (∀ t, r.1.info t = s.info t) ∧ s.Frame r.1 := by
  intro r
  have hnb : ¬ base < 0 := by omega
  have hr2 : r.2 = ixor base label := by simp [r, popENode_eq, hnb]
  have hr1 : r.1 = (s.unlinkAt (ixor base label)).occupyAt (ixor base label) base label frm := by
    simp [r, popENode_eq, hnb]
  have hx : ixor base label = (((ixor base label).toNat : Nat) : Int) := by
    rw [Int.toNat_of_nonneg (ixor_nonneg' hb label)]
  have hp := popAt_spec ha hr hfree base label hfrm hfrms
  rw [← hx] at hp
  obtain ⟨h1, h2, _, h4, h5, h6, _, h8, _⟩ := hp
  rw [hr1]
  exact ⟨hr2, h1, h2, fun t ht hf => h4 t ht (fun h => absurd h hnb) hf, h5, h6, h8⟩

end Cedar
end Cedarwood
