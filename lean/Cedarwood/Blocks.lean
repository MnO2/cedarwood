/-
# The Open/Closed/Full block lists

`ListsOK s assign` says that the three block lists of `s` are cyclic doubly linked lists whose
members are exactly the active non-root blocks that `assign` puts in each list. The Full list
always runs through block `0` as a sentinel (it is the empty list `[0]` when no block is full),
which is how `push_block` behaves when it pushes a full block onto an empty Full list.

`transferBlock_spec` is the one fact the rest of the allocator proof needs: moving a block from
one list to another re-establishes `ListsOK` with the block reassigned, and changes nothing but
block links and list heads.
-/
import Cedarwood.Basic

namespace Cedarwood
namespace Cedar

/-- Block-list successor. -/
def bnext (s : Cedar) (k : Nat) : Nat := (s.blk k).next.toNat
/-- Block-list predecessor. -/
def bprev (s : Cedar) (k : Nat) : Nat := (s.blk k).prev.toNat

/-- The members of list `t` under the assignment `assign`: active, non-root blocks. -/
def InList (s : Cedar) (assign : Nat → BlockType) (t : BlockType) (k : Nat) : Prop :=
  0 < k ∧ k < s.size / 256 ∧ assign k = t

/-- The cycle that list `t` occupies in the block links: Open and Closed are the plain list,
Full is the list followed by the sentinel block `0`. -/
def cycleOf (t : BlockType) (L : List Nat) : List Nat :=
  match t with
  | .full => L ++ [0]
  | _ => L

/-- One block list is well formed. -/
structure ListOK (s : Cedar) (assign : Nat → BlockType) (t : BlockType) (L : List Nat) : Prop where
  cycle : IsCycle s.bnext s.bprev (cycleOf t L)
  mem : ∀ k, k ∈ L ↔ s.InList assign t k
  head : s.head t = ((L.head?.getD 0 : Nat) : Int)
  links : ∀ k ∈ cycleOf t L, 0 ≤ (s.blk k).next ∧ 0 ≤ (s.blk k).prev

/-- All three block lists are well formed. -/
def ListsOK (s : Cedar) (assign : Nat → BlockType) : Prop :=
  ∀ t, ∃ L, s.ListOK assign t L

/-- Writes that do not touch block links or list heads preserve the lists. -/
theorem ListsOK.congr {s s' : Cedar} {assign : Nat → BlockType} (h : s.ListsOK assign)
    (hsize : s'.size = s.size) (hnext : ∀ k, (s'.blk k).next = (s.blk k).next)
    (hprev : ∀ k, (s'.blk k).prev = (s.blk k).prev) (hhead : ∀ t, s'.head t = s.head t) :
    s'.ListsOK assign := by
  intro t
  obtain ⟨L, hL⟩ := h t
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · exact hL.cycle.congr (fun u _ => by simp [bnext, hnext]) (fun v _ => by simp [bprev, hprev])
  · intro k; rw [hL.mem k]; simp [InList, hsize]
  · rw [hhead]; exact hL.head
  · intro k hk; rw [hnext, hprev]; exact hL.links k hk

end Cedar
end Cedarwood

namespace Cedarwood
namespace Cedar

theorem blk_modBlk (s : Cedar) {i : Nat} (j : Nat) (f : Block → Block) (hi : i < s.blocks.size) :
    (s.modBlk i f).blk j = if i = j then f (s.blk i) else s.blk j := by
  simp [modBlk, hi]

@[simp] theorem setBlk_blocksSize (s : Cedar) (i : Nat) (b : Block) :
    (s.setBlk i b).blocks.size = s.blocks.size := by simp [setBlk]

@[simp] theorem modBlk_blocksSize (s : Cedar) (i : Nat) (f : Block → Block) :
    (s.modBlk i f).blocks.size = s.blocks.size := by simp [modBlk, setBlk]

@[simp] theorem setHead_blocksSize (s : Cedar) (t : BlockType) (v : Int) :
    (s.setHead t v).blocks.size = s.blocks.size := by cases t <;> rfl

@[simp] theorem modBlk_size (s : Cedar) (i : Nat) (f : Block → Block) : (s.modBlk i f).size = s.size := rfl
@[simp] theorem setHead_size (s : Cedar) (t : BlockType) (v : Int) : (s.setHead t v).size = s.size := by
  cases t <;> rfl

theorem head_setHead (s : Cedar) (t u : BlockType) (v : Int) :
    (s.setHead t v).head u = if t = u then v else s.head u := by
  cases t <;> cases u <;> rfl

@[simp] theorem head_modBlk (s : Cedar) (i : Nat) (f : Block → Block) (u : BlockType) :
    (s.modBlk i f).head u = s.head u := by cases u <;> rfl

theorem popBlock_true_blk (s : Cedar) (idx : Int) (fr : BlockType) (k : Nat) :
    (s.popBlock idx fr true).blk k = s.blk k := by
  simp [popBlock]

theorem popBlock_eq (s : Cedar) (idx : Int) (fr : BlockType) :
    s.popBlock idx fr false =
      let s1 := (s.modBlk (s.blk idx.toNat).prev.toNat fun b => { b with next := (s.blk idx.toNat).next }).modBlk
        (s.blk idx.toNat).next.toNat fun b => { b with prev := (s.blk idx.toNat).prev }
      if idx = s.head fr then s1.setHead fr (s.blk idx.toNat).next else s1 := by
  unfold popBlock
  simp only [Bool.false_eq_true, ↓reduceIte, head_modBlk]
  by_cases hi : idx = s.head fr
  · simp [hi]
  · have : (idx == s.head fr) = false := by simpa using hi
    simp [this, hi]

theorem ite_blk {c : Prop} [Decidable c] (a b : Cedar) (k : Nat) :
    (if c then a else b).blk k = if c then a.blk k else b.blk k := by
  split <;> rfl

theorem popBlock_fields (s : Cedar) (idx : Int) (fr : BlockType) (last : Bool) (k : Nat) :
    ((s.popBlock idx fr last).blk k).num = (s.blk k).num ∧
    ((s.popBlock idx fr last).blk k).trial = (s.blk k).trial ∧
    ((s.popBlock idx fr last).blk k).eHead = (s.blk k).eHead ∧
    ((s.popBlock idx fr last).blk k).reject = (s.blk k).reject := by
  cases last
  · rw [popBlock_eq]
    simp only [ite_blk, blk_setHead, modBlk, blk_setBlk]
    grind
  · simp [popBlock_true_blk]

theorem popBlock_next (s : Cedar) (idx : Int) (fr : BlockType) (k : Nat)
    (hp : (s.blk idx.toNat).prev.toNat < s.blocks.size) :
    ((s.popBlock idx fr false).blk k).next =
      if k = (s.blk idx.toNat).prev.toNat then (s.blk idx.toNat).next else (s.blk k).next := by
  rw [popBlock_eq]
  simp only [ite_blk, blk_setHead, modBlk, blk_setBlk, setBlk_blocksSize]
  grind

theorem popBlock_prev (s : Cedar) (idx : Int) (fr : BlockType) (k : Nat)
    (hn : (s.blk idx.toNat).next.toNat < s.blocks.size) :
    ((s.popBlock idx fr false).blk k).prev =
      if k = (s.blk idx.toNat).next.toNat then (s.blk idx.toNat).prev else (s.blk k).prev := by
  rw [popBlock_eq]
  simp only [ite_blk, blk_setHead, modBlk, blk_setBlk, setBlk_blocksSize]
  grind

theorem popBlock_head (s : Cedar) (idx : Int) (fr u : BlockType) (last : Bool) :
    (s.popBlock idx fr last).head u =
      if fr = u then
        (if last then 0 else if idx = s.head fr then (s.blk idx.toNat).next else s.head fr)
      else s.head u := by
  cases last
  · rw [popBlock_eq]
    by_cases hi : idx = s.head fr
    · simp only [hi, ↓reduceIte, head_setHead, head_modBlk]
      split <;> simp_all
    · simp only [hi, ↓reduceIte, head_modBlk]
      split <;> simp_all
  · simp only [popBlock, ↓reduceIte, head_setHead]

theorem pushBlock_fields (s : Cedar) (idx : Int) (to : BlockType) (empty : Bool) (k : Nat) :
    ((s.pushBlock idx to empty).blk k).num = (s.blk k).num ∧
    ((s.pushBlock idx to empty).blk k).trial = (s.blk k).trial ∧
    ((s.pushBlock idx to empty).blk k).eHead = (s.blk k).eHead ∧
    ((s.pushBlock idx to empty).blk k).reject = (s.blk k).reject := by
  unfold pushBlock
  cases empty <;>
    simp only [Bool.false_eq_true, ↓reduceIte, blk_setHead, modBlk, blk_setBlk, setBlk_blocksSize] <;>
    grind

theorem pushBlock_head (s : Cedar) (idx : Int) (to u : BlockType) (empty : Bool) :
    (s.pushBlock idx to empty).head u = if to = u then idx else s.head u := by
  unfold pushBlock
  cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte, head_setHead, head_modBlk]

theorem pushBlock_true_next (s : Cedar) (idx : Nat) (to : BlockType) (k : Nat)
    (hi : idx < s.blocks.size) :
    ((s.pushBlock idx to true).blk k).next = if k = idx then (idx : Int) else (s.blk k).next := by
  unfold pushBlock
  simp only [↓reduceIte, blk_setHead, modBlk, blk_setBlk, setBlk_blocksSize]
  grind

theorem pushBlock_true_prev (s : Cedar) (idx : Nat) (to : BlockType) (k : Nat)
    (hi : idx < s.blocks.size) :
    ((s.pushBlock idx to true).blk k).prev = if k = idx then (idx : Int) else (s.blk k).prev := by
  unfold pushBlock
  simp only [↓reduceIte, blk_setHead, modBlk, blk_setBlk, setBlk_blocksSize]
  grind

theorem pushBlock_false_next (s : Cedar) (idx : Nat) (to : BlockType) (k : Nat) (h : Nat)
    (hh : s.head to = h) (hih : idx ≠ h) (hi : idx < s.blocks.size)
    (ht : (s.blk h).prev.toNat < s.blocks.size) (hhb : h < s.blocks.size) :
    ((s.pushBlock idx to false).blk k).next =
      if k = (s.blk h).prev.toNat then (idx : Int) else if k = idx then (h : Int) else (s.blk k).next := by
  unfold pushBlock
  simp only [Bool.false_eq_true, ↓reduceIte, blk_setHead, modBlk, blk_setBlk, hh, Int.toNat_natCast,
    setBlk_blocksSize]
  grind

theorem pushBlock_false_prev (s : Cedar) (idx : Nat) (to : BlockType) (k : Nat) (h : Nat)
    (hh : s.head to = h) (hih : idx ≠ h) (hi : idx < s.blocks.size)
    (ht : (s.blk h).prev.toNat < s.blocks.size) (hhb : h < s.blocks.size) :
    ((s.pushBlock idx to false).blk k).prev =
      if k = h then (idx : Int) else if k = idx then (s.blk h).prev else (s.blk k).prev := by
  unfold pushBlock
  simp only [Bool.false_eq_true, ↓reduceIte, blk_setHead, modBlk, blk_setBlk, hh, Int.toNat_natCast,
    setBlk_blocksSize]
  grind

/-! ## Cycle-level effects of `pop_block` and `push_block` -/

theorem pop_cycle {s : Cedar} {A B : List Nat} {idx : Nat} (fr : BlockType)
    (hc : IsCycle s.bnext s.bprev (A ++ idx :: B))
    (hlinks : ∀ k ∈ A ++ idx :: B, 0 ≤ (s.blk k).next ∧ 0 ≤ (s.blk k).prev)
    (hbs : ∀ k ∈ A ++ idx :: B, k < s.blocks.size) :
    IsCycle (s.popBlock idx fr false).bnext (s.popBlock idx fr false).bprev (A ++ B) ∧
    (∀ k, k ∉ A ++ idx :: B → ((s.popBlock idx fr false).blk k).next = (s.blk k).next ∧
      ((s.popBlock idx fr false).blk k).prev = (s.blk k).prev) ∧
    (∀ k ∈ A ++ B, 0 ≤ ((s.popBlock idx fr false).blk k).next ∧
      0 ≤ ((s.popBlock idx fr false).blk k).prev) := by
  have hmem : idx ∈ A ++ idx :: B := by simp
  have hpm := hc.prev_mem hmem
  have hnm := hc.next_mem hmem
  have hp : (s.blk (idx : Int).toNat).prev.toNat < s.blocks.size := by
    simpa [bprev] using hbs _ hpm
  have hn : (s.blk (idx : Int).toNat).next.toNat < s.blocks.size := by
    simpa [bnext] using hbs _ hnm
  have hnext := popBlock_next s idx fr
  have hprev := popBlock_prev s idx fr
  simp only [Int.toNat_natCast] at hp hn hnext hprev
  have hsub : ∀ k ∈ A ++ B, k ∈ A ++ idx :: B := by
    intro k hk; simp at hk ⊢; rcases hk with h | h <;> simp [h]
  refine ⟨hc.remove (fun u hu => ?_) (fun v hv => ?_), fun k hk => ?_, fun k hk => ?_⟩
  · simp only [bnext, hnext u hp]
    by_cases hu' : u = s.bprev idx
    · rw [ite_eq_left (by simpa [bprev] using hu'), ite_eq_left hu']
    · rw [ite_eq_right (by simpa [bprev] using hu'), ite_eq_right hu']
  · simp only [bprev, hprev v hn]
    by_cases hv' : v = s.bnext idx
    · rw [ite_eq_left (by simpa [bnext] using hv'), ite_eq_left hv']
    · rw [ite_eq_right (by simpa [bnext] using hv'), ite_eq_right hv']
  · rw [hnext k hp, hprev k hn, ite_eq_right, ite_eq_right]
    · exact ⟨rfl, rfl⟩
    · intro e; apply hk; rw [e]; simpa [bnext] using hnm
    · intro e; apply hk; rw [e]; simpa [bprev] using hpm
  · rw [hnext k hp, hprev k hn]
    have h1 := hlinks k (hsub k hk)
    have h2 := hlinks idx hmem
    constructor
    · split
      · exact h2.1
      · exact h1.1
    · split
      · exact h2.2
      · exact h1.2

theorem push_cycle_front {s : Cedar} {h : Nat} {M : List Nat} {idx : Nat} (to : BlockType)
    (hc : IsCycle s.bnext s.bprev (h :: M))
    (hlinks : ∀ k ∈ h :: M, 0 ≤ (s.blk k).next ∧ 0 ≤ (s.blk k).prev)
    (hbs : ∀ k ∈ h :: M, k < s.blocks.size) (hidx : idx ∉ h :: M) (hib : idx < s.blocks.size)
    (hh : s.head to = h) :
    IsCycle (s.pushBlock idx to false).bnext (s.pushBlock idx to false).bprev (idx :: h :: M) ∧
    (∀ k, k ∉ idx :: h :: M → ((s.pushBlock idx to false).blk k).next = (s.blk k).next ∧
      ((s.pushBlock idx to false).blk k).prev = (s.blk k).prev) ∧
    (∀ k ∈ idx :: h :: M, 0 ≤ ((s.pushBlock idx to false).blk k).next ∧
      0 ≤ ((s.pushBlock idx to false).blk k).prev) := by
  have hhm : h ∈ h :: M := by simp
  have hpm := hc.prev_mem hhm
  have hih : idx ≠ h := fun e => hidx (e ▸ hhm)
  have ht : (s.blk h).prev.toNat < s.blocks.size := by simpa [bprev] using hbs _ hpm
  have hhb : h < s.blocks.size := hbs h hhm
  have hnext := fun k => pushBlock_false_next s idx to k h hh hih hib ht hhb
  have hprev := fun k => pushBlock_false_prev s idx to k h hh hih hib ht hhb
  have hip : idx ≠ s.bprev h := fun e => hidx (e ▸ hpm)
  refine ⟨hc.insertFront hidx (fun u _ => ?_) (fun v _ => ?_), fun k hk => ?_, fun k hk => ?_⟩
  · simp only [bnext, hnext u]
    by_cases h1 : u = idx
    · subst h1
      have : u ≠ (s.blk h).prev.toNat := by simpa [bprev] using hip
      simp [this]
    · by_cases h2 : u = s.bprev h
      · have h2' : u = (s.blk h).prev.toNat := by simpa [bprev] using h2
        subst h2'
        simp [h1, bprev]
      · have h2' : u ≠ (s.blk h).prev.toNat := by simpa [bprev] using h2
        simp [h1, h2, h2']
  · simp only [bprev, hprev v]
    by_cases h1 : v = idx
    · subst h1; simp [hih]
    · by_cases h2 : v = h
      · subst h2; simp [h1]
      · simp [h1, h2]
  · have hk1 : k ≠ idx := fun e => hk (by simp [e])
    have hk2 : k ≠ h := fun e => hk (by simp [e])
    have hk3 : k ≠ (s.blk h).prev.toNat := fun e => hk (by
      have : (s.blk h).prev.toNat ∈ h :: M := by simpa [bprev] using hpm
      rw [e]; exact List.mem_cons_of_mem _ this)
    rw [hnext k, hprev k, ite_eq_right hk3, ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk1]
    exact ⟨rfl, rfl⟩
  · rw [hnext k, hprev k]
    have hl := hlinks h hhm
    constructor
    · split
      · exact Int.natCast_nonneg _
      · split
        · exact Int.natCast_nonneg _
        · exact (hlinks k (by simp at hk ⊢; rcases hk with e | e; exact absurd e (by assumption); exact e)).1
    · split
      · exact Int.natCast_nonneg _
      · split
        · exact hl.2
        · exact (hlinks k (by simp at hk ⊢; rcases hk with e | e; exact absurd e (by assumption); exact e)).2

theorem push_cycle_single {s : Cedar} {idx : Nat} (to : BlockType) (hib : idx < s.blocks.size) :
    IsCycle (s.pushBlock idx to true).bnext (s.pushBlock idx to true).bprev [idx] ∧
    (∀ k, k ≠ idx → ((s.pushBlock idx to true).blk k).next = (s.blk k).next ∧
      ((s.pushBlock idx to true).blk k).prev = (s.blk k).prev) ∧
    (0 ≤ ((s.pushBlock idx to true).blk idx).next ∧ 0 ≤ ((s.pushBlock idx to true).blk idx).prev) := by
  have hnext := fun k => pushBlock_true_next s idx to k hib
  have hprev := fun k => pushBlock_true_prev s idx to k hib
  refine ⟨IsCycle.single.2 ⟨?_, ?_⟩, fun k hk => ?_, ?_⟩
  · simp [bnext, hnext]
  · simp [bprev, hprev]
  · rw [hnext k, hprev k, ite_eq_right hk, ite_eq_right hk]; exact ⟨rfl, rfl⟩
  · rw [hnext idx, hprev idx]; simp

/-! ## `transfer_block` -/

/-- Move block `idx` to list `to` in an assignment. -/
def reassign (assign : Nat → BlockType) (idx : Nat) (to : BlockType) : Nat → BlockType :=
  fun k => if k = idx then to else assign k

theorem mem_cycleOf {t : BlockType} {L : List Nat} {k : Nat} :
    k ∈ cycleOf t L ↔ k ∈ L ∨ (t = .full ∧ k = 0) := by
  cases t <;> simp [cycleOf]

theorem cycleOf_cons (t : BlockType) (x : Nat) (L : List Nat) :
    cycleOf t (x :: L) = x :: cycleOf t L := by cases t <;> rfl

theorem cycleOf_nil {t : BlockType} (h : t ≠ .full) : cycleOf t [] = [] := by
  cases t <;> simp_all [cycleOf]

theorem cycleOf_head {t : BlockType} {B B' : List Nat} {b : Nat} (h : cycleOf t B = b :: B') :
    B.head?.getD 0 = b := by
  cases t with
  | full =>
    cases B with
    | nil => simp [cycleOf] at h; simp [h.1]
    | cons c B => simp [cycleOf] at h; simp [h.1]
  | opened => simp only [cycleOf] at h; simp [h]
  | closed => simp only [cycleOf] at h; simp [h]

/-- The state after `pop_block` of `idx` from list `fr`, at the cycle level. -/
theorem popBlock_list {s : Cedar} {assign : Nat → BlockType} {fr : BlockType} {Lf : List Nat}
    (hf : s.ListOK assign fr Lf) {idx : Nat} (hidx : idx ∈ Lf)
    (hbs : ∀ k ∈ cycleOf fr Lf, k < s.blocks.size) :
    let s1 := s.popBlock idx fr ((idx : Int) == (s.blk idx).next)
    ∃ L', IsCycle s1.bnext s1.bprev (cycleOf fr L') ∧ (∀ k, k ∈ L' ↔ k ∈ Lf ∧ k ≠ idx) ∧
      s1.head fr = ((L'.head?.getD 0 : Nat) : Int) ∧
      (∀ k ∈ cycleOf fr L', 0 ≤ (s1.blk k).next ∧ 0 ≤ (s1.blk k).prev) ∧
      (∀ k, k ∉ cycleOf fr Lf → (s1.blk k).next = (s.blk k).next ∧ (s1.blk k).prev = (s.blk k).prev) ∧
      (∀ u, u ≠ fr → s1.head u = s.head u) := by
  intro s1
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hidx
  have hnd : Lf.Nodup := by
    have := hf.cycle.nodup
    cases fr with
    | full => exact (List.nodup_append.1 this).1
    | opened => exact this
    | closed => exact this
  have hidxA : idx ∉ A := fun hm => by
    rw [hAB, List.nodup_append] at hnd; exact hnd.2.2 idx hm idx (by simp) rfl
  have hidxB : idx ∉ B := by
    rw [hAB, List.nodup_append] at hnd; exact (List.nodup_cons.1 hnd.2.1).1
  have hmemL' : ∀ k, k ∈ A ++ B ↔ k ∈ Lf ∧ k ≠ idx := by
    intro k; rw [hAB]; simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h, fun e => hidxA (e ▸ h)⟩
      · exact ⟨Or.inr (Or.inr h), fun e => hidxB (e ▸ h)⟩
    · rintro ⟨(h | h | h), hne⟩
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
  have hcyc := hf.cycle
  have hlinks := hf.links
  have hhead := hf.head
  -- the cycle as `A ++ idx :: B'`, where `B'` includes the Full sentinel
  have hC : cycleOf fr Lf = A ++ idx :: (cycleOf fr B) := by
    rw [hAB]; cases fr <;> simp [cycleOf]
  have hC' : cycleOf fr (A ++ B) = A ++ cycleOf fr B := by cases fr <;> simp [cycleOf]
  by_cases hsingle : A = [] ∧ cycleOf fr B = []
  · -- `idx` is alone in its list: `pop_block` only clears the head
    obtain ⟨hA, hB⟩ := hsingle
    have hfr : fr ≠ .full := by rintro rfl; simp [cycleOf] at hB
    have hB0 : B = [] := by
      cases fr with
      | full => exact absurd rfl hfr
      | opened => exact hB
      | closed => exact hB
    have hs : s.bnext idx = idx ∧ s.bprev idx = idx := by
      rw [hC, hA, hB] at hcyc; exact IsCycle.single.1 hcyc
    have hnext : (s.blk idx).next = idx := by
      have := (hlinks idx (by rw [hC]; simp)).1
      have h2 := hs.1; simp only [bnext] at h2; omega
    have hlast : ((idx : Int) == (s.blk idx).next) = true := by simp [hnext]
    refine ⟨[], ?_, fun k => by rw [hAB, hA, hB0]; simp, ?_, by simp [cycleOf_nil hfr], ?_, ?_⟩
    · show IsCycle s1.bnext s1.bprev (cycleOf fr [])
      rw [cycleOf_nil hfr]; exact IsCycle.nil
    · show s1.head fr = _
      simp only [s1, hlast, popBlock_head]; simp
    · intro k _
      simp [s1, hlast, popBlock_true_blk]
    · intro u hu
      simp only [s1, hlast, popBlock_head, ite_eq_right (Ne.symm hu)]
  · -- at least two elements in the cycle
    have hlen : 2 ≤ (cycleOf fr Lf).length := by
      rw [hC]; simp only [List.length_append, List.length_cons]
      cases A with
      | nil => cases hB : cycleOf fr B with
        | nil => exact absurd ⟨rfl, hB⟩ hsingle
        | cons _ _ => simp
      | cons _ _ => simp; omega
    have hne := hcyc.next_ne (x := idx) (by rw [hC]; simp) hlen
    have hlinkidx := hlinks idx (by rw [hC]; simp)
    have hlast : ((idx : Int) == (s.blk idx).next) = false := by
      have : (s.blk idx).next ≠ idx := by
        intro e; apply hne; simp [bnext, e]
      rw [beq_eq_false_iff_ne]; exact fun e => this e.symm
    have hpop := pop_cycle (s := s) (A := A) (B := cycleOf fr B) (idx := idx) fr (hC ▸ hcyc)
      (hC ▸ hlinks) (hC ▸ hbs)
    simp only [s1, hlast]
    refine ⟨A ++ B, ?_, hmemL', ?_, ?_, ?_, ?_⟩
    · rw [hC']; exact hpop.1
    · rw [popBlock_head, ite_eq_left rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases A with
      | nil =>
        have hh : (idx : Int) = s.head fr := by rw [hhead, hAB]; simp
        rw [ite_eq_left hh]
        -- the successor of `idx` is the first element of `B` (or the sentinel)
        have hl := (Linked.append_iff.1 (hC ▸ hcyc).linked).2.1
        cases hB : cycleOf fr B with
        | nil => exact absurd ⟨rfl, hB⟩ hsingle
        | cons b B' =>
          rw [hB] at hl
          have hnb : s.bnext idx = b := hl.1
          have : (s.blk idx).next = b := by simp only [bnext] at hnb; omega
          simp only [Int.toNat_natCast, this, List.nil_append, cycleOf_head hB]
      | cons a A' =>
        have hh : (idx : Int) ≠ s.head fr := by
          rw [hhead, hAB]; simp; intro e; apply hidxA; rw [List.mem_cons]; left; omega
        rw [ite_eq_right hh, hhead, hAB]; simp
    · intro k hk
      rw [hC'] at hk
      exact hpop.2.2 k hk
    · intro k hk
      exact hpop.2.1 k (by rw [← hC]; exact hk)
    · intro u hu
      rw [popBlock_head, ite_eq_right (Ne.symm hu)]

/-- The state after `push_block` of `idx` onto list `to`, at the cycle level. -/
theorem pushBlock_list {s : Cedar} {to : BlockType} {Lt : List Nat}
    (hc : IsCycle s.bnext s.bprev (cycleOf to Lt)) (hh : s.head to = ((Lt.head?.getD 0 : Nat) : Int))
    (hlinks : ∀ k ∈ cycleOf to Lt, 0 ≤ (s.blk k).next ∧ 0 ≤ (s.blk k).prev)
    (hbs : ∀ k ∈ cycleOf to Lt, k < s.blocks.size) (hpos : ∀ k ∈ Lt, 0 < k)
    {idx : Nat} (hidx : idx ∉ cycleOf to Lt) (hib : idx < s.blocks.size) {empty : Bool}
    (hemp : empty = decide (to ≠ .full ∧ Lt = [])) :
    let s2 := s.pushBlock idx to empty
    IsCycle s2.bnext s2.bprev (cycleOf to (idx :: Lt)) ∧ s2.head to = (idx : Int) ∧
      (∀ k ∈ cycleOf to (idx :: Lt), 0 ≤ (s2.blk k).next ∧ 0 ≤ (s2.blk k).prev) ∧
      (∀ k, k ∉ cycleOf to (idx :: Lt) → (s2.blk k).next = (s.blk k).next ∧ (s2.blk k).prev = (s.blk k).prev) ∧
      (∀ u, u ≠ to → s2.head u = s.head u) := by
  intro s2
  have hhead2 : ∀ u, s2.head u = if to = u then (idx : Int) else s.head u :=
    fun u => pushBlock_head s idx to u empty
  have hheads : s2.head to = (idx : Int) ∧ ∀ u, u ≠ to → s2.head u = s.head u :=
    ⟨by rw [hhead2, ite_eq_left rfl], fun u hu => by rw [hhead2, ite_eq_right (Ne.symm hu)]⟩
  cases hE : empty with
  | true =>
    have h2 : to ≠ .full ∧ Lt = [] := by rw [hE] at hemp; simpa using hemp.symm
    obtain ⟨hto, rfl⟩ := h2
    have hsingle := push_cycle_single (s := s) to hib
    simp only [s2, hE] at hheads hhead2 ⊢
    rw [cycleOf_cons, cycleOf_nil hto]
    refine ⟨hsingle.1, hheads.1, ?_, fun k hk => hsingle.2.1 k (by simpa using hk), hheads.2⟩
    intro k hk; simp at hk; subst hk; exact hsingle.2.2
  | false =>
    -- the target cycle is nonempty
    obtain ⟨h0, M, hC⟩ : ∃ h0 M, cycleOf to Lt = h0 :: M := by
      cases hct : cycleOf to Lt with
      | cons a M => exact ⟨a, M, rfl⟩
      | nil =>
        exfalso
        have : to ≠ .full ∧ Lt = [] := by
          constructor
          · rintro rfl; simp [cycleOf] at hct
          · cases to <;> simp_all [cycleOf]
        rw [hE] at hemp; simp [this] at hemp
    have hh0 : s.head to = h0 := by rw [hh, cycleOf_head hC]
    have hfront := push_cycle_front (s := s) (h := h0) (M := M) (idx := idx) to (hC ▸ hc)
      (hC ▸ hlinks) (hC ▸ hbs) (hC ▸ hidx) hib hh0
    simp only [s2, hE] at hheads ⊢
    rw [cycleOf_cons, hC]
    exact ⟨hfront.1, hheads.1, hfront.2.2, hfront.2.1, hheads.2⟩

theorem popBlock_node (s : Cedar) (idx : Int) (fr : BlockType) (last : Bool) (j : Nat) :
    (s.popBlock idx fr last).node j = s.node j ∧ (s.popBlock idx fr last).info j = s.info j ∧
      (s.popBlock idx fr last).rej j = s.rej j := by
  cases last
  · rw [popBlock_eq]
    by_cases hc : idx = s.head fr <;> simp [hc, modBlk]
  · simp [popBlock]

theorem pushBlock_node (s : Cedar) (idx : Int) (to : BlockType) (empty : Bool) (j : Nat) :
    (s.pushBlock idx to empty).node j = s.node j ∧ (s.pushBlock idx to empty).info j = s.info j ∧
      (s.pushBlock idx to empty).rej j = s.rej j := by
  unfold pushBlock; cases empty <;> simp [modBlk]

theorem popBlock_frame (s : Cedar) (idx : Int) (fr : BlockType) (last : Bool) :
    s.Frame (s.popBlock idx fr last) := by
  cases last
  · rw [popBlock_eq]
    by_cases hc : idx = s.head fr <;> simp only [hc, ↓reduceIte, modBlk]
    · exact ((frame_setBlk _ _ _).trans (frame_setBlk _ _ _)).trans (frame_setHead _ _ _)
    · exact (frame_setBlk _ _ _).trans (frame_setBlk _ _ _)
  · simp only [popBlock, ↓reduceIte]; exact frame_setHead _ _ _

theorem pushBlock_frame (s : Cedar) (idx : Int) (to : BlockType) (empty : Bool) :
    s.Frame (s.pushBlock idx to empty) := by
  unfold pushBlock; cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte, modBlk]
  · exact ((((frame_setBlk _ _ _).trans (frame_setBlk _ _ _)).trans (frame_setBlk _ _ _)).trans
      (frame_setBlk _ _ _)).trans (frame_setHead _ _ _)
  · exact ((frame_setBlk _ _ _).trans (frame_setBlk _ _ _)).trans (frame_setHead _ _ _)

/-- **`transfer_block`** moves block `idx` from list `fr` to list `to`. -/
theorem transferBlock_spec {s : Cedar} {assign : Nat → BlockType} (h : s.ListsOK assign)
    {idx : Nat} {fr to : BlockType} (hidx : s.InList assign fr idx) (hne : fr ≠ to)
    (hnum : to = .full ↔ (s.blk idx).num = 0) (hsz : 256 ≤ s.size)
    (hbs : s.size / 256 ≤ s.blocks.size) :
    let s' := s.transferBlock (idx : Int) fr to (s.head to == 0)
    s'.ListsOK (reassign assign idx to) ∧
    (∀ k, (s'.blk k).num = (s.blk k).num ∧ (s'.blk k).trial = (s.blk k).trial ∧
      (s'.blk k).eHead = (s.blk k).eHead ∧ (s'.blk k).reject = (s.blk k).reject) ∧
    (∀ j, s'.node j = s.node j ∧ s'.info j = s.info j ∧ s'.rej j = s.rej j) ∧ s.Frame s' := by
  intro s'
  have hpos256 : 0 < s.size / 256 := by omega
  -- the bounds of every cycle member
  have bound : ∀ t L, s.ListOK assign t L → ∀ k ∈ cycleOf t L, k < s.blocks.size := by
    intro t L hL k hk
    rcases mem_cycleOf.1 hk with hk | ⟨_, rfl⟩
    · exact Nat.lt_of_lt_of_le ((hL.mem k).1 hk).2.1 hbs
    · omega
  have posL : ∀ t L, s.ListOK assign t L → ∀ k ∈ L, 0 < k :=
    fun t L hL k hk => ((hL.mem k).1 hk).1
  -- cycles of different lists are disjoint
  have disj : ∀ t u L M, t ≠ u → s.ListOK assign t L → s.ListOK assign u M →
      ∀ k ∈ cycleOf t L, k ∉ cycleOf u M := by
    intro t u L M htu hL hM k hk hk'
    rcases mem_cycleOf.1 hk with hk | ⟨ht, rfl⟩ <;> rcases mem_cycleOf.1 hk' with hk' | ⟨hu, h0⟩
    · exact htu (((hL.mem k).1 hk).2.2.symm.trans ((hM.mem k).1 hk').2.2)
    · subst h0; exact absurd (posL t L hL _ hk) (by omega)
    · exact absurd (posL u M hM _ hk') (by omega)
    · exact htu (ht.trans hu.symm)
  obtain ⟨Lf, hf⟩ := h fr
  obtain ⟨Lt, ht⟩ := h to
  have hidxf : idx ∈ Lf := (hf.mem idx).2 hidx
  have hidx0 : 0 < idx := hidx.1
  have hpop := popBlock_list hf hidxf (bound fr Lf hf)
  obtain ⟨L', hc1, hmem1, hhead1, hlinks1, hsame1, hheads1⟩ := hpop
  let s1 := s.popBlock (idx : Int) fr ((idx : Int) == (s.blk idx).next)
  have hs1 : s'= s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0) := by
    simp [s', s1, transferBlock]
  -- the target list is untouched by the pop
  have hdisj_ft := disj fr to Lf Lt hne hf ht
  have hct1 : IsCycle s1.bnext s1.bprev (cycleOf to Lt) :=
    ht.cycle.congr (fun u hu => by
        simp only [s1, bnext, (hsame1 u (fun hm => hdisj_ft u hm hu)).1])
      (fun v hv => by simp only [s1, bprev, (hsame1 v (fun hm => hdisj_ft v hm hv)).2])
  have hlinkt1 : ∀ k ∈ cycleOf to Lt, 0 ≤ (s1.blk k).next ∧ 0 ≤ (s1.blk k).prev := by
    intro k hk
    rw [(hsame1 k (fun hm => hdisj_ft k hm hk)).1, (hsame1 k (fun hm => hdisj_ft k hm hk)).2]
    exact ht.links k hk
  have hidxt : idx ∉ cycleOf to Lt := fun hm => hdisj_ft idx (mem_cycleOf.2 (Or.inl hidxf)) hm
  have hemp : ((s.head to == 0) && (s.blk idx).num != 0) = decide (to ≠ .full ∧ Lt = []) := by
    have e1 : (s.head to == 0) = decide (Lt = []) := by
      rw [ht.head]
      cases Lt with
      | nil => simp
      | cons a L => have := posL to _ ht a (by simp); simp; omega
    have e2 : ((s.blk idx).num != 0) = decide (to ≠ .full) := by
      by_cases hto : to = .full
      · simp [hto, hnum.1 hto]
      · have : (s.blk idx).num ≠ 0 := fun e => hto (hnum.2 e)
        simp [hto, this]
    rw [e1, e2]; simp [Bool.and_comm]
  have hpush := pushBlock_list (s := s1) hct1 (by rw [hheads1 to (Ne.symm hne)]; exact ht.head)
    hlinkt1 (fun k hk => by simpa [s1, (popBlock_frame _ _ _ _).blocksSize] using bound to Lt ht k hk)
    (posL to Lt ht) hidxt
    (by simpa [s1, (popBlock_frame _ _ _ _).blocksSize] using Nat.lt_of_lt_of_le hidx.2.1 hbs) hemp
  obtain ⟨hc2, hhead2, hlinks2, hsame2, hheads2⟩ := hpush
  rw [hs1]
  -- the block fields and the untouched arrays
  have hfields : ∀ k, ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).num = (s.blk k).num ∧
      ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).trial = (s.blk k).trial ∧
      ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).eHead = (s.blk k).eHead ∧
      ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).reject = (s.blk k).reject := by
    intro k
    have a := pushBlock_fields s1 idx to ((s.head to == 0) && (s.blk idx).num != 0) k
    have b := popBlock_fields s idx fr ((idx : Int) == (s.blk idx).next) k
    simp only [s1] at a b ⊢
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.trans b.2.2.2⟩
  refine ⟨?_, hfields, fun j => ?_, (popBlock_frame _ _ _ _).trans (pushBlock_frame _ _ _ _)⟩
  · -- the three lists
    have hsize2 : (s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).size = s.size := by
      simp [s1, (pushBlock_frame _ _ _ _).size, (popBlock_frame _ _ _ _).size]
    intro u
    by_cases hufr : u = fr
    · subst hufr
      refine ⟨L', ?_, ?_, ?_, ?_⟩
      · -- the source cycle is not touched by the push
        have hd : ∀ k ∈ cycleOf u L', k ∉ cycleOf to (idx :: Lt) := by
          intro k hk hk'
          have hkf : k ∈ cycleOf u Lf := by
            rcases mem_cycleOf.1 hk with hk | ⟨hfull, rfl⟩
            · exact mem_cycleOf.2 (Or.inl ((hmem1 k).1 hk).1)
            · exact mem_cycleOf.2 (Or.inr ⟨hfull, rfl⟩)
          rw [cycleOf_cons] at hk'
          rcases List.mem_cons.1 hk' with e | e
          · subst e
            rcases mem_cycleOf.1 hk with hk | ⟨_, rfl⟩
            · exact ((hmem1 k).1 hk).2 rfl
            · omega
          · exact hdisj_ft k hkf e
        exact hc1.congr (fun w hw => by simp only [s1, bnext, (hsame2 w (hd w hw)).1])
          (fun w hw => by simp only [s1, bprev, (hsame2 w (hd w hw)).2])
      · intro k
        rw [hmem1 k, hf.mem k]
        simp only [InList, reassign, hsize2]
        constructor
        · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, by simp [d, c]⟩
        · rintro ⟨a, b, c⟩
          have d : k ≠ idx := fun e => by subst e; simp at c; exact hne c.symm
          exact ⟨⟨a, b, by simpa [d] using c⟩, d⟩
      · rw [hheads2 u hne, hhead1]
      · intro k hk
        have hd : k ∉ cycleOf to (idx :: Lt) := by
          intro hk'
          have hkf : k ∈ cycleOf u Lf := by
            rcases mem_cycleOf.1 hk with hk | ⟨hfull, rfl⟩
            · exact mem_cycleOf.2 (Or.inl ((hmem1 k).1 hk).1)
            · exact mem_cycleOf.2 (Or.inr ⟨hfull, rfl⟩)
          rw [cycleOf_cons] at hk'
          rcases List.mem_cons.1 hk' with e | e
          · subst e
            rcases mem_cycleOf.1 hk with hk | ⟨_, rfl⟩
            · exact ((hmem1 k).1 hk).2 rfl
            · omega
          · exact hdisj_ft k hkf e
        rw [(hsame2 k hd).1, (hsame2 k hd).2]; exact hlinks1 k hk
    · by_cases huto : u = to
      · subst huto
        refine ⟨idx :: Lt, hc2, ?_, ?_, hlinks2⟩
        · intro k
          simp only [List.mem_cons, ht.mem k, InList, reassign, hsize2]
          constructor
          · rintro (rfl | ⟨a, b, c⟩)
            · exact ⟨hidx0, hidx.2.1, by simp⟩
            · have d : k ≠ idx := fun e => by subst e; exact hne (hidx.2.2.symm.trans c)
              exact ⟨a, b, by simp [d, c]⟩
          · rintro ⟨a, b, c⟩
            by_cases d : k = idx
            · exact Or.inl d
            · exact Or.inr ⟨a, b, by simpa [d] using c⟩
        · rw [hhead2]; simp
      · -- the third list is untouched
        obtain ⟨Lu, hu⟩ := h u
        have hd1 := disj u fr Lu Lf hufr hu hf
        have hd2 := disj u to Lu Lt huto hu ht
        have hnot : ∀ k ∈ cycleOf u Lu, k ∉ cycleOf to (idx :: Lt) := by
          intro k hk hk'
          rw [cycleOf_cons] at hk'
          rcases List.mem_cons.1 hk' with e | e
          · subst e; exact hd1 k hk (mem_cycleOf.2 (Or.inl hidxf))
          · exact hd2 k hk e
        have same : ∀ k ∈ cycleOf u Lu,
            ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).next = (s.blk k).next ∧
            ((s1.pushBlock idx to ((s.head to == 0) && (s.blk idx).num != 0)).blk k).prev = (s.blk k).prev := by
          intro k hk
          rw [(hsame2 k (hnot k hk)).1, (hsame2 k (hnot k hk)).2]
          exact hsame1 k (hd1 k hk)
        refine ⟨Lu, hu.cycle.congr (fun w hw => by simp only [bnext, (same w hw).1])
          (fun w hw => by simp only [bprev, (same w hw).2]), ?_, ?_, ?_⟩
        · intro k
          rw [hu.mem k]
          simp only [InList, reassign, hsize2]
          by_cases d : k = idx
          · subst d; simp [hidx.2.2, Ne.symm hufr, Ne.symm huto]
          · simp [d]
        · rw [hheads2 u huto, hheads1 u hufr]; exact hu.head
        · intro k hk; rw [(same k hk).1, (same k hk).2]; exact hu.links k hk
  · have a := pushBlock_node s1 idx to ((s.head to == 0) && (s.blk idx).num != 0) j
    have b := popBlock_node s idx fr ((idx : Int) == (s.blk idx).next) j
    simp only [s1] at a b ⊢
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

end Cedar
end Cedarwood
