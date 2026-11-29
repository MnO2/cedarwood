/-
# The empty trie

`Cedar::new()` (here `Cedar.empty`) satisfies both invariants: the allocator invariant (block 0's
free list is the cycle `1 → 2 → … → 255 → 1`, all block lists are empty) and the lookup-safety
invariant. With the preservation theorems of `Alloc.lean` this pins the invariants to real states.
-/
import Cedarwood.Safety

namespace Cedarwood
namespace Cedar

theorem empty_node (reduced ordered : Bool) (maxTrial : Int) (i : Nat) :
    (empty reduced ordered maxTrial).node i = if i < 256 then initialNode reduced i else default := by
  simp only [node, empty, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all

theorem empty_shape {reduced ordered : Bool} {maxTrial : Int} : (empty reduced ordered maxTrial).Shape := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [empty]

theorem empty_blk (reduced ordered : Bool) (maxTrial : Int) (k : Nat) :
    (empty reduced ordered maxTrial).blk k = if k = 0 then { Block.new with eHead := 1 } else Block.new := by
  simp only [blk, empty, Array.getD_eq_getD_getElem?]
  cases k <;> simp

theorem head?_range' (a n : Nat) : (List.range' a (n + 1)).head? = some a := by
  rw [List.range'_succ]; rfl

theorem getLast?_range' (a : Nat) : ∀ n, (List.range' a (n + 1)).getLast? = some (a + n)
  | 0 => by simp [List.range']
  | n + 1 => by
    rw [List.range'_succ, List.range'_succ, getLast?_cons_cons, ← List.range'_succ, getLast?_range' (a + 1) n]
    simp; omega

/-- Block 0's free list: `1, 2, …, 255`. -/
theorem linked_range (f g : Nat → Nat) (hf : ∀ t, 1 ≤ t → t < 255 → f t = t + 1)
    (hg : ∀ t, 2 ≤ t → t ≤ 255 → g t = t - 1) :
    ∀ n a, 1 ≤ a → a + n ≤ 255 → Linked f g (List.range' a (n + 1)) := by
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

theorem empty_allocOK {ordered : Bool} {maxTrial : Int} (hm : 0 < maxTrial) :
    (empty false ordered maxTrial).AllocOK := by
  have hshape : (empty false ordered maxTrial).Shape := empty_shape
  generalize hs : empty false ordered maxTrial = s at hshape
  have hnode : ∀ i, s.node i = if i < 256 then initialNode false i else default := by
    rw [← hs]; exact empty_node false ordered maxTrial
  have hblk : ∀ k, s.blk k = if k = 0 then { Block.new with eHead := 1 } else Block.new := by
    rw [← hs]; exact empty_blk false ordered maxTrial
  have hsize : s.size = 256 := by rw [← hs]; rfl
  have hmt : s.maxTrial = maxTrial := by rw [← hs]; rfl
  have hheads : s.headOpen = 0 ∧ s.headClosed = 0 ∧ s.headFull = 0 := by rw [← hs]; exact ⟨rfl, rfl, rfl⟩
  have hinit : ∀ i, 1 ≤ i → i < 256 →
      s.node i = ⟨-(((i + 253) % 255 + 1 : Nat) : Int), -((i % 255 + 1 : Nat) : Int)⟩ := by
    intro i h1 h2; rw [hnode, ite_eq_left h2]; simp [initialNode, show i ≠ 0 by omega]
  have hfn : ∀ i, 1 ≤ i → i < 256 → s.fnext i = i % 255 + 1 := by
    intro i h1 h2; simp [fnext, hinit i h1 h2]; omega
  have hfp : ∀ i, 1 ≤ i → i < 256 → s.fprev i = (i + 253) % 255 + 1 := by
    intro i h1 h2; simp [fprev, hinit i h1 h2]; omega
  have hfree : ∀ t, s.IsFree t ↔ 1 ≤ t ∧ t < 256 := by
    intro t
    simp only [IsFree, hsize]
    constructor
    · rintro ⟨a, b, _⟩; omega
    · rintro ⟨a, b⟩; refine ⟨by omega, b, ?_⟩; rw [hinit t a b]; simp; omega
  refine ⟨hshape, fun k hk => ?_, fun t => ?_, fun k hk => ?_,
    fun k hk => ?_, by rw [hmt]; exact hm, fun k hk => ?_, fun t ht => ?_, ?_⟩
  · -- the only block is block 0
    have hk0 : k = 0 := by rw [hsize] at hk; omega
    subst hk0
    refine ⟨List.range' 1 255, ⟨List.nodup_range', ?_, ?_⟩, fun t => ?_, ?_, ?_, ?_⟩
    · exact linked_range _ _ (fun t h1 h2 => by rw [hfn t h1 (by omega)]; omega)
        (fun t h1 h2 => by rw [hfp t (by omega) (by omega)]; omega) 254 1 (by decide) (by decide)
    · intro h t hh ht
      have h1 : h = 1 := by rw [head?_range' 1 254] at hh; cases hh; rfl
      have h255 : t = 255 := by rw [getLast?_range' 1 254] at ht; cases ht; rfl
      subst h1; subst h255
      exact ⟨by rw [hfn 255 (by decide) (by decide)], by rw [hfp 1 (by decide) (by decide)]⟩
    · rw [List.mem_range'_1, hfree]; omega
    · simp [freeCount, hblk, Block.new]
    · intro h hh
      have : h = 1 := by rw [head?_range' 1 254] at hh; cases hh; rfl
      subst this; simp [hblk, Block.new]
    · intro t ht
      rw [List.mem_range'_1] at ht
      rw [hinit t ht.1 (by omega)]; simp only; omega
  · -- every list is empty; the Full list is the sentinel cycle `[0]`
    cases t with
    | full =>
      refine ⟨[], ?_, fun k => ?_, by simp [head, hheads.2.2], ?_⟩
      · show IsCycle s.bnext s.bprev [0]
        exact IsCycle.single.2 ⟨by simp [bnext, hblk, Block.new], by simp [bprev, hblk, Block.new]⟩
      · simp only [List.not_mem_nil, false_iff, InList, hsize, not_and]; intro h1 h2; omega
      · intro k hk; simp [cycleOf] at hk; subst hk; simp [hblk, Block.new]
    | opened =>
      refine ⟨[], IsCycle.nil, fun k => ?_, by simp [head, hheads.1], by simp [cycleOf]⟩
      simp only [List.not_mem_nil, false_iff, InList, hsize, not_and]; intro h1 h2; omega
    | closed =>
      refine ⟨[], IsCycle.nil, fun k => ?_, by simp [head, hheads.2.1], by simp [cycleOf]⟩
      simp only [List.not_mem_nil, false_iff, InList, hsize, not_and]; intro h1 h2; omega
  · have hk0 : k = 0 := by rw [hsize] at hk; omega
    subst hk0; simp [hblk, Block.new]
  · have hk0 : k = 0 := by rw [hsize] at hk; omega
    subst hk0; simp [hblk, Block.new, hmt]; omega
  · rw [hsize] at hk
    rw [hblk, ite_eq_right (by omega)]; simp [Block.new]
  · rw [hsize] at ht; rw [hnode, ite_eq_right (by omega)]
  · rw [hnode, ite_eq_left (by decide)]; rfl

theorem empty_safeInv {ordered : Bool} {maxTrial : Int} :
    (empty false ordered maxTrial).SafeInv := by
  have hshape : (empty false ordered maxTrial).Shape := empty_shape
  have hred : (empty false ordered maxTrial).reduced = false := rfl
  generalize hs : empty false ordered maxTrial = s at hshape hred
  have hnode : ∀ i, s.node i = if i < 256 then initialNode false i else default := by
    rw [← hs]; exact empty_node false ordered maxTrial
  have hsize : s.size = 256 := by rw [← hs]; rfl
  refine ⟨hred, hshape, fun P n hP hPb hw => ?_⟩
  have hb0 : (s.node 0).base = 0 := by rw [hnode 0, ite_eq_left (show (0 : Nat) < 256 by decide)]; rfl
  -- the root has no children, so only the empty path reaches a node
  cases P with
  | nil =>
    simp at hw; subst hw
    rw [hb0, hsize]; decide
  | cons c cs =>
    rw [walk_cons] at hw
    have hc0 : c ≠ 0 := fun e => hP (e ▸ List.mem_cons_self)
    have hc256 : c < 256 := hPb c List.mem_cons_self
    have hx : ixor (0 : Int) (c : Int) = (c : Int) := by
      show ixor (Int.ofNat 0) (Int.ofNat c) = Int.ofNat c; simp [ixor]
    have hc : s.child 0 c = none := by
      unfold child
      rw [baseOf_default s hred, hb0, hx, Int.toNat_natCast, hnode c, ite_eq_left hc256]
      simp only [initialNode, hc0, ↓reduceIte]
      rw [ite_eq_right]
      omega
    rw [hc] at hw; cases hw

end Cedar
end Cedarwood
