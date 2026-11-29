/-
# Basic facts

* reads after writes for every accessor of `Cedar` (`node_setNode`, `info_setInfo`, …);
* `ixor` on nonnegative integers is `Nat` XOR, and XOR with a byte is an involution;
* XOR with a byte never leaves a 256-slot block (`xor_div`, `xor_lt_size`). This is the arithmetic
  behind every `SAFETY:` comment in `src/lib.rs`: an occupied node's base points into a complete
  block, so `base ^ label` stays inside the allocated array.
-/
import Cedarwood.Model
import Cedarwood.Cycle

namespace Cedarwood

theorem getD_setIfInBounds {α} (xs : Array α) (i j : Nat) (v d : α) :
    (xs.setIfInBounds i v).getD j d = if i = j ∧ i < xs.size then v else xs.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases h : i = j
  · subst h
    rw [Array.getElem?_setIfInBounds_self]
    by_cases h' : i < xs.size <;> simp [h']
  · rw [Array.getElem?_setIfInBounds_ne h]; simp [h]

/-! ## XOR -/

@[simp] theorem ixor_ofNat (a b : Nat) : ixor (a : Int) (b : Int) = ((a ^^^ b : Nat) : Int) := rfl

@[simp] theorem ixor_zero (a : Int) : ixor a 0 = a := by
  cases a <;> simp [ixor] <;> rfl

theorem ixor_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ixor a b = ((a.toNat ^^^ b.toNat : Nat) : Int) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  rfl

theorem ixor_toNat {a : Int} (ha : 0 ≤ a) (c : Nat) : (ixor a c).toNat = a.toNat ^^^ c := by
  rw [ixor_nonneg ha (Int.natCast_nonneg c)]
  simp

theorem ixor_nonneg' {a : Int} (ha : 0 ≤ a) (c : Nat) : 0 ≤ ixor a c := by
  rw [ixor_nonneg ha (Int.natCast_nonneg c)]
  exact Int.natCast_nonneg _

theorem ixor_neg {a : Int} (ha : a < 0) (c : Nat) : ixor a c < 0 := by
  cases a with
  | ofNat a => simp only [Int.ofNat_eq_natCast] at ha; omega
  | negSucc a => exact Int.negSucc_lt_zero _

@[simp] theorem xor_xor_cancel (a c : Nat) : a ^^^ c ^^^ c = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_inj_right {a c d : Nat} (h : a ^^^ c = a ^^^ d) : c = d := by
  have := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using this

theorem xor_inj_left {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa using this

/-- XOR with a byte keeps a slot inside its 256-slot block. -/
theorem xor_div (a : Nat) {c : Nat} (hc : c < 256) : (a ^^^ c) / 256 = a / 256 := by
  have h := @Nat.xor_div_two_pow a c 8
  have hc' : c / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by simpa using hc)
  simpa [hc'] using h

/-- Slots in the same block differ by a byte. -/
theorem xor_lt_of_div_eq {a b : Nat} (h : a / 256 = b / 256) : a ^^^ b < 256 := by
  have h1 := @Nat.xor_div_two_pow a b 8
  have h2 : (a ^^^ b) / 2 ^ 8 = 0 := by rw [h1]; simp [h, Nat.xor_self]
  have := (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 8)).1 h2
  simpa using this

theorem lt_of_div_eq {a b n : Nat} (hb : b < n) (hn : n % 256 = 0) (h : a / 256 = b / 256) :
    a < n := by
  have : b / 256 < n / 256 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    have := Nat.div_add_mod n 256
    omega
  have := Nat.lt_of_div_lt_div (h ▸ this)
  exact this

/-- `base ^ label` is inside an array whose length is a multiple of 256. -/
theorem xor_lt_size {a c n : Nat} (ha : a < n) (hn : n % 256 = 0) (hc : c < 256) :
    a ^^^ c < n :=
  lt_of_div_eq ha hn (xor_div a hc)

theorem xor_lt_256 {a c : Nat} (ha : a < 256) (hc : c < 256) : a ^^^ c < 256 := by
  have := @Nat.xor_lt_two_pow a c 8
  simpa using this (by simpa using ha) (by simpa using hc)

/-! ## Reads after writes -/

namespace Cedar

section
variable (s : Cedar)

@[simp] theorem node_setNode (i j : Nat) (n : Node) :
    (s.setNode i n).node j = if i = j ∧ i < s.array.size then n else s.node j := by
  simp only [setNode, node]; exact getD_setIfInBounds ..

@[simp] theorem info_setNode (i j : Nat) (n : Node) : (s.setNode i n).info j = s.info j := rfl
@[simp] theorem blk_setNode (i j : Nat) (n : Node) : (s.setNode i n).blk j = s.blk j := rfl
@[simp] theorem rej_setNode (i j : Nat) (n : Node) : (s.setNode i n).rej j = s.rej j := rfl

@[simp] theorem info_setInfo (i j : Nat) (n : NInfo) :
    (s.setInfo i n).info j = if i = j ∧ i < s.ninfos.size then n else s.info j := by
  simp only [setInfo, info]; exact getD_setIfInBounds ..

@[simp] theorem node_setInfo (i j : Nat) (n : NInfo) : (s.setInfo i n).node j = s.node j := rfl
@[simp] theorem blk_setInfo (i j : Nat) (n : NInfo) : (s.setInfo i n).blk j = s.blk j := rfl
@[simp] theorem rej_setInfo (i j : Nat) (n : NInfo) : (s.setInfo i n).rej j = s.rej j := rfl

@[simp] theorem blk_setBlk (i j : Nat) (b : Block) :
    (s.setBlk i b).blk j = if i = j ∧ i < s.blocks.size then b else s.blk j := by
  simp only [setBlk, blk]; exact getD_setIfInBounds ..

@[simp] theorem node_setBlk (i j : Nat) (b : Block) : (s.setBlk i b).node j = s.node j := rfl
@[simp] theorem info_setBlk (i j : Nat) (b : Block) : (s.setBlk i b).info j = s.info j := rfl
@[simp] theorem rej_setBlk (i j : Nat) (b : Block) : (s.setBlk i b).rej j = s.rej j := rfl

@[simp] theorem rej_setRej (i j : Nat) (v : Int) :
    (s.setRej i v).rej j = if i = j ∧ i < s.reject.size then v else s.rej j := by
  simp only [setRej, rej]; exact getD_setIfInBounds ..

@[simp] theorem node_setRej (i j : Nat) (v : Int) : (s.setRej i v).node j = s.node j := rfl
@[simp] theorem info_setRej (i j : Nat) (v : Int) : (s.setRej i v).info j = s.info j := rfl
@[simp] theorem blk_setRej (i j : Nat) (v : Int) : (s.setRej i v).blk j = s.blk j := rfl

@[simp] theorem node_setHead (t : BlockType) (v : Int) (j : Nat) : (s.setHead t v).node j = s.node j := by
  cases t <;> rfl
@[simp] theorem info_setHead (t : BlockType) (v : Int) (j : Nat) : (s.setHead t v).info j = s.info j := by
  cases t <;> rfl
@[simp] theorem blk_setHead (t : BlockType) (v : Int) (j : Nat) : (s.setHead t v).blk j = s.blk j := by
  cases t <;> rfl
@[simp] theorem rej_setHead (t : BlockType) (v : Int) (j : Nat) : (s.setHead t v).rej j = s.rej j := by
  cases t <;> rfl

/-- The fields that no write touches. -/
structure Frame (s t : Cedar) : Prop where
  reduced : t.reduced = s.reduced
  ordered : t.ordered = s.ordered
  maxTrial : t.maxTrial = s.maxTrial
  size : t.size = s.size
  capacity : t.capacity = s.capacity
  entries : t.entries = s.entries
  arraySize : t.array.size = s.array.size
  ninfosSize : t.ninfos.size = s.ninfos.size
  blocksSize : t.blocks.size = s.blocks.size
  rejectSize : t.reject.size = s.reject.size

theorem Frame.refl : Frame s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : Cedar} (h1 : Frame s t) (h2 : Frame t u) : Frame s u :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
    h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9, h2.10.trans h1.10⟩

@[simp] theorem frame_setNode (i : Nat) (n : Node) : Frame s (s.setNode i n) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setNode], rfl, rfl, rfl⟩
@[simp] theorem frame_setInfo (i : Nat) (n : NInfo) : Frame s (s.setInfo i n) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setInfo], rfl, rfl⟩
@[simp] theorem frame_setBlk (i : Nat) (b : Block) : Frame s (s.setBlk i b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setBlk], rfl⟩
@[simp] theorem frame_setRej (i : Nat) (v : Int) : Frame s (s.setRej i v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setRej]⟩
@[simp] theorem frame_setHead (t : BlockType) (v : Int) : Frame s (s.setHead t v) := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

@[simp] theorem setNode_reduced (s : Cedar) (i : Nat) (n : Node) : (s.setNode i n).reduced = s.reduced := rfl
@[simp] theorem setInfo_reduced (s : Cedar) (i : Nat) (n : NInfo) : (s.setInfo i n).reduced = s.reduced := rfl
@[simp] theorem setBlk_reduced (s : Cedar) (i : Nat) (b : Block) : (s.setBlk i b).reduced = s.reduced := rfl
@[simp] theorem setNode_ordered (s : Cedar) (i : Nat) (n : Node) : (s.setNode i n).ordered = s.ordered := rfl
@[simp] theorem setInfo_ordered (s : Cedar) (i : Nat) (n : NInfo) : (s.setInfo i n).ordered = s.ordered := rfl
@[simp] theorem setNode_size (s : Cedar) (i : Nat) (n : Node) : (s.setNode i n).size = s.size := rfl
@[simp] theorem setInfo_size (s : Cedar) (i : Nat) (n : NInfo) : (s.setInfo i n).size = s.size := rfl
@[simp] theorem setNode_arraySize (s : Cedar) (i : Nat) (n : Node) :
    (s.setNode i n).array.size = s.array.size := by simp [setNode]
@[simp] theorem setInfo_ninfosSize (s : Cedar) (i : Nat) (n : NInfo) :
    (s.setInfo i n).ninfos.size = s.ninfos.size := by simp [setInfo]
@[simp] theorem setInfo_arraySize (s : Cedar) (i : Nat) (n : NInfo) :
    (s.setInfo i n).array.size = s.array.size := rfl
@[simp] theorem setNode_ninfosSize (s : Cedar) (i : Nat) (n : Node) :
    (s.setNode i n).ninfos.size = s.ninfos.size := rfl

@[simp] theorem baseOf_default (s : Cedar) (h : s.reduced = false) (i : Nat) :
    s.baseOf i = (s.node i).base := by simp [baseOf, h]

end Cedar
end Cedarwood
