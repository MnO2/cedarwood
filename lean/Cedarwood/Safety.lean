/-
# The unchecked indexing in `find`

`Cedar::find` reads `array[from]` and `array[base(from) ^ label]` with `get_unchecked`. Its
`SAFETY:` comment argues that a reachable branch's base lies inside a complete 256-slot block, so
the XOR with a byte stays inside the array. `find_safe` proves exactly that, from the invariant
`SafeInv`: every node reachable by a key without `0x00` (a branch node, never a terminal) has a
base in `0 .. size`, and `size` is a multiple of 256 that fits in the array.

`SafeInv` is part of what `validate_loaded_state` checks for every reachable branch node ("base is
outside active nodes"), so the theorem also covers tries loaded from untrusted bytes.
-/
import Cedarwood.Query
import Cedarwood.Alloc

namespace Cedarwood
namespace Cedar

/-- Keys are byte strings. -/
def Bytes (key : List Nat) : Prop := ∀ c ∈ key, c < 256

/-- The invariant the unchecked lookups rely on. -/
structure SafeInv (s : Cedar) : Prop where
  reduced : s.reduced = false
  shape : s.Shape
  bases : ∀ (P : List Nat) (n : Nat), 0 ∉ P → Bytes P → s.walk 0 P = some n →
    0 ≤ (s.node n).base ∧ (s.node n).base.toNat < s.size

/-- Every unchecked access of `find` along `key`, starting at node `n`, is in bounds, and the
`i32 → usize` conversions are of nonnegative values. -/
def FindSafe (s : Cedar) : List Nat → Nat → Prop
  | [], _ => True
  | c :: cs, n =>
    n < s.array.size ∧ 0 ≤ s.baseOf n ∧ 0 ≤ ixor (s.baseOf n) c ∧
      (ixor (s.baseOf n) c).toNat < s.array.size ∧
      ∀ t, s.child n c = some t → FindSafe s cs t

/-- **The `unsafe` lookups in `find` are sound**: for every byte key without `0x00` (exactly the
keys `find` is called with), every slot read is inside the array and every index conversion is
of a nonnegative value. -/
theorem find_safe {s : Cedar} (h : s.SafeInv) {key : List Nat} (hk : 0 ∉ key) (hb : Bytes key) :
    s.FindSafe key 0 := by
  have hsh := h.shape
  suffices ∀ (Q P : List Nat) (n : Nat), 0 ∉ P → Bytes P → 0 ∉ Q → Bytes Q → s.walk 0 P = some n →
      n < s.size → s.FindSafe Q n from
    this key [] 0 (by simp) (by simp [Bytes]) hk hb rfl (Nat.lt_of_lt_of_le (by decide) hsh.sizeLo)
  intro Q
  induction Q with
  | nil => intro _ _ _ _ _ _ _ _; trivial
  | cons c cs ih =>
    intro P n hP hPb hQ hQb hw hn
    have hc : c ≠ 0 := fun e => hQ (e ▸ List.mem_cons_self)
    have hc256 : c < 256 := hQb c List.mem_cons_self
    have hcs : 0 ∉ cs := fun e => hQ (List.mem_cons_of_mem c e)
    have hcsb : Bytes cs := fun d hd => hQb d (List.mem_cons_of_mem c hd)
    have hbn := h.bases P n hP hPb hw
    have hbase : s.baseOf n = (s.node n).base := baseOf_default s h.reduced n
    have hlt : (s.node n).base.toNat ^^^ c < s.size := xor_lt_size hbn.2 hsh.sizeMod hc256
    refine ⟨hsh.lt_array hn, by rw [hbase]; exact hbn.1, by rw [hbase]; exact ixor_nonneg' hbn.1 c, ?_, ?_⟩
    · rw [hbase, ixor_toNat hbn.1]; exact hsh.lt_array hlt
    · intro t ht
      have ht' : t = (s.node n).base.toNat ^^^ c := by
        rw [child_eq ht, hbase, ixor_toNat hbn.1]
      refine ih (P ++ [c]) t (by simp [hP, Ne.symm hc]) (fun d hd => ?_) hcs hcsb
        (by rw [walk_snoc, hw]; simpa using ht) (ht' ▸ hlt)
      simp at hd; rcases hd with hd | hd
      · exact hPb d hd
      · exact hd ▸ hc256

/-- The lookups of `exact_match_search`, `erase` and the prefix step of `common_prefix_predict`
all go through `find` with such a key. -/
theorem exactMatch_safe {s : Cedar} (h : s.SafeInv) {key : List Nat} (hk : ValidKey key) (hb : Bytes key) :
    s.FindSafe key 0 :=
  find_safe h hk.2 hb

end Cedar
end Cedarwood
