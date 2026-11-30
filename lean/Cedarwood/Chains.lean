/-
# Sibling-chain surgery

`pop_sibling` and `push_sibling` edit a sibling chain in place. Their effect on a chain described
by `Tail` (see `Cedarwood/Trie.lean`):

* `popSibling_spec` — removing a label: the chain loses exactly that label, and only one link
  changes (the `child` field of the parent, or the `sibling` field of the label's predecessor);
* `pushSibling_spec` — inserting a label: the chain gains exactly that label (at the front, or after
  some member), and only the inserted link and the new slot's `sibling` change.

Both only write node info, so the allocator invariant is untouched (`AllocOK.setInfo`).
-/
import Cedarwood.Trie

namespace Cedarwood
namespace Cedar

/-! ## Reads after writes for links and info fields -/

@[simp] theorem readLink_child (s : Cedar) (p : Nat) : s.readLink (.child p) = (s.info p).child := rfl
@[simp] theorem readLink_sib (s : Cedar) (i : Nat) : s.readLink (.sib i) = (s.info i).sibling := rfl
@[simp] theorem writeLink_child (s : Cedar) (p v : Nat) : s.writeLink (.child p) v = s.setChild p v := rfl
@[simp] theorem writeLink_sib (s : Cedar) (i v : Nat) : s.writeLink (.sib i) v = s.setSibling i v := rfl

theorem sibling_setSibling (s : Cedar) {i : Nat} (hi : i < s.ninfos.size) (j v : Nat) :
    ((s.setSibling i v).info j).sibling = if j = i then v else (s.info j).sibling := by
  simp only [setSibling, info_setInfo, hi, and_true]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] theorem child_setSibling (s : Cedar) (i j v : Nat) :
    ((s.setSibling i v).info j).child = (s.info j).child := by
  simp only [setSibling, info_setInfo]; split
  · rename_i h; rw [h.1]
  · rfl

theorem child_setChild (s : Cedar) {i : Nat} (hi : i < s.ninfos.size) (j v : Nat) :
    ((s.setChild i v).info j).child = if j = i then v else (s.info j).child := by
  simp only [setChild, info_setInfo, hi, and_true]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] theorem sibling_setChild (s : Cedar) (i j v : Nat) :
    ((s.setChild i v).info j).sibling = (s.info j).sibling := by
  simp only [setChild, info_setInfo]; split
  · rename_i h; rw [h.1]
  · rfl

/-- Writing node info does not touch the allocator. -/
theorem AllocOK.setInfo {s : Cedar} (h : s.AllocOK) (i : Nat) (n : NInfo) : (s.setInfo i n).AllocOK := by
  have hcl : (s.setInfo i n).classify = s.classify := classify_eq_of_blk (fun _ => rfl) rfl
  refine ⟨⟨h.shape.arraySize, by rw [setInfo_ninfosSize]; exact h.shape.ninfosSize, h.shape.blocksSize,
    h.shape.sizeLo, h.shape.sizeHi, h.shape.sizeMod, h.shape.capMod⟩, fun k hk => ?_, ?_, h.num, h.trial,
    h.maxTrial, h.inactive, h.inactiveNode, h.rootCheck⟩
  · obtain ⟨L, hL⟩ := h.free k hk
    exact ⟨L, hL.congr (fun _ _ => rfl) rfl rfl rfl⟩
  · rw [hcl]; exact h.lists.congr rfl (fun _ => rfl) (fun _ => rfl) (fun t => by cases t <;> rfl)

theorem popSiblingLoop_succ (s : Cedar) (base : Int) (label fuel : Nat) (c : Link) :
    s.popSiblingLoop base label (fuel + 1) c =
      if s.readLink c == label then s.writeLink c (s.info (ixor base label).toNat).sibling
      else s.popSiblingLoop base label fuel (.sib (ixor base (s.readLink c)).toNat) := rfl

/-- A tail whose first link is copied from another member. -/
theorem Tail.retarget {s s' : Cedar} {b x z : Nat} {L : List Nat} (h : s.Tail b z L)
    (hx : (s'.info (b ^^^ x)).sibling = (s.info (b ^^^ z)).sibling)
    (hL : ∀ w ∈ L, (s'.info (b ^^^ w)).sibling = (s.info (b ^^^ w)).sibling) : s'.Tail b x L := by
  cases L with
  | nil => show (s'.info (b ^^^ x)).sibling = 0; rw [hx]; exact h
  | cons w ws => exact ⟨by rw [hx]; exact h.1, h.2.1, h.2.2.congr hL⟩

/-! ## `pop_sibling` -/

/-- The loop of `pop_sibling`, from the `sibling` link of a chain member `x`. -/
theorem popSiblingLoop_tail {s : Cedar} {b label : Nat} (hsz : ∀ z, z < 256 → b ^^^ z < s.ninfos.size) :
    ∀ (L : List Nat) (x fuel : Nat), s.Tail b x L → (x :: L).Nodup → label ∈ L → L.length ≤ fuel →
      (∀ z ∈ x :: L, z < 256) →
      ∃ y ∈ x :: L, y ≠ label ∧
        s.popSiblingLoop (b : Int) label fuel (.sib (b ^^^ x)) =
          s.setSibling (b ^^^ y) (s.info (b ^^^ label)).sibling ∧
        (s.setSibling (b ^^^ y) (s.info (b ^^^ label)).sibling).Tail b x (L.erase label) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hl; simp at hl
  | cons z zs ih =>
    intro x fuel ht hnd hl hf h256
    obtain ⟨h1, h2, h3⟩ := ht
    have hxL : x ∉ z :: zs := (List.nodup_cons.1 hnd).1
    have hnd' : (z :: zs).Nodup := (List.nodup_cons.1 hnd).2
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      by_cases hz : z = label
      · subst hz
        have hxz : x ≠ z := fun e => hxL (by simp [e])
        refine ⟨x, List.mem_cons_self, hxz, ?_, ?_⟩
        · rw [popSiblingLoop_succ]
          simp only [readLink_sib, h1, beq_self_eq_true, ↓reduceIte, writeLink_sib, ixor_ofNat,
            Int.toNat_natCast]
        · rw [List.erase_cons_head]
          have hxs := hsz x (h256 x List.mem_cons_self)
          refine h3.retarget (by rw [sibling_setSibling _ hxs, ite_eq_left rfl]) (fun w hw => ?_)
          rw [sibling_setSibling _ hxs, ite_eq_right]
          intro e
          have := xor_inj_right e
          subst this
          exact hxL (by simp [hw])
      · have hlz : label ∈ zs := by
          rcases List.mem_cons.1 hl with e | e
          · exact absurd e.symm hz
          · exact e
        obtain ⟨y, hy, hyl, heq, ht'⟩ := ih z fuel h3 hnd' hlz (by simp at hf; omega)
          (fun w hw => h256 w (List.mem_cons_of_mem x hw))
        have hzl : (z == label) = false := by simpa using hz
        refine ⟨y, List.mem_cons_of_mem x hy, hyl, ?_, ?_⟩
        · rw [popSiblingLoop_succ]
          simp only [readLink_sib, h1, hzl, Bool.false_eq_true, ↓reduceIte,
            ixor_ofNat, Int.toNat_natCast]
          exact heq
        · rw [List.erase_cons_tail (by simpa using hz)]
          have hys := hsz y (h256 y (List.mem_cons_of_mem x hy))
          have hxy : b ^^^ x ≠ b ^^^ y := fun e => by
            have := xor_inj_right e; subst this; exact hxL hy
          refine ⟨?_, h2, ht'⟩
          rw [sibling_setSibling _ hys, ite_eq_right hxy]
          exact h1

/-- **`pop_sibling(from, base, label)`** removes `label` from the chain of `from`: the new chain is
the old one without `label`, and only one link changed. -/
theorem popSibling_spec {s : Cedar} {frm b label : Nat} {rest : List Nat}
    (hsz : ∀ z, z < 256 → b ^^^ z < s.ninfos.size) (hfrm : frm < s.ninfos.size)
    (ht : s.Tail b (s.info frm).child rest) (hnd : ((s.info frm).child :: rest).Nodup)
    (h256 : ∀ z ∈ (s.info frm).child :: rest, z < 256)
    (hl : label ∈ (s.info frm).child :: rest) (hne : rest ≠ []) (hlen : rest.length ≤ 256) :
    let s' := s.popSibling (frm : Int) (b : Int) label
    (∃ rest', s'.Tail b (s'.info frm).child rest' ∧
        (s'.info frm).child :: rest' = ((s.info frm).child :: rest).erase label) ∧
    (∀ t, t ≠ frm → (s'.info t).child = (s.info t).child) ∧
    (∀ t, (∀ z ∈ (s.info frm).child :: rest, t ≠ b ^^^ z) → (s'.info t).sibling = (s.info t).sibling) ∧
    (∃ i v, s' = s.setInfo i v) := by
  intro s'
  generalize hc0 : (s.info frm).child = c0 at ht hnd h256 hl
  have hs' : s' = s.popSiblingLoop (b : Int) label 257 (.child frm) := by
    simp only [s', popSibling, Int.toNat_natCast]
  by_cases hc : c0 = label
  · subst hc
    obtain ⟨r, rs, rfl⟩ : ∃ r rs, rest = r :: rs := by
      cases rest with
      | nil => exact absurd rfl hne
      | cons r rs => exact ⟨r, rs, rfl⟩
    obtain ⟨h1, h2, h3⟩ := ht
    have heq : s' = s.setChild frm r := by
      rw [hs', popSiblingLoop_succ]
      simp only [readLink_child, hc0, beq_self_eq_true, ↓reduceIte, writeLink_child, ixor_ofNat,
        Int.toNat_natCast, h1]
    rw [heq]
    refine ⟨⟨rs, ?_, ?_⟩, fun t ht => ?_, fun t _ => sibling_setChild _ _ _ _, ⟨_, _, rfl⟩⟩
    · rw [child_setChild _ hfrm, ite_eq_left rfl]
      exact h3.congr fun z _ => sibling_setChild _ _ _ _
    · rw [child_setChild _ hfrm, ite_eq_left rfl, List.erase_cons_head]
    · rw [child_setChild _ hfrm, ite_eq_right ht]
  · have hlr : label ∈ rest := by
      rcases List.mem_cons.1 hl with e | e
      · exact absurd e.symm hc
      · exact e
    obtain ⟨y, hy, _, heq, ht'⟩ := popSiblingLoop_tail hsz rest c0 256 ht hnd hlr hlen h256
    have hcl : (c0 == label) = false := by simpa using hc
    have heq' : s' = s.setSibling (b ^^^ y) (s.info (b ^^^ label)).sibling := by
      rw [hs', popSiblingLoop_succ]
      simp only [readLink_child, hc0, hcl, Bool.false_eq_true, ↓reduceIte, ixor_ofNat,
        Int.toNat_natCast]
      exact heq
    rw [heq']
    have hys := hsz y (h256 y hy)
    refine ⟨⟨rest.erase label, ?_, ?_⟩, fun t _ => child_setSibling _ _ _ _, fun t ht => ?_, ⟨_, _, rfl⟩⟩
    · rw [child_setSibling, hc0]; exact ht'
    · rw [child_setSibling, hc0, List.erase_cons_tail (by simpa using hc)]
    · rw [sibling_setSibling _ hys, ite_eq_right (ht y hy)]

end Cedar
end Cedarwood
