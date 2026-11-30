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

/-! ## `push_sibling` -/

/-- Insert `a` after the first occurrence of `y`. -/
def insAfter (y a : Nat) : List Nat → List Nat
  | [] => []
  | z :: zs => if z = y then z :: a :: zs else z :: insAfter y a zs

theorem mem_insAfter {y a l : Nat} : ∀ {L : List Nat}, y ∈ L → (l ∈ insAfter y a L ↔ l = a ∨ l ∈ L)
  | [], h => absurd h List.not_mem_nil
  | z :: zs, h => by
    unfold insAfter
    by_cases hz : z = y
    · rw [ite_eq_left hz]; simp only [List.mem_cons]; constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
    · rw [ite_eq_right hz]
      have hy : y ∈ zs := by
        rcases List.mem_cons.1 h with h1 | h1
        · exact absurd h1.symm hz
        · exact h1
      simp only [List.mem_cons, mem_insAfter hy]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

theorem nodup_insAfter {y a : Nat} : ∀ {L : List Nat}, y ∈ L → L.Nodup → a ∉ L → (insAfter y a L).Nodup
  | [], h, _, _ => absurd h List.not_mem_nil
  | z :: zs, h, hnd, ha => by
    unfold insAfter
    have hz := (List.nodup_cons.1 hnd)
    by_cases hzy : z = y
    · rw [ite_eq_left hzy]
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h' => ha (List.mem_cons_of_mem z h'), hz.2⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => ha (by simp [e]), hz.1⟩
    · rw [ite_eq_right hzy]
      have hy : y ∈ zs := by
        rcases List.mem_cons.1 h with h1 | h1
        · exact absurd h1.symm hzy
        · exact h1
      refine List.nodup_cons.2 ⟨?_, nodup_insAfter hy hz.2 (fun h' => ha (List.mem_cons_of_mem z h'))⟩
      rw [mem_insAfter hy]
      rintro (h1 | h1)
      · exact ha (by simp [h1])
      · exact hz.1 h1

theorem insAfter_head (y a x : Nat) (L : List Nat) : ∃ L', insAfter y a (x :: L) = x :: L' := by
  unfold insAfter
  by_cases h : x = y
  · rw [ite_eq_left h]; exact ⟨_, rfl⟩
  · rw [ite_eq_right h]; exact ⟨_, rfl⟩

/-- Linking `a` after the member `y` of a tail. -/
theorem Tail.insAfter {s s' : Cedar} {b y a : Nat} (hy0 : a ≠ 0)
    (h1 : (s'.info (b ^^^ y)).sibling = a) (h2 : (s'.info (b ^^^ a)).sibling = (s.info (b ^^^ y)).sibling) :
    ∀ {x : Nat} {L : List Nat}, s.Tail b x L → y ∈ x :: L → (x :: L).Nodup →
      (∀ z ∈ x :: L, z ≠ y → (s'.info (b ^^^ z)).sibling = (s.info (b ^^^ z)).sibling) →
      a ∉ x :: L → ∃ L', insAfter y a (x :: L) = x :: L' ∧ s'.Tail b x L'
  | x, L, ht, hy, hnd, h3, ha => by
    by_cases hxy : x = y
    · subst hxy
      refine ⟨a :: L, by simp [Cedar.insAfter], h1, hy0, ht.retarget h2 fun w hw => ?_⟩
      exact h3 w (List.mem_cons_of_mem x hw) fun e => (List.nodup_cons.1 hnd).1 (e ▸ hw)
    · cases L with
      | nil => simp at hy; exact absurd hy.symm hxy
      | cons z zs =>
        obtain ⟨t1, t2, t3⟩ := ht
        have hy' : y ∈ z :: zs := by
          rcases List.mem_cons.1 hy with e | e
          · exact absurd e.symm hxy
          · exact e
        obtain ⟨L', hL', ht'⟩ := Tail.insAfter hy0 h1 h2 t3 hy' (List.nodup_cons.1 hnd).2
          (fun w hw => h3 w (List.mem_cons_of_mem x hw)) (fun h' => ha (List.mem_cons_of_mem x h'))
        refine ⟨z :: L', ?_, ?_, t2, ht'⟩
        · show (if x = y then x :: a :: z :: zs else x :: Cedar.insAfter y a (z :: zs)) = x :: z :: L'
          rw [ite_eq_right hxy, hL']
        · rw [h3 x List.mem_cons_self hxy]; exact t1

theorem seekLink_succ (s : Cedar) (base : Int) (label fuel : Nat) (c : Link) :
    s.seekLink base label (fuel + 1) c =
      if s.ordered && s.readLink (.sib (ixor base (s.readLink c)).toNat) != 0 &&
          s.readLink (.sib (ixor base (s.readLink c)).toNat) < label then
        s.seekLink base label fuel (.sib (ixor base (s.readLink c)).toNat)
      else .sib (ixor base (s.readLink c)).toNat := rfl

/-- `push_sibling`'s search stops at the `sibling` link of a chain member. -/
theorem seekLink_mem {s : Cedar} {b label : Nat} :
    ∀ (fuel x : Nat) (L : List Nat) (c : Link), s.Tail b x L → s.readLink c = x →
      ∃ y ∈ x :: L, s.seekLink (b : Int) label (fuel + 1) c = .sib (b ^^^ y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x L c _ hc
    refine ⟨x, List.mem_cons_self, ?_⟩
    rw [seekLink_succ, hc, ixor_ofNat, Int.toNat_natCast]
    by_cases hcond : (s.ordered && s.readLink (.sib (b ^^^ x)) != 0 && s.readLink (.sib (b ^^^ x)) < label) = true
    · rw [ite_eq_left hcond]; rfl
    · rw [ite_eq_right hcond]
  | succ fuel ih =>
    intro x L c ht hc
    rw [seekLink_succ, hc, ixor_ofNat, Int.toNat_natCast]
    by_cases hcond : (s.ordered && s.readLink (.sib (b ^^^ x)) != 0 && s.readLink (.sib (b ^^^ x)) < label) = true
    · rw [ite_eq_left hcond]
      cases L with
      | nil =>
        have : (s.info (b ^^^ x)).sibling = 0 := ht
        simp [this] at hcond
      | cons y ys =>
        obtain ⟨t1, _, t3⟩ := ht
        obtain ⟨z, hz, heq⟩ := ih y ys (.sib (b ^^^ x)) t3 (by rw [readLink_sib, t1])
        exact ⟨z, List.mem_cons_of_mem x hz, heq⟩
    · rw [ite_eq_right hcond]; exact ⟨x, List.mem_cons_self, rfl⟩

/-- **`push_sibling(from, base, label, true)`** on a node with chain `c0 :: rest`: the new chain
is the old one with `label` inserted (at the front, or after some member), and only the inserted
link and the new slot's `sibling` field change. -/
theorem pushSibling_spec {s : Cedar} {frm b label : Nat} {rest : List Nat}
    (hsz : ∀ z, z < 256 → b ^^^ z < s.ninfos.size) (hfrm : frm < s.ninfos.size)
    (ht : s.Tail b (s.info frm).child rest) (hnd : ((s.info frm).child :: rest).Nodup)
    (h256 : ∀ z ∈ (s.info frm).child :: rest, z < 256) (hl : label < 256)
    (hnl : label ∉ (s.info frm).child :: rest) :
    let s' := s.pushSibling frm (b : Int) label true
    (∃ rest', s'.Tail b (s'.info frm).child rest' ∧ ((s'.info frm).child :: rest').Nodup ∧
      ∀ l, l ∈ (s'.info frm).child :: rest' ↔ l = label ∨ l ∈ (s.info frm).child :: rest) ∧
    (∀ t, t ≠ frm → (s'.info t).child = (s.info t).child) ∧
    (∀ t, (∀ z, (z = label ∨ z ∈ (s.info frm).child :: rest) → t ≠ b ^^^ z) →
      (s'.info t).sibling = (s.info t).sibling) ∧
    (∃ i v j w, s' = (s.setInfo i v).setInfo j w) := by
  intro s'
  generalize hc0 : (s.info frm).child = c0 at ht hnd h256 hnl
  have hls := hsz label hl
  have hunf : s' = s.pushSibling frm (b : Int) label true := rfl
  by_cases hk : (if s.ordered then decide (label > c0) else c0 == 0) = true
  · -- insert after a member `y`
    obtain ⟨y, hy, hseek⟩ := seekLink_mem (label := label) 256 c0 rest (.child frm) ht (by rw [readLink_child, hc0])
    have hl0 : label ≠ 0 := by
      intro h0
      by_cases ho : s.ordered = true
      · rw [ite_eq_left ho] at hk; simp [h0] at hk
      · rw [ite_eq_right ho] at hk; simp at hk; exact hnl (by rw [h0, hk]; exact List.mem_cons_self)
    have hyl : y ≠ label := fun e => hnl (e ▸ hy)
    have hys := hsz y (h256 y hy)
    have heq : s' = (s.setSibling (b ^^^ y) label).setSibling (b ^^^ label) (s.info (b ^^^ y)).sibling := by
      rw [hunf]
      simp only [pushSibling, hc0, Bool.true_and, hk, ↓reduceIte, hseek, readLink_sib, writeLink_sib,
        ixor_ofNat, Int.toNat_natCast]
    have hls' : b ^^^ label < (s.setSibling (b ^^^ y) label).ninfos.size := by simpa [setSibling] using hls
    have hne : b ^^^ y ≠ b ^^^ label := fun e => hyl (xor_inj_right e)
    rw [heq]
    obtain ⟨L', hL', ht'⟩ := Tail.insAfter (s := s)
      (s' := (s.setSibling (b ^^^ y) label).setSibling (b ^^^ label) (s.info (b ^^^ y)).sibling)
      (y := y) (a := label) hl0
      (by rw [sibling_setSibling _ hls', ite_eq_right hne, sibling_setSibling _ hys, ite_eq_left rfl])
      (by rw [sibling_setSibling _ hls', ite_eq_left rfl]) ht hy hnd
      (fun z hz hzy => by
        have hzl : b ^^^ z ≠ b ^^^ label := fun e => hnl ((xor_inj_right e) ▸ hz)
        rw [sibling_setSibling _ hls', ite_eq_right hzl,
          sibling_setSibling _ hys, ite_eq_right (fun e => hzy (xor_inj_right e))]) hnl
    refine ⟨⟨L', ?_, ?_, fun l => ?_⟩, fun t _ => ?_, fun t htz => ?_, ⟨_, _, _, _, rfl⟩⟩
    · rw [child_setSibling, child_setSibling, hc0]; exact ht'
    · rw [child_setSibling, child_setSibling, hc0, ← hL']; exact nodup_insAfter hy hnd hnl
    · rw [child_setSibling, child_setSibling, hc0, ← hL', mem_insAfter hy]
    · rw [child_setSibling, child_setSibling]
    · rw [sibling_setSibling _ hls', ite_eq_right (htz label (Or.inl rfl)), sibling_setSibling _ hys,
        ite_eq_right (htz y (Or.inr hy))]
  · -- insert at the front
    have hc00 : c0 ≠ 0 := by
      intro h0
      by_cases ho : s.ordered = true
      · rw [ite_eq_left ho] at hk; simp at hk
        exact hnl (by rw [show label = 0 by omega, ← h0]; exact List.mem_cons_self)
      · rw [ite_eq_right ho] at hk; simp [h0] at hk
    have heq : s' = (s.setChild frm label).setSibling (b ^^^ label) c0 := by
      rw [hunf]
      have hk' : (if s.ordered = true then decide (label > c0) else c0 == 0) = false :=
        Bool.eq_false_iff.mpr hk
      simp only [pushSibling, hc0, Bool.true_and, hk', Bool.false_eq_true, ↓reduceIte, readLink_child,
        writeLink_child, ixor_ofNat, Int.toNat_natCast]
    rw [heq]
    have hls' : b ^^^ label < (s.setChild frm label).ninfos.size := by simpa [setChild] using hls
    refine ⟨⟨c0 :: rest, ⟨?_, hc00, ?_⟩, ?_, fun l => ?_⟩, fun t htf => ?_, fun t htz => ?_, ⟨_, _, _, _, rfl⟩⟩
    · rw [child_setSibling, child_setChild _ hfrm, ite_eq_left rfl, sibling_setSibling _ hls', ite_eq_left rfl]
    · refine ht.congr fun z hz => ?_
      rw [sibling_setSibling _ hls', ite_eq_right, sibling_setChild]
      intro e; exact hnl (xor_inj_right e ▸ hz)
    · rw [child_setSibling, child_setChild _ hfrm, ite_eq_left rfl]
      exact List.nodup_cons.2 ⟨hnl, hnd⟩
    · rw [child_setSibling, child_setChild _ hfrm, ite_eq_left rfl]; simp
    · rw [child_setSibling, child_setChild _ hfrm, ite_eq_right htf]
    · rw [sibling_setSibling _ hls', ite_eq_right (htz label (Or.inl rfl)), sibling_setChild]

/-- **`push_sibling(from, base, label, false)`** on a node without children (child label `0`): the
chain becomes `[label]`. -/
theorem pushSibling_first {s : Cedar} {frm b label : Nat} (hsz : b ^^^ label < s.ninfos.size)
    (hfrm : frm < s.ninfos.size) (h0 : (s.info frm).child = 0) :
    let s' := s.pushSibling frm (b : Int) label false
    (s'.info frm).child = label ∧ (s'.info (b ^^^ label)).sibling = 0 ∧
    (∀ t, t ≠ frm → (s'.info t).child = (s.info t).child) ∧
    (∀ t, t ≠ b ^^^ label → (s'.info t).sibling = (s.info t).sibling) ∧
    (∃ i v j w, s' = (s.setInfo i v).setInfo j w) := by
  intro s'
  have heq : s' = (s.setChild frm label).setSibling (b ^^^ label) 0 := by
    show s.pushSibling frm (b : Int) label false = _
    simp only [pushSibling, Bool.false_and, Bool.false_eq_true, ↓reduceIte, readLink_child, h0,
      writeLink_child, ixor_ofNat, Int.toNat_natCast]
  rw [heq]
  have hls' : b ^^^ label < (s.setChild frm label).ninfos.size := by simpa [setChild] using hsz
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_, ⟨_, _, _, _, rfl⟩⟩
  · rw [child_setSibling, child_setChild _ hfrm, ite_eq_left rfl]
  · rw [sibling_setSibling _ hls', ite_eq_left rfl]
  · rw [child_setSibling, child_setChild _ hfrm, ite_eq_right ht]
  · rw [sibling_setSibling _ hls', ite_eq_right ht, sibling_setChild]

end Cedar
end Cedarwood
