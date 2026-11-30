/-
# Mutations that do not restructure the trie

* `updateBytes_overwrite` — updating a key that is already stored rewrites exactly its terminal
  value: the new `contents` is the old one with that key's value replaced, the entry count is
  unchanged, and the allocator invariant is preserved (nothing is allocated or freed).
* `eraseBytes_absent` — erasing a key that is not stored reports `false` and leaves the state
  unchanged; `eraseBytes_result` — `erase` reports `true` exactly when the key is stored.
* `updateBytes_invalid` — invalid input is rejected without touching the state.

Insertion of a new key (which may relocate sibling sets) and the deletion cascade are covered by
the differential test, not by these theorems; see `docs/verification.md`.
-/
import Cedarwood.Safety

namespace Cedarwood
namespace Cedar

variable {s : Cedar}

/-- `follow` along an existing edge changes nothing. -/
theorem follow_existing (hr : s.reduced = false) {n c t : Nat} (hb : 0 ≤ (s.node n).base)
    (ht : s.child n c = some t) : s.follow n c = (s, (t : Int)) := by
  have hck := child_check ht
  have heq := child_eq ht
  rw [baseOf_default s hr] at heq
  have hx : 0 ≤ ixor (s.node n).base c := ixor_nonneg' hb c
  have hxt : ixor (s.node n).base c = t := by rw [heq, Int.toNat_of_nonneg hx]
  unfold follow
  rw [baseOf_default s hr]
  have h1 : ¬ ((s.node n).base < 0 || decide ((s.node (ixor (s.node n).base c).toNat).check < 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨by omega, ?_⟩
    rw [← heq, hck]; omega
  rw [ite_eq_right h1]
  simp only [hxt, Int.toNat_natCast, hck, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- Walking an existing 0-free path with `updateLoop` changes nothing. -/
theorem updateLoop_existing (h : s.SafeInv) :
    ∀ (Q P : List Nat) (n t : Nat), 0 ∉ P → Bytes P → 0 ∉ Q → Bytes Q → s.walk 0 P = some n →
      s.walk n Q = some t → updateLoop Q s n = (s, t) := by
  intro Q
  induction Q with
  | nil => intro P n t _ _ _ _ _ hQ; simp at hQ; subst hQ; rfl
  | cons c cs ih =>
    intro P n t hP hPb hQ hQb hwP hwQ
    rw [walk_cons] at hwQ
    cases hch : s.child n c with
    | none => simp [hch] at hwQ
    | some m =>
      simp only [hch, Option.bind_some] at hwQ
      have hc : c ≠ 0 := fun e => hQ (e ▸ List.mem_cons_self)
      have hbn := h.bases P n hP hPb hwP
      unfold updateLoop
      simp only [h.reduced, Bool.false_eq_true, ↓reduceIte]
      rw [follow_existing h.reduced hbn.1 hch]
      simp only [Int.toNat_natCast]
      exact ih (P ++ [c]) m t (by simp [hP, Ne.symm hc])
        (fun d hd => by simp at hd; rcases hd with hd | hd; exact hPb d hd; exact hd ▸ hQb c List.mem_cons_self)
        (fun e => hQ (List.mem_cons_of_mem c e)) (fun d hd => hQb d (List.mem_cons_of_mem c hd))
        (by rw [walk_snoc, hwP]; simpa using hch) hwQ

/-- The terminal child of a stored key, and how `contents` reads it. -/
theorem contents_some {key : List Nat} {v : Int} (hc : s.contents key = some v) :
    ValidKey key ∧ ∃ n, s.walk 0 key = some n ∧ (s.node (s.baseOf n).toNat).check = n ∧
      (s.node (s.baseOf n).toNat).base = v ∧ v ≠ NO_VALUE := by
  unfold contents at hc
  split at hc
  · rename_i hv
    cases hw : s.walk 0 key with
    | none => simp [hw] at hc
    | some n =>
      simp only [hw, Option.bind_some, termValue] at hc
      split at hc
      · rename_i hh; cases hc; exact ⟨hv, n, rfl, hh.1, rfl, hh.2⟩
      · cases hc
  · cases hc

/-- The terminal slot of a stored key is only reachable through the label `0`. -/
theorem ne_terminal {n t m c m' : Nat} (hb : 0 ≤ (s.node n).base) (ht : t = (s.node n).base.toNat)
    (hck : (s.node t).check = n) (hr : s.reduced = false) (hc : c ≠ 0) (hch : s.child m c = some m') :
    m' ≠ t := by
  intro e
  subst e
  have h1 := child_check hch
  rw [hck] at h1
  have hmn : m = n := by omega
  subst hmn
  have h2 := child_eq hch
  rw [baseOf_default s hr, ixor_toNat hb] at h2
  exact hc (xor_inj_right (h2.symm.trans (by rw [ht, Nat.xor_zero])))

/-- Writing the value of the terminal of a stored key changes exactly that key's value. -/
theorem contents_setBase_terminal (hr : s.reduced = false) (hroot : (s.node 0).check = -1)
    {key : List Nat} {n : Nat} (hk : ValidKey key) (hw : s.walk 0 key = some n)
    (hb : 0 ≤ (s.node n).base) (hck : (s.node (s.node n).base.toNat).check = n)
    (htarr : (s.node n).base.toNat < s.array.size) {v : Int} (hv : v ≠ NO_VALUE) (k : List Nat) :
    (s.setBase (s.node n).base.toNat v).contents k = if k = key then some v else s.contents k := by
  generalize ht : (s.node n).base.toNat = t at hck htarr ⊢
  have hnode : ∀ j, (s.setBase t v).node j = if j = t then { s.node t with base := v } else s.node j := by
    intro j; simp only [node_setBase, htarr, and_true]; by_cases h : t = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hchk : ∀ j, ((s.setBase t v).node j).check = (s.node j).check := by
    intro j; rw [hnode]; split
    · rename_i h; rw [h]
    · rfl
  have hbase : ∀ j, j ≠ t → ((s.setBase t v).node j).base = (s.node j).base := by
    intro j hj; rw [hnode, ite_eq_right hj]
  have hr' : (s.setBase t v).reduced = false := hr
  have ht0 : t ≠ 0 := by intro e; subst e; rw [hroot] at hck; omega
  have hchild : ∀ m c, m ≠ t → (s.setBase t v).child m c = s.child m c := by
    intro m c hm
    simp only [child, baseOf_default _ hr', baseOf_default s hr, hbase m hm, hchk]
  have hwalk : ∀ (Q : List Nat) (m : Nat), m ≠ t → 0 ∉ Q → (s.setBase t v).walk m Q = s.walk m Q := by
    intro Q
    induction Q with
    | nil => intro _ _ _; rfl
    | cons c cs ih =>
      intro m hm hQ
      rw [walk_cons, walk_cons, hchild m c hm]
      cases hch : s.child m c with
      | none => rfl
      | some m' =>
        simp only [Option.bind_some]
        exact ih m' (ne_terminal hb ht.symm hck hr (fun e => hQ (e ▸ List.mem_cons_self)) hch)
          (fun e => hQ (List.mem_cons_of_mem c e))
  have hn0 : n ≠ t := by
    intro e
    -- `check n = n` would make `n` its own parent on its path
    have hkne : key ≠ [] := hk.1
    obtain ⟨P, c, hPc⟩ : ∃ P c, key = P ++ [c] := ⟨key.dropLast, key.getLast hkne,
      (List.dropLast_concat_getLast hkne).symm⟩
    rw [hPc, walk_snoc] at hw
    cases hwP : s.walk 0 P with
    | none => simp [hwP] at hw
    | some p =>
      simp only [hwP, Option.bind_some] at hw
      have := child_check hw
      rw [e, hck] at this
      have hpn : p = n := by omega
      subst hpn
      have := walk_inj hroot P hwP (by rw [walk_snoc, hwP]; simpa using hw)
      simp at this
  have hterm : ∀ m, m ≠ t → (s.setBase t v).termValue m = if m = n then some v else s.termValue m := by
    intro m hm
    unfold termValue
    rw [baseOf_default _ hr', baseOf_default s hr, hbase m hm]
    by_cases hmn : m = n
    · rw [ite_eq_left hmn]
      have hbm : (s.node m).base.toNat = t := by rw [hmn]; exact ht
      rw [hbm, hnode, ite_eq_left rfl]
      simp only
      rw [hck, hmn]
      simp [hv]
    · rw [ite_eq_right hmn, hnode]
      by_cases hbt : (s.node m).base.toNat = t
      · rw [ite_eq_left hbt]; simp only; rw [hbt, hck]
        have : (n : Int) ≠ m := by exact_mod_cast Ne.symm hmn
        simp [this]
      · rw [ite_eq_right hbt]
  unfold contents
  by_cases hvk : ValidKey k
  · rw [ite_eq_left hvk, ite_eq_left hvk, hwalk k 0 (Ne.symm ht0) hvk.2]
    cases hwk : s.walk 0 k with
    | none =>
      simp only [Option.bind_none]
      split
      · rename_i hkk; subst hkk; rw [hw] at hwk; cases hwk
      · rfl
    | some m =>
      simp only [Option.bind_some]
      have hmt : m ≠ t := by
        intro e
        -- a 0-free walk from the root never reaches the terminal
        have hkne : k ≠ [] := hvk.1
        obtain ⟨P, c, hPc⟩ : ∃ P c, k = P ++ [c] := ⟨k.dropLast, k.getLast hkne,
          (List.dropLast_concat_getLast hkne).symm⟩
        rw [hPc, walk_snoc] at hwk
        cases hwP : s.walk 0 P with
        | none => simp [hwP] at hwk
        | some p =>
          simp only [hwP, Option.bind_some] at hwk
          have hc : c ≠ 0 := fun e' => hvk.2 (by rw [hPc]; simp [e'])
          exact ne_terminal hb ht.symm hck hr hc hwk e
      rw [hterm m hmt]
      by_cases hmn : m = n
      · subst hmn
        have := walk_inj hroot k hwk hw
        simp [this]
      · rw [ite_eq_right hmn]
        have : k ≠ key := by intro e; subst e; rw [hw] at hwk; cases hwk; exact hmn rfl
        rw [ite_eq_right this]
  · rw [ite_eq_right hvk, ite_eq_right hvk]
    split
    · rename_i hkk; subst hkk; exact absurd hk hvk
    · rfl

/-- A write to the `base` of an occupied slot does not disturb the allocator. -/
theorem allocOK_setBase {s : Cedar} (ha : s.AllocOK) {t : Nat} (ht : ¬ s.IsFree t) (hts : t < s.size)
    (ht0 : t ≠ 0) (v : Int) : (s.setBase t v).AllocOK := by
  have hsh := ha.shape
  have hta : t < s.array.size := hsh.lt_array hts
  have hnode : ∀ j, (s.setBase t v).node j = if j = t then { s.node t with base := v } else s.node j := by
    intro j; simp only [node_setBase, hta, and_true]; by_cases h : t = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hf : s.Frame (s.setBase t v) := frame_setBase _ _ _
  have hchk : ∀ j, ((s.setBase t v).node j).check = (s.node j).check := by
    intro j; rw [hnode]; split
    · rename_i h; rw [h]
    · rfl
  have hcl : (s.setBase t v).classify = s.classify := classify_eq_of_blk (fun _ => rfl) rfl
  refine ⟨⟨hf.arraySize.trans (hsh.arraySize.trans hf.capacity.symm),
      hf.ninfosSize.trans (hsh.ninfosSize.trans hf.capacity.symm),
      hf.blocksSize.trans (hsh.blocksSize.trans (by rw [hf.capacity])), hf.size ▸ hsh.sizeLo,
      hf.size ▸ hf.capacity ▸ hsh.sizeHi, hf.size ▸ hsh.sizeMod, hf.capacity ▸ hsh.capMod⟩,
    fun k hk => ?_, ?_, ha.num, ha.trial, ha.maxTrial, ha.inactive, fun j hj => ?_, by rw [hchk]; exact ha.rootCheck⟩
  · obtain ⟨L, hL⟩ := ha.free k hk
    refine ⟨L, hL.congr' (fun j _ => by rw [hchk]) (fun j hj => ?_) rfl rfl rfl⟩
    rw [hnode, ite_eq_right]
    intro e; subst e; exact ht ((hL.mem _).1 hj).1
  · rw [hcl]; exact ha.lists.congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => by simp)
  · simp only [setBase_size] at hj
    rw [hnode, ite_eq_right (by omega)]; exact ha.inactiveNode j hj

/-- The state after overwriting a stored key: only the terminal's value changes. -/
theorem updateBytes_overwrite_eq (h : s.SafeInv) {key : List Nat} (hk : ValidKey key)
    (hbk : Bytes key) {v₀ v : Int} (hc : s.contents key = some v₀) (hv₀ : ValidValue v₀)
    (hv : ValidValue v) {n : Nat} (hw : s.walk 0 key = some n) :
    s.updateBytes key v = .ok (s.setBase (s.node n).base.toNat v) := by
  obtain ⟨_, n', hw', hck, hval, _⟩ := contents_some hc
  rw [hw] at hw'
  cases hw'
  have hr := h.reduced
  rw [baseOf_default s hr] at hck hval
  have hbn := h.bases key n hk.2 hbk hw
  have hloop := updateLoop_existing h key [] 0 n (by simp) (by simp [Bytes]) hk.2 hbk rfl hw
  have hch : s.child n 0 = some (s.node n).base.toNat := by
    unfold child; rw [baseOf_default s hr]; simp [hck]
  have hfol := follow_existing hr hbn.1 hch
  have hnew : (s.valueAtNode n).isNone = false := by
    unfold valueAtNode
    simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, baseOf_default s hr]
    rw [ite_eq_right (by omega)]
    simp only [hck, hval, MIN_VALUE, MAX_VALUE] at *
    obtain ⟨h1, h2⟩ := hv₀
    simp [MIN_VALUE, MAX_VALUE] at h1 h2
    simp [h1, h2]
  have hvalid : validateEntry key v = .ok () := by
    unfold validateEntry
    have h1 : key.isEmpty = false := by simpa using hk.1
    have h2 : 0 ∉ key := hk.2
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    rw [ite_eq_left (show MIN_VALUE ≤ v ∧ v ≤ MAX_VALUE from hv)]
  unfold updateBytes updateValidated update_
  rw [hvalid]
  simp only [hloop, hnew, hr, Bool.false_eq_true, ↓reduceIte, hfol, Int.toNat_natCast]

/-- **Overwriting a stored key** (default layout): the new value replaces the old one, no other key
changes, `len` is unchanged and the allocator invariant is preserved. -/
theorem updateBytes_overwrite (h : s.SafeInv) (ha : s.AllocOK) {key : List Nat} (hk : ValidKey key)
    (hbk : Bytes key) {v₀ v : Int} (hc : s.contents key = some v₀) (hv₀ : ValidValue v₀)
    (hv : ValidValue v) :
    ∃ s', s.updateBytes key v = .ok s' ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧
      s'.entries = s.entries ∧ s'.AllocOK := by
  obtain ⟨_, n, hw, hck, hval, _⟩ := contents_some hc
  have hr := h.reduced
  rw [baseOf_default s hr] at hck hval
  have hbn := h.bases key n hk.2 hbk hw
  refine ⟨s.setBase (s.node n).base.toNat v, updateBytes_overwrite_eq h hk hbk hc hv₀ hv hw, ?_, rfl, ?_⟩
  · have hroot := ha.rootCheck
    have hta : (s.node n).base.toNat < s.array.size := ha.shape.lt_array hbn.2
    have hvne : v ≠ NO_VALUE := by have := hv.1; simp [MIN_VALUE, NO_VALUE] at this ⊢; omega
    exact contents_setBase_terminal hr hroot hk hw hbn.1 hck hta hvne
  · have hts : (s.node n).base.toNat < s.size := hbn.2
    refine allocOK_setBase ha (fun hf => ?_) hts ?_ v
    · have := hf.2.2; rw [hck] at this; omega
    · intro e; rw [e, ha.rootCheck] at hck; omega

/-- **Erase reports exactly whether the key was stored.** -/
theorem eraseBytes_result (hr : s.reduced = false) (key : List Nat) :
    (s.eraseBytes key).2 = (s.contents key).isSome := by
  unfold eraseBytes contents
  by_cases hv : ValidKey key
  · have h1 : (key.isEmpty || key.contains 0) = false := by simp [hv.1, hv.2]
    rw [ite_eq_left hv, h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [find_eq hr]
    cases hw : s.walk 0 key with
    | none => simp
    | some n =>
      simp only [Option.bind_some, termValue]
      by_cases hc : (s.node (s.baseOf n).toNat).check = ↑n
      · by_cases hb : (s.node (s.baseOf n).toNat).base = NO_VALUE
        · simp [hc, hb]
        · simp [hc, hb]
      · simp [hc, NO_VALUE]
  · have h1 : (key.isEmpty || key.contains 0) = true := by
      by_cases he : key = []
      · simp [he]
      · have : 0 ∈ key := by unfold ValidKey at hv; simpa [he] using hv
        simp [this]
    rw [ite_eq_right hv, h1]
    rfl

/-- **Erasing an absent key** changes nothing. -/
theorem eraseBytes_absent (hr : s.reduced = false) {key : List Nat} (hc : s.contents key = none) :
    s.eraseBytes key = (s, false) := by
  unfold eraseBytes
  by_cases hv : ValidKey key
  · have h1 : (key.isEmpty || key.contains 0) = false := by simp [hv.1, hv.2]
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold contents at hc
    rw [ite_eq_left hv] at hc
    rw [find_eq hr]
    cases hw : s.walk 0 key with
    | none => rfl
    | some n =>
      rw [hw] at hc
      simp only [Option.bind_some, termValue] at hc
      simp only
      by_cases hck : (s.node (s.baseOf n).toNat).check = ↑n
      · have hb : (s.node (s.baseOf n).toNat).base = NO_VALUE := by
          apply Decidable.byContradiction; intro hne
          rw [ite_eq_left ⟨hck, hne⟩] at hc; cases hc
        simp [hck, hb]
      · simp [hck]
  · have h1 : (key.isEmpty || key.contains 0) = true := by
      by_cases he : key = []
      · simp [he]
      · have : 0 ∈ key := by unfold ValidKey at hv; simpa [he] using hv
        simp [this]
    rw [h1]
    rfl

/-- **Invalid updates** (empty key, `0x00`, value out of range) are rejected without effect. -/
theorem updateBytes_invalid {key : List Nat} {v : Int} (h : ¬ (ValidKey key ∧ ValidValue v)) :
    ∃ e, s.updateBytes key v = .error e := by
  unfold updateBytes validateEntry
  by_cases h1 : key.isEmpty
  · simp [h1]
  · by_cases h2 : 0 ∈ key
    · simp [h1, h2]
    · have h3 : ¬ ValidValue v := fun hv => h ⟨⟨by simpa using h1, h2⟩, hv⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      rw [ite_eq_right (show ¬ (MIN_VALUE ≤ v ∧ v ≤ MAX_VALUE) from h3)]
      exact ⟨_, rfl⟩

end Cedar
end Cedarwood
