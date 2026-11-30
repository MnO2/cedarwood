/-
# `resolve`'s relocation loop

The loop moves the children of `M` with labels in `L` from base `B'` to base `B`, one label at a
time. After the labels `D` have been processed, the state is described by `Inv`: the moved children
live at their new slots (`rσ D` renames each moved old slot to its new slot), their grandchildren
point to the new slots, the old slots are free (or, for the conflicting slot when `M` is the other
parent, reused for the new child), and node info is the old one transported by `rσ D`, except for
the sibling chain being rebuilt and the chain of the node that receives the new child.
-/
import Cedarwood.Resolve

namespace Cedarwood
namespace Cedar

/-- The partial renaming after the labels `D` have been moved. -/
def rσ (B' B : Nat) (flag : Bool) (c : Nat) (D : List Nat) (t : Nat) : Nat :=
  if ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ t = B' ^^^ l then B ^^^ (B' ^^^ t) else t

/-- The label after `l` in a list (`0` after the last one). -/
def nextOf : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, l => if a = l then rest.headD 0 else nextOf rest l

theorem nextOf_split : ∀ (D : List Nat) {l : Nat} {rest : List Nat}, (D ++ l :: rest).Nodup →
    nextOf (D ++ l :: rest) l = rest.headD 0
  | [], l, rest, _ => by simp [nextOf]
  | a :: D, l, rest, hnd => by
    have ha : a ≠ l := fun e => (List.nodup_cons.1 hnd).1 (by rw [e]; simp)
    simp only [List.cons_append, nextOf, ha, ↓reduceIte]
    exact nextOf_split D (List.nodup_cons.1 hnd).2

/-- The fixed data of a relocation. `M`'s children with labels in `L` (all of them, plus the new
label `c` when `flag`) move from base `B'` to the free base `B`; `n` is the node that receives the
new child `c`, whose slot `T` is taken by a child of `M` (when `flag` is false) or of another node. -/
structure Setup (s1 : Cedar) (M B' B : Nat) (L : List Nat) (flag : Bool) (c n T : Nat) : Prop where
  trie : s1.TrieOK
  alloc : s1.AllocOK
  Mocc : s1.Occ M
  Mnt : ¬ s1.IsTerm M
  Mbase : (s1.node M).base = (B' : Int)
  nodup : L.Nodup
  lt : ∀ l ∈ L, l < 256
  kids : ∀ l, l < 256 → (s1.Kid M l ↔ l ∈ L ∧ ¬ (flag = true ∧ l = c))
  head : flag = false → L.headD 0 = (s1.info M).child
  headF : flag = true → L.headD 0 ≠ c → L.headD 0 = (s1.info M).child
  next : flag = false → ∀ l ∈ L, nextOf L l = (s1.info (B' ^^^ l)).sibling
  newFree : ∀ l ∈ L, s1.IsFree (B ^^^ l)
  Blo : 256 ≤ B
  Bhi : B < s1.size
  nocc : s1.Occ n
  nnt : ¬ s1.IsTerm n
  cL : c < 256
  ckid : ¬ s1.Kid n c
  Tslot : T = s1.bse n ^^^ c
  Tocc : s1.Occ T
  Tpar : s1.par T ≠ n
  flagM : flag = true → M = n ∧ c ∈ L
  nflagM : flag = false → M = s1.par T

/-- The state of the loop after the labels `D` have been processed. -/
structure Inv (s1 S : Cedar) (M B' B : Nat) (L : List Nat) (flag : Bool) (c n T : Nat)
    (D : List Nat) (fromN : Nat) : Prop where
  alloc : S.AllocOK
  reduced : S.reduced = false
  size : S.size = s1.size
  entries : S.entries = s1.entries
  fromN : fromN = rσ B' B flag c D n
  free : ∀ t, S.IsFree t ↔ (s1.IsFree t ∧ ∀ l ∈ D, t ≠ B ^^^ l) ∨
    (∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ t = B' ^^^ l ∧ ¬ (flag = false ∧ t = T))
  node : ∀ u, (u = 0 ∨ s1.Occ u) → S.node (rσ B' B flag c D u) =
    ⟨if u = M then (B : Int) else (s1.node u).base,
      if u = 0 then -1 else ((rσ B' B flag c D (s1.par u) : Nat) : Int)⟩
  nodeNew : (flag = true → c ∈ D → S.node (B ^^^ c) = ⟨if c ≠ 0 then -1 else 0, M⟩) ∧
    (flag = false → s1.lab T ∈ D → S.node T = ⟨if c ≠ 0 then -1 else 0, rσ B' B flag c D n⟩)
  child : ∀ u, (u = 0 ∨ s1.Occ u) → u ≠ n → (S.info (rσ B' B flag c D u)).child = (s1.info u).child
  childM : (S.info M).child = L.headD 0
  sibNew : ∀ l ∈ D, (S.info (B ^^^ l)).sibling = nextOf L l
  sibOld : ∀ u, (u = 0 ∨ s1.Occ u) → ¬ (∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l) →
    ¬ (flag = false ∧ s1.Occ u ∧ s1.par u = n) →
    (S.info (rσ B' B flag c D u)).sibling = (s1.info u).sibling
  nchain : flag = false → ∃ rest', S.Tail (s1.bse n) (S.info (rσ B' B flag c D n)).child rest' ∧
    ((S.info (rσ B' B flag c D n)).child :: rest').Nodup ∧
    (∀ l ∈ (S.info (rσ B' B flag c D n)).child :: rest', l < 256) ∧
    ∀ l, l < 256 → (l ∈ (S.info (rσ B' B flag c D n)).child :: rest' ↔ s1.Kid n l ∨ (s1.lab T ∈ D ∧ l = c))
  childNew : (flag = true → c ∈ D → (S.info (B ^^^ c)).child = 0) ∧
    (flag = false → s1.lab T ∈ D → (S.info T).child = 0)
  freeInfo : ∀ t, (S.IsFree t ∨ S.size ≤ t) → S.info t = default
  sub : ∀ l ∈ D, l ∈ L

section Facts
variable {s1 : Cedar} {M B' B : Nat} {L : List Nat} {flag : Bool} {c n T : Nat}

theorem Setup.M0 (h : s1.Setup M B' B L flag c n T) : M ≠ 0 := h.Mocc.1
theorem Setup.n0 (h : s1.Setup M B' B L flag c n T) : n ≠ 0 := h.nocc.1

theorem Setup.Mfb (h : s1.Setup M B' B L flag c n T) : M = 0 ∨ (s1.Occ M ∧ ¬ s1.IsTerm M ∧ none ≠ some M) :=
  Or.inr ⟨h.Mocc, h.Mnt, by simp⟩

theorem Setup.bseM (h : s1.Setup M B' B L flag c n T) : s1.bse M = B' := by
  simp [bse, h.Mbase]

/-- A moved label's old slot is a child of `M`. -/
theorem Setup.oldKid (h : s1.Setup M B' B L flag c n T) {l : Nat} (hl : l ∈ L)
    (hm : ¬ (flag = true ∧ l = c)) :
    s1.Occ (B' ^^^ l) ∧ s1.par (B' ^^^ l) = M ∧ s1.lab (B' ^^^ l) = l := by
  have hk := (h.kids l (h.lt l hl)).2 ⟨hl, hm⟩
  rcases hk with ⟨h0, _⟩ | hk
  · exact absurd h0 h.M0
  · have hb := (h.trie.fb_base h.alloc h.Mfb).1
    have hch : s1.child M l = some (s1.bse M ^^^ l) := by rw [child_of_base h.trie.reduced hb, ite_eq_left hk]
    obtain ⟨h1, h2, h3, _, _⟩ := h.trie.child_some h.alloc hch (h.lt l hl)
    rw [h.bseM] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

theorem Setup.oldNe (h : s1.Setup M B' B L flag c n T) {l l' : Nat} (hl : l ∈ L) (hm : ¬ (flag = true ∧ l = c))
    (hl' : l' ∈ L) : B' ^^^ l ≠ B ^^^ l' := fun e =>
  (h.oldKid hl hm).1.not_free (e ▸ h.newFree l' hl')

end Facts

theorem rσ_nil (B' B : Nat) (flag : Bool) (c t : Nat) : rσ B' B flag c [] t = t := by simp [rσ]

theorem node_eta (x : Node) : x = ⟨x.base, x.check⟩ := rfl

theorem ninfo_eta (x : NInfo) : x = ⟨x.sibling, x.child⟩ := rfl

/-- The state at the start of the loop: `M`'s new base (and, if the new label comes first, its new
first child label) are written. -/
theorem Inv.init {s1 : Cedar} {M B' B : Nat} {L : List Nat} {flag : Bool} {c n T : Nat}
    (h : s1.Setup M B' B L flag c n T) :
    s1.Inv ((if flag && L.headD 0 == c then s1.setChild M c else s1).setBase M (B : Int)) M B' B L flag c n T [] n := by
  have ha := h.alloc
  have hsh := ha.shape
  generalize hS2 : (if flag && L.headD 0 == c then s1.setChild M c else s1) = s2
  have hs2 : s2.node = s1.node ∧ s2.size = s1.size ∧ s2.reduced = s1.reduced ∧ s2.entries = s1.entries ∧
      (∀ t, (s2.info t).sibling = (s1.info t).sibling) ∧
      (∀ t, t ≠ M → (s2.info t).child = (s1.info t).child) ∧ s2.AllocOK ∧
      (∀ t, t ≠ M → s2.info t = s1.info t) ∧
      (s2.info M).child = (if flag && L.headD 0 == c then c else (s1.info M).child) := by
    rw [← hS2]; split
    · have hM : M < s1.ninfos.size := hsh.lt_ninfos h.Mocc.2.1
      refine ⟨rfl, rfl, rfl, rfl, fun t => sibling_setChild _ _ _ _, fun t ht => by
        rw [child_setChild _ hM, ite_eq_right ht], ha.setInfo _ _, fun t ht => ?_, by
        rw [child_setChild _ hM, ite_eq_left rfl]⟩
      simp only [setChild, info_setInfo]; rw [ite_eq_right (fun h' => ht h'.1.symm)]
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ha, fun _ _ => rfl, rfl⟩
  obtain ⟨hn2, hsz2, hr2, he2, hsib2, hch2, ha2, hinf2, hchM⟩ := hs2
  have hfr : ∀ t, s2.IsFree t ↔ s1.IsFree t := fun t => by simp only [IsFree, hn2, hsz2]
  have hMa : M < s2.array.size := by
    have : s2.array.size = s1.array.size := by rw [← hS2]; split <;> rfl
    rw [this]; exact hsh.lt_array h.Mocc.2.1
  have hnode : ∀ t, (s2.setBase M (B : Int)).node t =
      if t = M then { s1.node M with base := (B : Int) } else s1.node t := by
    intro t; simp only [node_setBase, hMa, and_true, hn2]
    by_cases ht : M = t
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  have hMF : ¬ s2.IsFree M := by rw [hfr]; exact h.Mocc.not_free
  refine ⟨allocOK_setBase ha2 hMF (by rw [hsz2]; exact h.Mocc.2.1) h.M0 _, hr2.trans h.trie.reduced, hsz2,
    he2, by rw [rσ_nil], fun t => ?_, fun u hu => ?_, ⟨fun _ h' => by simp at h', fun _ h' => by simp at h'⟩,
    fun u hu hun => ?_, ?_, fun l hl => by simp at hl, fun u hu _ _ => ?_, fun hf => ?_,
    ⟨fun _ h' => by simp at h', fun _ h' => by simp at h'⟩, fun t ht => ?_, fun l hl => by simp at hl⟩
  · have : (s2.setBase M (B : Int)).IsFree t ↔ s2.IsFree t := by
      simp only [IsFree, setBase_size, hnode]
      by_cases ht : t = M
      · subst ht; simp only [↓reduceIte, hn2]
      · rw [ite_eq_right ht, hn2]
    rw [this, hfr]; simp
  · rw [rσ_nil, rσ_nil, hnode]
    by_cases huM : u = M
    · rw [ite_eq_left huM, ite_eq_left huM, huM, ite_eq_right h.M0]; simp only [h.Mocc.check]
    · rw [ite_eq_right huM, ite_eq_right huM, node_eta (s1.node u)]
      rcases hu with rfl | hu
      · rw [ite_eq_left rfl, ha.rootCheck]
      · rw [ite_eq_right hu.1, hu.check]
  · rw [rσ_nil]; show (s2.info u).child = _
    by_cases huM : u = M
    · subst huM
      have hfl : flag = false := by
        cases hf : flag
        · rfl
        · exact absurd (h.flagM hf).1 hun
      rw [hchM, hfl]; rfl
    · exact hch2 u huM
  · show (s2.info M).child = _
    rw [hchM]
    by_cases hf : (flag && L.headD 0 == c) = true
    · rw [ite_eq_left hf]; simp only [Bool.and_eq_true, beq_iff_eq] at hf; exact hf.2.symm
    · rw [ite_eq_right hf]
      cases hfl : flag
      · exact (h.head hfl).symm
      · have hne : L.headD 0 ≠ c := by intro e; apply hf; rw [hfl, e]; simp
        exact (h.headF hfl hne).symm
  · rw [rσ_nil]; show (s2.info u).sibling = _; exact hsib2 u
  · obtain ⟨rest, ht, hnd, h256, hk⟩ := (h.trie.branch n h.nocc h.nnt (by simp)).2.2
    have hnM : n ≠ M := by rw [h.nflagM hf]; exact fun e => h.Tpar e.symm
    rw [rσ_nil]
    have hi : (s2.setBase M (B : Int)).info n = s1.info n := hinf2 n hnM
    rw [hi]
    refine ⟨rest, ht.congr fun z _ => hsib2 _, hnd, h256, fun l hl => ?_⟩
    rw [hk l hl]; simp
  · have hfree' : ∀ t, (s2.setBase M (B : Int)).IsFree t ↔ s1.IsFree t := by
      intro t
      have : (s2.setBase M (B : Int)).IsFree t ↔ s2.IsFree t := by
        simp only [IsFree, setBase_size, hnode]
        by_cases ht : t = M
        · subst ht; simp only [↓reduceIte, hn2]
        · rw [ite_eq_right ht, hn2]
      rw [this, hfr]
    have htM : t ≠ M := by
      intro e; subst e
      rcases ht with ht | ht
      · exact h.Mocc.not_free ((hfree' t).1 ht)
      · simp only [setBase_size] at ht; rw [hsz2] at ht; have := h.Mocc.2.1; omega
    show s2.info t = default
    rw [hinf2 t htM]
    apply h.trie.freeInfo
    rcases ht with ht | ht
    · exact Or.inl ((hfree' t).1 ht)
    · right; simp only [setBase_size] at ht; rw [hsz2] at ht; exact ht

/-! ## The renaming -/

theorem rσ_snoc_new {B' B : Nat} {flag : Bool} {c : Nat} (D : List Nat) {l : Nat}
    (hm : flag = true ∧ l = c) (t : Nat) : rσ B' B flag c (D ++ [l]) t = rσ B' B flag c D t := by
  unfold rσ
  congr 1
  apply propext
  constructor
  · rintro ⟨l', hl', h1, h2⟩
    rcases List.mem_append.1 hl' with hl' | hl'
    · exact ⟨l', hl', h1, h2⟩
    · simp at hl'; subst hl'; exact absurd hm h1
  · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', List.mem_append_left _ hl', h1, h2⟩

theorem rσ_snoc_moved {B' B : Nat} {flag : Bool} {c : Nat} {D : List Nat} {l : Nat}
    (hm : ¬ (flag = true ∧ l = c)) (t : Nat) :
    rσ B' B flag c (D ++ [l]) t = if t = B' ^^^ l then B ^^^ l else rσ B' B flag c D t := by
  unfold rσ
  by_cases ht : t = B' ^^^ l
  · rw [ite_eq_left ht, ite_eq_left ⟨l, by simp, hm, ht⟩, ht, xor_cancel_left]
  · rw [ite_eq_right ht]
    congr 1
    apply propext
    constructor
    · rintro ⟨l', hl', h1, h2⟩
      rcases List.mem_append.1 hl' with hl' | hl'
      · exact ⟨l', hl', h1, h2⟩
      · simp at hl'; subst hl'; exact absurd h2 ht
    · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', List.mem_append_left _ hl', h1, h2⟩

theorem rσ_moved {B' B : Nat} {flag : Bool} {c : Nat} {D : List Nat} {l : Nat} (hl : l ∈ D)
    (hm : ¬ (flag = true ∧ l = c)) : rσ B' B flag c D (B' ^^^ l) = B ^^^ l := by
  unfold rσ; rw [ite_eq_left ⟨l, hl, hm, rfl⟩, xor_cancel_left]

theorem rσ_unmoved {B' B : Nat} {flag : Bool} {c : Nat} {D : List Nat} {t : Nat}
    (ht : ¬ ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ t = B' ^^^ l) : rσ B' B flag c D t = t := by
  unfold rσ; rw [ite_eq_right ht]

/-- After `pop_e_node` claimed the new slot of a moving child: link it into the chain being built. -/
def mvS2 (S1 : Cedar) (B l nxt : Nat) : Cedar := S1.setSibling (B ^^^ l) nxt

/-- Then copy the old slot's base. -/
def mvS3 (S1 : Cedar) (B B' l nxt : Nat) : Cedar :=
  (mvS2 S1 B l nxt).setBase (B ^^^ l) ((mvS2 S1 B l nxt).node (B' ^^^ l)).base

/-- Then, for a branch, copy the first child label and re-parent the children. -/
def mvS4 (S1 : Cedar) (B B' l nxt : Nat) : Cedar :=
  if (if (mvS3 S1 B B' l nxt).reduced = true then decide (((mvS3 S1 B B' l nxt).node (B ^^^ l)).base < 0) && l != 0
      else decide (((mvS3 S1 B B' l nxt).node (B ^^^ l)).base > 0) && l != 0) = true then
    moveGrandchildren ((B ^^^ l : Nat) : Int) 257
      ((mvS3 S1 B B' l nxt).setChild (B ^^^ l) ((mvS3 S1 B B' l nxt).info (B' ^^^ l)).child)
      ((mvS3 S1 B B' l nxt).info (B' ^^^ l)).child
  else mvS3 S1 B B' l nxt

/-- The new `from_n`. -/
def mvFrom (B B' l fromN : Nat) (flag : Bool) : Nat :=
  if (!flag && ((B' ^^^ l : Nat) : Int) == (fromN : Int)) = true then B ^^^ l else fromN

/-- The conflicting slot, reused for the new child. -/
def mvReuse (S4 : Cedar) (B' T c l fromN' : Nat) : Cedar :=
  let S5 := (S4.pushSibling fromN' ((T ^^^ c : Nat) : Int) c true).setChild (B' ^^^ l) 0
  let S6 := if S5.reduced = true then S5.setBase (B' ^^^ l) VALUE_LIMIT
    else S5.setBase (B' ^^^ l) (if (c != 0) = true then -1 else 0)
  S6.setCheck (B' ^^^ l) (fromN' : Int)

/-- The rest of one iteration of the loop for a child that moves. -/
def movedStep (S1 : Cedar) (B B' T c l nxt fromN : Nat) (flag : Bool) : Cedar :=
  if (!flag && ((B' ^^^ l : Nat) : Int) == (T : Int)) = true then
    mvReuse (mvS4 S1 B B' l nxt) B' T c l (mvFrom B B' l fromN flag)
  else (mvS4 S1 B B' l nxt).pushENode ((B' ^^^ l : Nat) : Int)

section Step
variable {s1 : Cedar} {M B' B : Nat} {L : List Nat} {flag : Bool} {c n T : Nat}

/-- The image of a node is never the new slot of a label still to be processed. -/
theorem Setup.rσ_ne_new (h : s1.Setup M B' B L flag c n T) {D : List Nat} {u l : Nat}
    (hu : u = 0 ∨ s1.Occ u) (hl : l ∈ L) (hlD : l ∉ D) :
    rσ B' B flag c D u ≠ B ^^^ l := by
  by_cases hm : ∃ l' ∈ D, ¬ (flag = true ∧ l' = c) ∧ u = B' ^^^ l'
  · obtain ⟨l', hl', h1, rfl⟩ := hm
    rw [rσ_moved hl' h1]
    intro e; have := xor_inj_right e; subst this; exact hlD hl'
  · rw [rσ_unmoved hm]
    intro e
    have hF := h.newFree l hl
    rw [← e] at hF
    rcases hu with rfl | hu
    · exact not_free_zero s1 hF
    · exact hu.not_free hF

/-- The renaming is injective on nodes. -/
theorem Setup.rσ_inj (h : s1.Setup M B' B L flag c n T) {D : List Nat} (hD : ∀ l ∈ D, l ∈ L) {u v : Nat}
    (hu : u = 0 ∨ s1.Occ u) (hv : v = 0 ∨ s1.Occ v) (he : rσ B' B flag c D u = rσ B' B flag c D v) : u = v := by
  have hnf : ∀ x, (x = 0 ∨ s1.Occ x) → ∀ l ∈ L, x ≠ B ^^^ l := fun x hx l hl e => by
    have hF := h.newFree l hl
    rw [← e] at hF
    rcases hx with rfl | hx
    · exact not_free_zero s1 hF
    · exact hx.not_free hF
  by_cases hmu : ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l
  · obtain ⟨l1, hl1, hm1, rfl⟩ := hmu
    rw [rσ_moved hl1 hm1] at he
    by_cases hmv : ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ v = B' ^^^ l
    · obtain ⟨l2, hl2, hm2, rfl⟩ := hmv
      rw [rσ_moved hl2 hm2] at he
      rw [xor_inj_right he]
    · rw [rσ_unmoved hmv] at he
      exact absurd he.symm (hnf v hv l1 (hD l1 hl1))
  · rw [rσ_unmoved hmu] at he
    by_cases hmv : ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ v = B' ^^^ l
    · obtain ⟨l2, hl2, hm2, rfl⟩ := hmv
      rw [rσ_moved hl2 hm2] at he
      exact absurd he (hnf u hu l2 (hD l2 hl2))
    · rwa [rσ_unmoved hmv] at he

theorem Setup.rσ_lt (h : s1.Setup M B' B L flag c n T) {D : List Nat} (hD : ∀ l ∈ D, l ∈ L) {u : Nat}
    (hu : u = 0 ∨ s1.Occ u) : rσ B' B flag c D u < s1.size := by
  by_cases hm : ∃ l ∈ D, ¬ (flag = true ∧ l = c) ∧ u = B' ^^^ l
  · obtain ⟨l, hl, h1, rfl⟩ := hm
    rw [rσ_moved hl h1]; exact (h.newFree l (hD l hl)).2.1
  · rw [rσ_unmoved hm]
    rcases hu with rfl | hu
    · have := h.alloc.shape.sizeLo; omega
    · exact hu.2.1

/-- Images of nodes are occupied in a state satisfying the invariant. -/
theorem Inv.image_occ {S : Cedar} {D : List Nat} {fromN : Nat} (h : s1.Setup M B' B L flag c n T)
    (hi : s1.Inv S M B' B L flag c n T D fromN) {u : Nat} (hu : u = 0 ∨ s1.Occ u) :
    ¬ S.IsFree (rσ B' B flag c D u) := by
  intro hf
  have := hf.2.2
  rw [hi.node u hu] at this
  rcases hu with rfl | hu
  · exact hf.1 (by rw [rσ_unmoved (by
      rintro ⟨l, hl, h1, h2⟩
      have := (h.oldKid (hi.sub l hl) h1).1.1; exact this h2.symm)])
  · simp only [ite_eq_right hu.1] at this; have := Int.natCast_nonneg (rσ B' B flag c D (s1.par u)); omega

/-- A node is not its own parent. -/
theorem TrieCore.par_ne {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) {u : Nat}
    (hu : s.Occ u) : s.par u ≠ u := by
  intro e
  obtain ⟨P, hP⟩ := h.reach u hu
  have hP0 : P ≠ [] := by rintro rfl; simp at hP; exact hu.1 hP.symm
  obtain ⟨Q, d, rfl⟩ : ∃ Q d, P = Q ++ [d] := ⟨P.dropLast, P.getLast hP0,
    (List.dropLast_concat_getLast hP0).symm⟩
  have hw := hP
  rw [walk_snoc] at hw
  cases hQ : s.walk 0 Q with
  | none => rw [hQ] at hw; cases hw
  | some q =>
    rw [hQ] at hw; simp only [Option.bind_some] at hw
    have hq : q = u := by rw [← e, ← check_eq_par (child_check hw)]
    subst hq
    have := walk_inj ha.rootCheck Q hQ hP
    have := congrArg List.length this; simp at this

theorem Setup.rσ_M (h : s1.Setup M B' B L flag c n T) {D : List Nat} (hD : ∀ l ∈ D, l ∈ L) :
    rσ B' B flag c D M = M := by
  apply rσ_unmoved
  rintro ⟨l, hl, hm, hMl⟩
  have := (h.oldKid (hD l hl) hm).2.1
  rw [← hMl] at this
  exact h.trie.par_ne h.alloc h.Mocc this

/-- **The loop step for the new label** (when `M = n`'s own children move): its slot is claimed and
linked; nothing else changes. -/
theorem relocStep_new (h : s1.Setup M B' B L flag c n T) {S : Cedar} {D rest : List Nat} {fromN : Nat}
    (hi : s1.Inv S M B' B L flag c n T D fromN) (hL : D ++ c :: rest = L) (hf : flag = true) :
    ∃ S', relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c (c :: rest) S fromN =
      relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c rest S' fromN ∧
      s1.Inv S' M B' B L flag c n T (D ++ [c]) fromN := by
  have hMn := (h.flagM hf).1
  have hcL : c ∈ L := (h.flagM hf).2
  have hnd := h.nodup
  rw [← hL] at hnd
  have hcD : c ∉ D := fun hc => (List.nodup_append.1 hnd).2.2 c hc c (by simp) rfl
  have hTc : T = B' ^^^ c := by rw [h.Tslot, ← hMn, h.bseM]
  have hsz := hi.size
  -- the new slot
  have hw : S.IsFree (B ^^^ c) := (hi.free _).2 (Or.inl ⟨h.newFree c hcL, fun l hl e => by
    have := xor_inj_right e; subst this; exact hcD hl⟩)
  have hMS : ¬ S.IsFree M := by have := hi.image_occ h (Or.inr h.Mocc); rwa [h.rσ_M hi.sub] at this
  have hMs : M < S.size := by rw [hsz]; exact h.Mocc.2.1
  have hxw : (ixor (B : Int) (c : Int)).toNat = B ^^^ c := by rw [ixor_ofNat, Int.toNat_natCast]
  obtain ⟨hr2, ha1, hnode1, hnodes1, hfree1, hinfo1, hframe1⟩ :=
    popENode_spec hi.alloc hi.reduced (Int.natCast_nonneg B) (label := c) (by rw [hxw]; exact hw) hMS hMs
  rw [hxw] at hnode1 hnodes1 hfree1
  rw [relocLoop.eq_2]
  generalize hP : S.popENode (B : Int) c (M : Int) = P at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1
  obtain ⟨S1, to⟩ := P
  simp only at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1
  subst hr2
  have hcond : (flag && ixor (B' : Int) (c : Int) == (T : Int)) = true := by
    rw [hf, hTc, ixor_ofNat]; simp
  simp only [hcond, ↓reduceIte, hxw]
  refine ⟨_, rfl, ?_⟩
  -- the invariant after claiming the slot
  have hws : B ^^^ c < S1.ninfos.size := by
    rw [hframe1.ninfosSize]; exact hi.alloc.shape.lt_ninfos hw.2.1
  generalize hS2 : S1.setSibling (B ^^^ c) (rest.headD 0) = S2
  have hn2 : ∀ t, S2.node t = S1.node t := fun t => by rw [← hS2]; rfl
  have hsib2 : ∀ t, (S2.info t).sibling = if t = B ^^^ c then rest.headD 0 else (S.info t).sibling := by
    intro t; rw [← hS2, sibling_setSibling _ hws, hinfo1]
  have hch2 : ∀ t, (S2.info t).child = (S.info t).child := fun t => by rw [← hS2, child_setSibling, hinfo1]
  have hinf2 : ∀ t, t ≠ B ^^^ c → S2.info t = S.info t := by
    intro t ht; rw [← hS2]; simp only [setSibling, info_setInfo]
    rw [ite_eq_right (fun h' => ht h'.1.symm), hinfo1]
  have hframe2 : S.Frame S2 := hframe1.trans (by rw [← hS2]; exact frame_setInfo _ _ _)
  have hfree2 : ∀ t, S2.IsFree t ↔ S.IsFree t ∧ t ≠ B ^^^ c := fun t => by
    rw [← hfree1]; simp only [IsFree, hn2, hframe2.size, hframe1.size]
  have himg : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c D u ≠ B ^^^ c := fun u hu =>
    h.rσ_ne_new hu hcL hcD
  have hσ : ∀ t, rσ B' B flag c (D ++ [c]) t = rσ B' B flag c D t := rσ_snoc_new D ⟨hf, rfl⟩
  have hnodeImg : ∀ u, (u = 0 ∨ s1.Occ u) → S2.node (rσ B' B flag c D u) = S.node (rσ B' B flag c D u) :=
    fun u hu => by rw [hn2, hnodes1 _ (himg u hu) (hi.image_occ h hu)]
  refine ⟨by rw [← hS2]; exact ha1.setInfo _ _, hframe2.reduced.trans hi.reduced, hframe2.size.trans hsz,
    hframe2.entries.trans hi.entries, by rw [hσ]; exact hi.fromN, fun t => ?_, fun u hu => ?_, ⟨fun _ _ => ?_,
    fun hf' => absurd (hf.symm.trans hf') (by simp)⟩, fun u hu hun => ?_, by rw [hch2]; exact hi.childM,
    fun l hl => ?_, fun u hu h1 h2 => ?_, fun hf' => absurd (hf.symm.trans hf') (by simp), ⟨fun _ _ => ?_,
    fun hf' => absurd (hf.symm.trans hf') (by simp)⟩, fun t ht => ?_, fun l hl => ?_⟩
  · rw [hfree2, hi.free]
    constructor
    · rintro ⟨h1 | ⟨l, hl, h2, h3, h4⟩, h5⟩
      · exact Or.inl ⟨h1.1, fun l hl => by
          rcases List.mem_append.1 hl with hl | hl
          · exact h1.2 l hl
          · simp at hl; subst hl; exact h5⟩
      · exact Or.inr ⟨l, List.mem_append_left _ hl, h2, h3, h4⟩
    · rintro (⟨h1, h2⟩ | ⟨l, hl, h2, h3, h4⟩)
      · exact ⟨Or.inl ⟨h1, fun l hl => h2 l (List.mem_append_left _ hl)⟩, h2 c (by simp)⟩
      · rcases List.mem_append.1 hl with hl | hl
        · refine ⟨Or.inr ⟨l, hl, h2, h3, h4⟩, ?_⟩
          rw [h3]; exact h.oldNe (hi.sub l hl) h2 hcL
        · simp at hl; subst hl; exact absurd ⟨hf, rfl⟩ h2
  · rw [hσ, hσ, hnodeImg u hu]; exact hi.node u hu
  · rw [hn2, hnode1, bne_ite]
  · rw [hσ, hch2]; exact hi.child u hu hun
  · rcases List.mem_append.1 hl with hlD | hlc
    · have hlc : l ≠ c := fun e => hcD (e ▸ hlD)
      rw [hsib2, ite_eq_right (fun e => hlc (xor_inj_right e))]
      exact hi.sibNew l hlD
    · simp at hlc; subst hlc
      rw [hsib2, ite_eq_left rfl, ← hL, nextOf_split D (by rw [hL]; exact h.nodup)]
  · rw [hσ, hsib2, ite_eq_right (himg u hu)]
    exact hi.sibOld u hu (fun ⟨l, hl, h3, h4⟩ => h1 ⟨l, List.mem_append_left _ hl, h3, h4⟩) h2
  · rw [hch2]; exact (congrArg NInfo.child (hi.freeInfo _ (Or.inl hw)))
  · have htc : t ≠ B ^^^ c := by
      intro e; subst e
      rcases ht with ht | ht
      · exact ((hfree2 _).1 ht).2 rfl
      · rw [hframe2.size] at ht; have := hw.2.1; omega
    rw [hinf2 t htc]
    apply hi.freeInfo
    rcases ht with ht | ht
    · exact Or.inl ((hfree2 t).1 ht).1
    · exact Or.inr (by rw [hframe2.size] at ht; exact ht)
  · rcases List.mem_append.1 hl with hl | hl
    · exact hi.sub l hl
    · simp at hl; subst hl; exact hcL

/-- The chain of a child `o` of `M` that has not been moved yet, read in the current state: its
children's slots are its children in `s1` (and, for `n` after the new child has been linked, the
conflicting slot). -/
theorem Inv.chainOld (h : s1.Setup M B' B L flag c n T) {S : Cedar} {D : List Nat} {fromN : Nat}
    (hi : s1.Inv S M B' B L flag c n T D fromN) {l : Nat} (hl : l ∈ L) (hlD : l ∉ D)
    (hm : ¬ (flag = true ∧ l = c)) (hl0 : l ≠ 0) :
    ∃ rest', S.Tail (s1.bse (B' ^^^ l)) (S.info (B' ^^^ l)).child rest' ∧
      ((S.info (B' ^^^ l)).child :: rest').Nodup ∧
      (∀ z ∈ (S.info (B' ^^^ l)).child :: rest', z < 256 ∧
        (S.node (s1.bse (B' ^^^ l) ^^^ z)).check = ((B' ^^^ l : Nat) : Int) ∧ s1.Occ (s1.bse (B' ^^^ l) ^^^ z) ∧
        ¬ S.IsFree (s1.bse (B' ^^^ l) ^^^ z)) ∧
      (∀ z, z < 256 → (z ∈ (S.info (B' ^^^ l)).child :: rest' ↔
        s1.Kid (B' ^^^ l) z ∨ (flag = false ∧ B' ^^^ l = n ∧ s1.lab T ∈ D ∧ z = c))) := by
  obtain ⟨ho, hpo, hlo⟩ := h.oldKid hl hm
  have hot : ¬ s1.IsTerm (B' ^^^ l) := fun ht => hl0 (hlo ▸ ht.2)
  have hσo : rσ B' B flag c D (B' ^^^ l) = B' ^^^ l := rσ_unmoved (by
    rintro ⟨l', hl', _, he⟩; have := xor_inj_right he; subst this; exact hlD hl')
  have hkidOcc : ∀ z, z < 256 → s1.Kid (B' ^^^ l) z → s1.Occ (s1.bse (B' ^^^ l) ^^^ z) ∧
      s1.par (s1.bse (B' ^^^ l) ^^^ z) = B' ^^^ l := by
    intro z hz hk
    rcases hk with ⟨h0, _⟩ | hk
    · exact absurd h0 ho.1
    · have hb := (h.trie.fb_base h.alloc (Or.inr ⟨ho, hot, by simp⟩)).1
      have hch : s1.child (B' ^^^ l) z = some (s1.bse (B' ^^^ l) ^^^ z) := by
        rw [child_of_base h.trie.reduced hb, ite_eq_left hk]
      obtain ⟨h1, h2, _, _, _⟩ := h.trie.child_some h.alloc hch hz
      exact ⟨h1, h2⟩
  -- a child slot of `o` that is not moved keeps its slot
  have hσkid : ∀ u, s1.Occ u → s1.par u = B' ^^^ l → rσ B' B flag c D u = u := by
    intro u hu hpu
    apply rσ_unmoved
    rintro ⟨l', hl', hm', rfl⟩
    have h1 := (h.oldKid (hi.sub l' hl') hm').2.1
    rw [h1] at hpu
    have h2 := hpo
    rw [← hpu] at h2
    exact h.trie.par_ne h.alloc h.Mocc h2
  have hoM : B' ^^^ l ≠ M := fun e => h.trie.par_ne h.alloc ho (hpo.trans e.symm)
  -- the slots of `s1`-children of `o` in the current state
  have hkidS : ∀ u, s1.Occ u → s1.par u = B' ^^^ l →
      (S.node u).check = ((B' ^^^ l : Nat) : Int) ∧ ¬ S.IsFree u := by
    intro u hu hpu
    have hn := hi.node u (Or.inr hu)
    rw [hσkid u hu hpu, ite_eq_right hu.1, hpu, hσo] at hn
    have h1 : (S.node u).check = ((B' ^^^ l : Nat) : Int) := by rw [hn]
    refine ⟨h1, fun hf => ?_⟩
    have := hf.2.2; rw [h1] at this; have := Int.natCast_nonneg (B' ^^^ l); omega
  by_cases hon : flag = false ∧ B' ^^^ l = n
  · -- the node that receives the new child: its chain is tracked by `nchain`
    obtain ⟨hfl, hon⟩ := hon
    obtain ⟨rest', ht, hnd, h256, hk⟩ := hi.nchain hfl
    rw [← hon, hσo] at ht hnd h256 hk
    have hbn : s1.bse n = s1.bse (B' ^^^ l) := by rw [hon]
    refine ⟨rest', ht, hnd, fun z hz => ⟨h256 z hz, ?_⟩, fun z hz => ?_⟩
    · rcases (hk z (h256 z hz)).1 hz with hkz | ⟨hT, hzc⟩
      · obtain ⟨h1, h2⟩ := hkidOcc z (h256 z hz) hkz
        exact ⟨(hkidS _ h1 h2).1, h1, (hkidS _ h1 h2).2⟩
      · rw [hzc]
        have hTs : s1.bse (B' ^^^ l) ^^^ c = T := by rw [← hbn, h.Tslot]
        rw [hTs]
        have hnT := hi.nodeNew.2 hfl hT
        have hσn : rσ B' B flag c D n = n := by rw [← hon]; exact hσo
        refine ⟨by rw [hnT, hσn, hon], h.Tocc, fun hf => ?_⟩
        have := hf.2.2; rw [hnT] at this; simp at this; have := Int.natCast_nonneg (rσ B' B flag c D n); omega
    · rw [hk z hz]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨hfl, hon, h1, h2⟩
      · rintro (h1 | ⟨_, _, h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
  · -- any other child of `M`: its chain is the one of `s1`
    obtain ⟨rest, ht, hnd, h256, hk⟩ := (h.trie.branch _ ho hot (by simp)).2.2
    have hon' : B' ^^^ l ≠ n ∨ flag = true := by
      by_cases hfl : flag = false
      · left; exact fun e => hon ⟨hfl, e⟩
      · right; simpa using hfl
    have hch : (S.info (B' ^^^ l)).child = (s1.info (B' ^^^ l)).child := by
      have := hi.child _ (Or.inr ho) (fun e => by
        rcases hon' with h1 | h1
        · exact h1 e
        · exact hoM (e.trans (h.flagM h1).1.symm))
      rwa [hσo] at this
    rw [hch]
    refine ⟨rest, ht.congr fun z hz => ?_, hnd, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨h1, h2⟩ := hkidOcc z (h256 z hz) ((hk z (h256 z hz)).1 hz)
      have := hi.sibOld _ (Or.inr h1) (by
          rintro ⟨l', hl', hm', he⟩
          have := (h.oldKid (hi.sub l' hl') hm').2.1
          rw [← he, h2] at this; exact hoM this)
        (fun ⟨hfl, _, hpn⟩ => by
          rcases hon' with h3 | h3
          · exact h3 (h2.symm.trans hpn)
          · simp [hfl] at h3)
      rwa [hσkid _ h1 h2] at this
    · obtain ⟨h1, h2⟩ := hkidOcc z (h256 z hz) ((hk z (h256 z hz)).1 hz)
      exact ⟨h256 z hz, (hkidS _ h1 h2).1, h1, (hkidS _ h1 h2).2⟩
    · rw [hk z hz]
      constructor
      · exact Or.inl
      · rintro (h1 | ⟨h1, h2, _⟩)
        · exact h1
        · exact absurd ⟨h1, h2⟩ hon

/-- **The loop step for a child that moves**: it is copied to its new slot, its children are
re-parented, and its old slot is freed — or, for the conflicting slot when `M` is the other parent,
becomes the new child of `n`. -/
theorem relocStep_moved (h : s1.Setup M B' B L flag c n T) {S : Cedar} {D rest : List Nat} {l fromN : Nat}
    (hi : s1.Inv S M B' B L flag c n T D fromN) (hL : D ++ l :: rest = L) (hm : ¬ (flag = true ∧ l = c)) :
    ∃ S' fromN', relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c (l :: rest) S fromN =
      relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c rest S' fromN' ∧
      s1.Inv S' M B' B L flag c n T (D ++ [l]) fromN' := by
  have hlL : l ∈ L := by rw [← hL]; simp
  have hnd := h.nodup
  rw [← hL] at hnd
  have hlD : l ∉ D := fun hl => (List.nodup_append.1 hnd).2.2 l hl l (by simp) rfl
  obtain ⟨ho, hpo, hlo⟩ := h.oldKid hlL hm
  have hsz := hi.size
  have hw : S.IsFree (B ^^^ l) := (hi.free _).2 (Or.inl ⟨h.newFree l hlL, fun l' hl' e => by
    have := xor_inj_right e; subst this; exact hlD hl'⟩)
  have hMS : ¬ S.IsFree M := by have := hi.image_occ h (Or.inr h.Mocc); rwa [h.rσ_M hi.sub] at this
  have hMs : M < S.size := by rw [hsz]; exact h.Mocc.2.1
  have hxw : (ixor (B : Int) (l : Int)).toNat = B ^^^ l := by rw [ixor_ofNat, Int.toNat_natCast]
  obtain ⟨hr2, ha1, hnode1, hnodes1, hfree1, hinfo1, hframe1⟩ :=
    popENode_spec hi.alloc hi.reduced (Int.natCast_nonneg B) (label := l) (by rw [hxw]; exact hw) hMS hMs
  rw [hxw] at hnode1 hnodes1 hfree1
  rw [relocLoop.eq_2]
  generalize hP : S.popENode (B : Int) l (M : Int) = P at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1
  obtain ⟨S1, to⟩ := P
  simp only at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1
  subst hr2
  have hoT : flag = true → B' ^^^ l ≠ T := by
    intro hf e
    have hTc : T = B' ^^^ c := by rw [h.Tslot, ← (h.flagM hf).1, h.bseM]
    exact hm ⟨hf, xor_inj_right (e.trans hTc)⟩
  have hcond : (flag && ((B' ^^^ l : Nat) : Int) == ((T : Nat) : Int)) = false := by
    cases hf : flag
    · rfl
    · simp only [Bool.true_and]
      rw [beq_eq_false_iff_ne]
      exact fun e => hoT hf (by exact_mod_cast e)
  have hr1 : S1.reduced = false := hframe1.reduced.trans hi.reduced
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, ixor_ofNat, Int.toNat_natCast]
  refine ⟨movedStep S1 B B' T c l (rest.headD 0) fromN flag, mvFrom B B' l fromN flag, rfl, ?_⟩
  -- basic facts about the moved child
  have hσo : rσ B' B flag c D (B' ^^^ l) = B' ^^^ l := rσ_unmoved (by
    rintro ⟨l', hl', _, he⟩; have := xor_inj_right he; subst this; exact hlD hl')
  have hoM : B' ^^^ l ≠ M := fun e => h.trie.par_ne h.alloc ho (hpo.trans e.symm)
  have hoS : S.node (B' ^^^ l) = ⟨(s1.node (B' ^^^ l)).base, (M : Int)⟩ := by
    have := hi.node _ (Or.inr ho)
    rw [hσo, ite_eq_right hoM, ite_eq_right ho.1, hpo, h.rσ_M hi.sub] at this
    exact this
  have hoF : ¬ S.IsFree (B' ^^^ l) := by have := hi.image_occ h (Or.inr ho); rwa [hσo] at this
  have hwo : B' ^^^ l ≠ B ^^^ l := h.oldNe hlL hm hlL
  have hws : B ^^^ l < S.size := hw.2.1
  have hwi : B ^^^ l < S1.ninfos.size := by
    rw [hframe1.ninfosSize]; exact hi.alloc.shape.lt_ninfos hws
  have hwa : B ^^^ l < S1.array.size := by
    rw [hframe1.arraySize]; exact hi.alloc.shape.lt_array hws
  -- after linking the new slot into the chain being built
  generalize hS2 : S1.setSibling (B ^^^ l) (rest.headD 0) = S2
  have hn2 : ∀ t, S2.node t = S1.node t := fun t => by rw [← hS2]; rfl
  have hinf2 : ∀ t, S2.info t = if t = B ^^^ l then { S.info (B ^^^ l) with sibling := rest.headD 0 }
      else S.info t := by
    intro t; rw [← hS2]; simp only [setSibling, info_setInfo, hwi, and_true, hinfo1]
    by_cases ht : t = B ^^^ l
    · subst ht; simp
    · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht]
  have hf2 : S1.Frame S2 := by rw [← hS2]; exact frame_setInfo _ _ _
  have ha2 : S2.AllocOK := by rw [← hS2]; exact ha1.setInfo _ _
  -- after copying the base
  have hoS2 : S2.node (B' ^^^ l) = S.node (B' ^^^ l) := by rw [hn2, hnodes1 _ hwo hoF]
  generalize hS3 : S2.setBase (B ^^^ l) (S2.node (B' ^^^ l)).base = S3
  have hwa2 : B ^^^ l < S2.array.size := by rw [hf2.arraySize]; exact hwa
  have hn3 : ∀ t, S3.node t = if t = B ^^^ l then ⟨(s1.node (B' ^^^ l)).base, (M : Int)⟩ else S1.node t := by
    intro t; rw [← hS3, node_setBase]; simp only [hwa2, and_true]
    by_cases ht : t = B ^^^ l
    · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, hoS2, hoS, hn2, hnode1]
    · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, hn2]
  have hinf3 : ∀ t, S3.info t = S2.info t := fun t => by rw [← hS3]; rfl
  have hf3 : S2.Frame S3 := by rw [← hS3]; exact frame_setBase _ _ _
  have hr3 : S3.reduced = false := by rw [← hS3, ← hS2]; exact hr1
  have hfree3 : ∀ t, S3.IsFree t ↔ S.IsFree t ∧ t ≠ B ^^^ l := by
    intro t
    rw [← hfree1 t]
    simp only [IsFree, hf3.size, hf2.size, hn3]
    by_cases ht : t = B ^^^ l
    · subst ht; simp only [↓reduceIte, hnode1]
    · rw [ite_eq_right ht]
  have ha3 : S3.AllocOK := by
    rw [← hS3]
    refine allocOK_setBase ha2 (fun hf => ?_) (by rw [hf2.size, hframe1.size]; exact hws) (fun e => by
      rw [e] at hw; exact not_free_zero S hw) _
    have := hf.2.2; rw [hn2, hnode1] at this; simp at this; omega
  have e3 : mvS3 S1 B B' l (rest.headD 0) = S3 := by rw [← hS3, ← hS2]; rfl
  have hfS3 : S.Frame S3 := hframe1.trans (hf2.trans hf3)
  have hinfS3 : ∀ t, t ≠ B ^^^ l → S3.info t = S.info t := fun t ht => by rw [hinf3, hinf2, ite_eq_right ht]
  have hn3S : ∀ t, t ≠ B ^^^ l → ¬ S.IsFree t → S3.node t = S.node t := fun t ht htf => by
    rw [hn3, ite_eq_right ht, hnodes1 t ht htf]
  -- the children of the moving node, re-parented to its new slot
  obtain ⟨G, hGc, hGkid, hGT, ha4, hf4, hn4, hinf4⟩ : ∃ G : List Nat,
      (∀ t ∈ G, (S.node t).check = ((B' ^^^ l : Nat) : Int) ∧ ¬ S.IsFree t) ∧
      (∀ u, s1.Occ u → s1.par u = B' ^^^ l → u ∈ G) ∧
      (flag = false → B' ^^^ l = n → s1.lab T ∈ D → T ∈ G) ∧
      (mvS4 S1 B B' l (rest.headD 0)).AllocOK ∧ S3.Frame (mvS4 S1 B B' l (rest.headD 0)) ∧
      (∀ t, (mvS4 S1 B B' l (rest.headD 0)).node t =
        if t ∈ G then { S3.node t with check := ((B ^^^ l : Nat) : Int) } else S3.node t) ∧
      (∀ t, (mvS4 S1 B B' l (rest.headD 0)).info t =
        if t = B ^^^ l then { S3.info t with child := if l = 0 then (S3.info t).child else (S.info (B' ^^^ l)).child }
        else S3.info t) := by
    by_cases hl0 : l = 0
    · have hS4 : mvS4 S1 B B' l (rest.headD 0) = S3 := by unfold mvS4; rw [e3, hr3]; simp [hl0]
      rw [hS4]
      refine ⟨[], fun t ht => by simp at ht, fun u hu hpu => ?_, fun hfl hon _ => ?_, ha3, Frame.refl _,
        fun t => by simp, fun t => ?_⟩
      · exact absurd (by rw [hu.check, hpu]) (h.trie.noKids_term h.alloc ⟨ho, hlo.trans hl0⟩ u)
      · exact absurd ⟨h.nocc, by rw [← hon]; exact hlo.trans hl0⟩ h.nnt
      · by_cases ht : t = B ^^^ l
        · subst ht; simp [hl0]
        · rw [ite_eq_right ht]
    · obtain ⟨rest', ht, hnd, hz, hmem⟩ := hi.chainOld h hlL hlD hm hl0
      have hot : ¬ s1.IsTerm (B' ^^^ l) := fun ht' => hl0 (hlo ▸ ht'.2)
      have hob := (h.trie.branch _ ho hot (by simp)).1
      have hbo : (s1.node (B' ^^^ l)).base = (s1.bse (B' ^^^ l) : Int) := bse_cast (by omega)
      have hgc : (S3.info (B' ^^^ l)).child = (S.info (B' ^^^ l)).child := by rw [hinfS3 _ hwo]
      have hn3w : (S3.node (B ^^^ l)).base = (s1.node (B' ^^^ l)).base := by rw [hn3, ite_eq_left rfl]
      have hcond4 : (if S3.reduced = true then decide ((S3.node (B ^^^ l)).base < 0) && l != 0
          else decide ((S3.node (B ^^^ l)).base > 0) && l != 0) = true := by
        rw [hr3, hn3w]; simp [hl0]; omega
      have hS4 : mvS4 S1 B B' l (rest.headD 0) = moveGrandchildren ((B ^^^ l : Nat) : Int) 257
          (S3.setChild (B ^^^ l) (S.info (B' ^^^ l)).child) (S.info (B' ^^^ l)).child := by
        unfold mvS4; rw [e3, hcond4]; simp only [↓reduceIte, hgc]
      rw [hS4]
      have hlen : rest'.length < 257 := by
        have := pigeonhole 256 _ hnd (fun z hzm => (hz z hzm).1); simp at this; omega
      have hwi3 : B ^^^ l < S3.ninfos.size := by rw [hf3.ninfosSize, hf2.ninfosSize]; exact hwi
      obtain ⟨m1, m2, m3, m4⟩ := moveGrandchildren_spec (w := B ^^^ l) (bo := s1.bse (B' ^^^ l)) 257
        (S3.setChild (B ^^^ l) (S.info (B' ^^^ l)).child) _ rest' (ha3.setInfo _ _) hr3
        (by show (S3.node (B ^^^ l)).base = _; rw [hn3w, hbo])
        (ht.congr fun z hzm => by
          rw [sibling_setChild, hinfS3 (s1.bse (B' ^^^ l) ^^^ z) (fun e => (hz z hzm).2.2.2 (by rw [e]; exact hw))])
        hlen
        (fun z hzm => ⟨fun e => (hz z hzm).2.2.2 (by rw [e]; exact hw),
          fun hf' => (hz z hzm).2.2.2 ((hfree3 _).1 hf').1,
          by show _ < S3.size; rw [hf3.size, hf2.size, hframe1.size, hsz]; exact (hz z hzm).2.2.1.2.1,
          (hz z hzm).2.2.1.1⟩)
      refine ⟨((S.info (B' ^^^ l)).child :: rest').map (s1.bse (B' ^^^ l) ^^^ ·), fun t ht' => ?_,
        fun u hu hpu => ?_, fun hfl hon hT => ?_, m1, (frame_setInfo _ _ _).trans m4, fun t => ?_, fun t => ?_⟩
      · obtain ⟨z, hzm, rfl⟩ := List.mem_map.1 ht'
        exact ⟨(hz z hzm).2.1, (hz z hzm).2.2.2⟩
      · have hk := h.trie.kid_par h.alloc hu
        rw [hpu] at hk
        have hzm := (hmem _ (h.trie.parent u hu).2).2 (Or.inl hk)
        have hu' := (h.trie.par_base h.alloc hu).2.2.1
        rw [hpu] at hu'
        exact List.mem_map.2 ⟨_, hzm, hu'⟩
      · have hzm := (hmem c h.cL).2 (Or.inr ⟨hfl, hon, hT, rfl⟩)
        refine List.mem_map.2 ⟨c, hzm, ?_⟩
        rw [hon, ← h.Tslot]
      · rw [m2 t]; rfl
      · rw [m3 t]
        simp only [setChild, info_setInfo, hwi3, and_true]
        by_cases htw : t = B ^^^ l
        · subst htw; simp [hl0]
        · rw [ite_eq_right (Ne.symm htw), ite_eq_right htw]
  -- the combined effect of the first stages, relative to `S`
  have hwG : B ^^^ l ∉ G := fun hm' => (hGc _ hm').2 hw
  have hoSc : (S.node (B' ^^^ l)).check = (M : Int) := by rw [hoS]
  have hoG : B' ^^^ l ∉ G := fun hm' => by
    have := (hGc _ hm').1; rw [hoSc] at this; exact hoM (by exact_mod_cast this.symm)
  have hn4S : ∀ t, t ≠ B ^^^ l → ¬ S.IsFree t → (mvS4 S1 B B' l (rest.headD 0)).node t =
      if t ∈ G then { S.node t with check := ((B ^^^ l : Nat) : Int) } else S.node t := by
    intro t ht htf; rw [hn4, hn3S t ht htf]
  have hn4w : (mvS4 S1 B B' l (rest.headD 0)).node (B ^^^ l) = ⟨(s1.node (B' ^^^ l)).base, (M : Int)⟩ := by
    rw [hn4, ite_eq_right hwG, hn3, ite_eq_left rfl]
  have hfree4 : ∀ t, (mvS4 S1 B B' l (rest.headD 0)).IsFree t ↔ S.IsFree t ∧ t ≠ B ^^^ l := by
    intro t
    rw [← hfree3 t]
    simp only [IsFree, hf4.size, hn4]
    split
    · rename_i htG
      have h1 := (hGc t htG).1
      have h2 := (hGc t htG).2
      have htw : t ≠ B ^^^ l := fun e => hwG (e ▸ htG)
      rw [hn3S t htw h2]
      simp only [h1]
      constructor
      · rintro ⟨_, _, h3⟩; have := Int.natCast_nonneg (B ^^^ l); omega
      · rintro ⟨_, _, h3⟩; have := Int.natCast_nonneg (B' ^^^ l); omega
    · exact Iff.rfl
  have hinf4S : ∀ t, (mvS4 S1 B B' l (rest.headD 0)).info t = if t = B ^^^ l then
      ⟨rest.headD 0, if l = 0 then 0 else (S.info (B' ^^^ l)).child⟩ else S.info t := by
    intro t
    rw [hinf4, hinf3]
    by_cases ht : t = B ^^^ l
    · subst ht
      rw [ite_eq_left rfl, ite_eq_left rfl, hinf2, ite_eq_left rfl, hi.freeInfo _ (Or.inl hw)]
      have hd : (default : NInfo).child = 0 := rfl
      by_cases hl0 : l = 0 <;> simp [hl0, hd]
    · rw [ite_eq_right ht, ite_eq_right ht, hinf2, ite_eq_right ht]
  have hfS4 : S.Frame (mvS4 S1 B B' l (rest.headD 0)) := hfS3.trans hf4
  have hσ' : ∀ t, rσ B' B flag c (D ++ [l]) t = if t = B' ^^^ l then B ^^^ l else rσ B' B flag c D t :=
    rσ_snoc_moved hm
  -- an image is the old slot only for the moving child itself
  have himgO : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c D u = B' ^^^ l → u = B' ^^^ l := by
    intro u hu he
    by_cases hmv : ∃ l' ∈ D, ¬ (flag = true ∧ l' = c) ∧ u = B' ^^^ l'
    · obtain ⟨l', hl', hm', rfl⟩ := hmv
      rw [rσ_moved hl' hm'] at he
      exact absurd he.symm (h.oldNe hlL hm (hi.sub l' hl'))
    · rwa [rσ_unmoved hmv] at he
  have hfromN' : mvFrom B B' l fromN flag = rσ B' B flag c (D ++ [l]) n := by
    rw [hσ', hi.fromN]
    unfold mvFrom
    by_cases hno : n = B' ^^^ l
    · have hfl : flag = false := by
        cases hf : flag
        · rfl
        · exact absurd ((h.flagM hf).1.trans hno) (Ne.symm hoM)
      have h1 : rσ B' B flag c D n = n := by rw [hno]; exact hσo
      rw [h1, ite_eq_left hno, hno, hfl]; simp
    · rw [ite_eq_right hno]
      have h1 : rσ B' B flag c D n ≠ B' ^^^ l := fun e => hno (himgO n (Or.inr h.nocc) e)
      have hb : (((B' ^^^ l : Nat) : Int) == ((rσ B' B flag c D n : Nat) : Int)) = false := by
        rw [beq_eq_false_iff_ne]; exact fun e => h1 (by exact_mod_cast e.symm)
      rw [hb, Bool.and_false]; rfl
  -- facts shared by both endings
  have hlT : flag = false → s1.lab T = l → B' ^^^ l = T := by
    intro hfl hlt
    have := (h.trie.par_base h.alloc h.Tocc).2.2.1
    rw [← h.nflagM hfl, h.bseM, hlt] at this
    exact this
  have hTo : flag = false → B' ^^^ l = T → s1.lab T = l := by
    intro hfl hoT'; rw [← hoT', hlo]
  have hSD : ∀ l' ∈ D ++ [l], l' ∈ L := fun l' hl' => by
    rcases List.mem_append.1 hl' with hl' | hl'
    · exact hi.sub l' hl'
    · simp at hl'; subst hl'; exact hlL
  have himgW : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c D u ≠ B ^^^ l := fun u hu =>
    h.rσ_ne_new hu hlL hlD
  have himgF : ∀ u, (u = 0 ∨ s1.Occ u) → ¬ S.IsFree (rσ B' B flag c D u) := fun u hu => hi.image_occ h hu
  -- an image is in `G` exactly for the children of the moving node
  have himgG : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c D u ∈ G → s1.Occ u ∧ s1.par u = B' ^^^ l := by
    intro u hu hG
    have := (hGc _ hG).1
    rw [hi.node u hu] at this
    rcases hu with rfl | hu
    · simp at this
    · rw [ite_eq_right hu.1] at this
      simp only at this
      have h1 : rσ B' B flag c D (s1.par u) = B' ^^^ l := by exact_mod_cast this
      exact ⟨hu, himgO _ ((h.trie.parent u hu).1.imp id (fun h' => h'.1)) h1⟩
  have hkidσ : ∀ u, s1.Occ u → s1.par u = B' ^^^ l → rσ B' B flag c D u = u := by
    intro u hu hpu
    apply rσ_unmoved
    rintro ⟨l', hl', hm', rfl⟩
    have := (h.oldKid (hi.sub l' hl') hm').2.1
    rw [this] at hpu
    exact hoM hpu.symm
  rw [hfromN']
  unfold movedStep
  by_cases hre : flag = false ∧ B' ^^^ l = T
  · -- the conflicting slot becomes the new child of `n`
    obtain ⟨hfl, hoT'⟩ := hre
    have hc6 : (!flag && ((B' ^^^ l : Nat) : Int) == (T : Int)) = true := by rw [hfl, hoT']; simp
    rw [hc6]; simp only [↓reduceIte]
    unfold mvReuse
    rw [hfromN']
    generalize hS4 : mvS4 S1 B B' l (rest.headD 0) = S4 at ha4 hn4S hn4w hfree4 hinf4S hfS4 ⊢
    have hlT' : s1.lab T = l := hTo hfl hoT'
    have hMn : M ≠ n := by rw [h.nflagM hfl]; exact h.Tpar
    have hTD : s1.lab T ∉ D := by rw [hlT']; exact hlD
    have hbN : (T ^^^ c : Nat) = s1.bse n := by rw [h.Tslot, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    -- the chain of `n` before linking the new child
    obtain ⟨rest', ht, hnd', h256, hk⟩ := hi.nchain hfl
    have hσn' : rσ B' B flag c (D ++ [l]) n = if n = B' ^^^ l then B ^^^ l else rσ B' B flag c D n := hσ' n
    -- the slot holding `n`'s chain head, now and before
    have hhead : (S4.info (rσ B' B flag c (D ++ [l]) n)).child = (S.info (rσ B' B flag c D n)).child := by
      rw [hσn']
      by_cases hno : n = B' ^^^ l
      · rw [ite_eq_left hno, hinf4S, ite_eq_left rfl]
        have hl0 : l ≠ 0 := fun h0 => h.nnt ⟨h.nocc, by rw [hno, hlo, h0]⟩
        have hσn : rσ B' B flag c D n = n := by rw [hno]; exact hσo
        rw [hσn, ← hno]; simp [hl0]
      · rw [ite_eq_right hno, hinf4S, ite_eq_right (himgW n (Or.inr h.nocc))]
    have hslot : ∀ z, z < 256 → s1.Kid n z → s1.Occ (s1.bse n ^^^ z) ∧ s1.par (s1.bse n ^^^ z) = n := by
      intro z hz hkz
      rcases hkz with ⟨h0, _⟩ | hkz
      · exact absurd h0 h.n0
      · have hb := (h.trie.fb_base h.alloc (Or.inr ⟨h.nocc, h.nnt, by simp⟩)).1
        have hch : s1.child n z = some (s1.bse n ^^^ z) := by
          rw [child_of_base h.trie.reduced hb, ite_eq_left hkz]
        obtain ⟨h1, h2, _, _, _⟩ := h.trie.child_some h.alloc hch hz
        exact ⟨h1, h2⟩
    have hkS : ∀ z ∈ (S.info (rσ B' B flag c D n)).child :: rest', s1.Kid n z := fun z hz => by
      rcases (hk z (h256 z hz)).1 hz with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hTD
    have hslotW : ∀ z, z < 256 → s1.Kid n z → s1.bse n ^^^ z ≠ B ^^^ l ∧ s1.bse n ^^^ z ≠ B' ^^^ l := by
      intro z hz hkz
      obtain ⟨h1, h2⟩ := hslot z hz hkz
      refine ⟨fun e => h1.not_free (by rw [e]; exact h.newFree l hlL), fun e => ?_⟩
      rw [e, hpo] at h2; exact hMn h2
    have hft : S4.Tail (s1.bse n) (S4.info (rσ B' B flag c (D ++ [l]) n)).child rest' := by
      rw [hhead]
      refine ht.congr fun z hz => ?_
      have hsl := hslotW z (h256 z hz) (hkS z hz)
      rw [hinf4S, ite_eq_right hsl.1]
    have hfrm : rσ B' B flag c (D ++ [l]) n < S4.ninfos.size :=
      ha4.shape.lt_ninfos (by rw [hfS4.size, hsz]; exact h.rσ_lt hSD (Or.inr h.nocc))
    have hb256 : ∀ z, z < 256 → s1.bse n ^^^ z < S4.ninfos.size := fun z hz =>
      ha4.shape.lt_ninfos (by
        rw [hfS4.size, hsz]
        exact xor_lt_size (h.trie.fb_base h.alloc (Or.inr ⟨h.nocc, h.nnt, by simp⟩)).2.2.1 h.alloc.shape.sizeMod hz)
    have hnd4 : ((S4.info (rσ B' B flag c (D ++ [l]) n)).child :: rest').Nodup := by rw [hhead]; exact hnd'
    have h2564 : ∀ z ∈ (S4.info (rσ B' B flag c (D ++ [l]) n)).child :: rest', z < 256 := by
      rw [hhead]; exact h256
    have hcl : c ∉ (S4.info (rσ B' B flag c (D ++ [l]) n)).child :: rest' := by
      rw [hhead]; intro hc; exact h.ckid (hkS c hc)
    obtain ⟨⟨rest'', ht'', hnd'', hmem''⟩, hch5, hsib5, ⟨i, v, j, w, heq⟩⟩ :=
      pushSibling_spec (s := S4) (frm := rσ B' B flag c (D ++ [l]) n) (b := s1.bse n) (label := c)
        (rest := rest') hb256 hfrm hft hnd4 h2564 h.cL hcl
    rw [hbN]
    generalize hS5 : S4.pushSibling (rσ B' B flag c (D ++ [l]) n) ((s1.bse n : Nat) : Int) c true = S5
      at ht'' hnd'' hmem'' hch5 hsib5 heq ⊢
    have hn5 : ∀ t, S5.node t = S4.node t := fun t => by rw [heq]; rfl
    have hf5 : S4.Frame S5 := by rw [heq]; exact (frame_setInfo _ _ _).trans (frame_setInfo _ _ _)
    have ha5 : S5.AllocOK := by rw [heq]; exact (ha4.setInfo i v).setInfo j w
    have hr5 : (S5.setChild (B' ^^^ l) 0).reduced = false := by
      show S5.reduced = false; rw [hf5.reduced, hfS4.reduced, hi.reduced]
    simp only [hr5, Bool.false_eq_true, ↓reduceIte]
    -- clearing the reused slot's child and writing its node
    have hos4 : B' ^^^ l < S4.size := by rw [hfS4.size, hsz]; exact ho.2.1
    have hoi5 : B' ^^^ l < S5.ninfos.size := by rw [hf5.ninfosSize]; exact ha4.shape.lt_ninfos hos4
    have hoa5 : B' ^^^ l < S5.array.size := by rw [hf5.arraySize]; exact ha4.shape.lt_array hos4
    generalize hS5b : S5.setChild (B' ^^^ l) 0 = S5b
    have hn5b : ∀ t, S5b.node t = S4.node t := fun t => by rw [← hS5b]; exact hn5 t
    have hch5b : ∀ t, (S5b.info t).child = if t = B' ^^^ l then 0 else (S5.info t).child := fun t => by
      rw [← hS5b, child_setChild _ hoi5]
    have hsib5b : ∀ t, (S5b.info t).sibling = (S5.info t).sibling := fun t => by rw [← hS5b, sibling_setChild]
    have hf5b : S5.Frame S5b := by rw [← hS5b]; exact frame_setInfo _ _ _
    have ha5b : S5b.AllocOK := by rw [← hS5b]; exact ha5.setInfo _ _
    have ho4 : S4.node (B' ^^^ l) = ⟨(s1.node (B' ^^^ l)).base, (M : Int)⟩ := by
      rw [hn4S _ hwo hoF, ite_eq_right hoG, hoS]
    have hoF5b : ¬ S5b.IsFree (B' ^^^ l) := fun hf' => by
      have := hf'.2.2; rw [hn5b, ho4] at this; simp only at this; have := Int.natCast_nonneg M; omega
    have hos : B' ^^^ l < S5b.size := by rw [hf5b.size, hf5.size]; exact hos4
    have ha6 : (S5b.setBase (B' ^^^ l) (if (c != 0) = true then -1 else 0)).AllocOK :=
      allocOK_setBase ha5b hoF5b hos ho.1 _
    generalize hS6 : S5b.setBase (B' ^^^ l) (if (c != 0) = true then -1 else 0) = S6 at ha6
    have hoa5b : B' ^^^ l < S5b.array.size := by rw [hf5b.arraySize]; exact hoa5
    have hn6 : ∀ t, S6.node t = if t = B' ^^^ l then ⟨if c ≠ 0 then -1 else 0, (M : Int)⟩ else S4.node t := by
      intro t; rw [← hS6, node_setBase]; simp only [hoa5b, and_true]
      by_cases ht : t = B' ^^^ l
      · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, hn5b, ho4, bne_ite]
      · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, hn5b]
    have hf6 : S5b.Frame S6 := by rw [← hS6]; exact frame_setBase _ _ _
    have hinf6 : ∀ t, S6.info t = S5b.info t := fun t => by rw [← hS6]; rfl
    have hoF6 : ¬ S6.IsFree (B' ^^^ l) := fun hf' => by
      have := hf'.2.2; rw [hn6, ite_eq_left rfl] at this; simp only at this; have := Int.natCast_nonneg M; omega
    have ha7 := allocOK_setCheck ha6 hoF6 (by rw [hf6.size]; exact hos) ho.1
      (Int.natCast_nonneg (rσ B' B flag c (D ++ [l]) n))
    generalize hS7 : S6.setCheck (B' ^^^ l) ((rσ B' B flag c (D ++ [l]) n : Nat) : Int) = S7 at ha7 ⊢
    have hoa6 : B' ^^^ l < S6.array.size := by rw [hf6.arraySize]; exact hoa5b
    have hn7 : ∀ t, S7.node t = if t = B' ^^^ l then
        ⟨if c ≠ 0 then -1 else 0, ((rσ B' B flag c (D ++ [l]) n : Nat) : Int)⟩ else S4.node t := by
      intro t; rw [← hS7, node_setCheck]; simp only [hoa6, and_true]
      by_cases ht : t = B' ^^^ l
      · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, hn6, ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, hn6, ite_eq_right ht]
    have hf7 : S6.Frame S7 := by rw [← hS7]; exact frame_setCheck _ _ _
    have hinf7 : ∀ t, S7.info t = S5b.info t := fun t => by rw [← hS7, ← hinf6 t]; rfl
    have hfS7 : S.Frame S7 := hfS4.trans (hf5.trans (hf5b.trans (hf6.trans hf7)))
    have hfree7 : ∀ t, S7.IsFree t ↔ S4.IsFree t := by
      intro t
      by_cases ht : t = B' ^^^ l
      · subst ht
        constructor
        · intro hf'; have := hf'.2.2; rw [hn7, ite_eq_left rfl] at this; simp only at this
          have := Int.natCast_nonneg (rσ B' B flag c (D ++ [l]) n); omega
        · intro hf'; have := hf'.2.2; rw [ho4] at this; simp only at this; have := Int.natCast_nonneg M; omega
      · simp only [IsFree, hn7, ite_eq_right ht, hfS7.size, hfS4.size]
    -- which slots keep their info
    have himg7 : ∀ u, (u = 0 ∨ s1.Occ u) → rσ B' B flag c (D ++ [l]) u ≠ B' ^^^ l := by
      intro u hu; rw [hσ']; split
      · exact Ne.symm hwo
      · rename_i huo; exact fun e => huo (himgO u hu e)
    have hkidσn : ∀ z, z < 256 → s1.Kid n z → rσ B' B flag c D (s1.bse n ^^^ z) = s1.bse n ^^^ z := by
      intro z hz hkz
      apply rσ_unmoved
      rintro ⟨l', hl', hm', he⟩
      have := (h.oldKid (hi.sub l' hl') hm').2.1
      rw [← he, (hslot z hz hkz).2] at this
      exact hMn this.symm
    have hch7 : ∀ t, t ≠ B' ^^^ l → t ≠ rσ B' B flag c (D ++ [l]) n → (S7.info t).child = (S4.info t).child := by
      intro t h1 h2; rw [hinf7, hch5b, ite_eq_right h1, hch5 t h2]
    have hsib7 : ∀ t, t ≠ B' ^^^ l → (∀ z, z < 256 → s1.Kid n z → t ≠ s1.bse n ^^^ z) →
        (S7.info t).sibling = (S4.info t).sibling := by
      intro t h1 h2
      rw [hinf7, hsib5b]
      apply hsib5
      rintro z (hz | hz)
      · rw [hz, ← h.Tslot, ← hoT']; exact h1
      · rw [hhead] at hz; exact h2 z (h256 z hz) (hkS z hz)
    have hinfo7 : ∀ t, t ≠ B' ^^^ l → t ≠ rσ B' B flag c (D ++ [l]) n →
        (∀ z, z < 256 → s1.Kid n z → t ≠ s1.bse n ^^^ z) → S7.info t = S4.info t := by
      intro t h1 h2 h3
      rw [ninfo_eta (S7.info t), hch7 t h1 h2, hsib7 t h1 h3]
    rw [hhead] at hmem''
    refine ⟨ha7, hfS7.reduced.trans hi.reduced, hfS7.size.trans hsz, hfS7.entries.trans hi.entries, rfl,
      fun t => ?_, fun u hu => ?_, ⟨fun hf' => absurd (hfl.symm.trans hf') (by simp), fun _ _ => ?_⟩,
      fun u hu hun => ?_, ?_, fun l' hl' => ?_, fun u hu h1 h2 => ?_, fun _ => ?_,
      ⟨fun hf' => absurd (hfl.symm.trans hf') (by simp), fun _ _ => ?_⟩, fun t ht => ?_, hSD⟩
    · -- free slots
      rw [hfree7, hfree4, hi.free]
      constructor
      · rintro ⟨h1 | ⟨l', hl', h2, h3, h4⟩, h5⟩
        · exact Or.inl ⟨h1.1, fun l' hl' => by
            rcases List.mem_append.1 hl' with hl' | hl'
            · exact h1.2 l' hl'
            · simp at hl'; subst hl'; exact h5⟩
        · exact Or.inr ⟨l', List.mem_append_left _ hl', h2, h3, h4⟩
      · rintro (⟨h1, h2⟩ | ⟨l', hl', h2, h3, h4⟩)
        · exact ⟨Or.inl ⟨h1, fun l' hl' => h2 l' (List.mem_append_left _ hl')⟩, h2 l (by simp)⟩
        · rcases List.mem_append.1 hl' with hl'' | hl''
          · refine ⟨Or.inr ⟨l', hl'', h2, h3, h4⟩, ?_⟩
            rw [h3]; exact h.oldNe (hi.sub l' hl'') h2 hlL
          · simp at hl''; subst hl''; exact absurd ⟨hfl, h3.trans hoT'⟩ h4
    · -- nodes of images
      rw [hn7, ite_eq_right (himg7 u hu), hσ']
      by_cases huo : u = B' ^^^ l
      · subst huo
        rw [ite_eq_left rfl, hn4w, ite_eq_right hoM, ite_eq_right ho.1, hpo, hσ', ite_eq_right (Ne.symm hoM),
          h.rσ_M hi.sub]
      · rw [ite_eq_right huo, hn4S _ (himgW u hu) (himgF u hu)]
        by_cases hG : rσ B' B flag c D u ∈ G
        · obtain ⟨hu', hpu⟩ := himgG u hu hG
          rw [ite_eq_left hG, hkidσ u hu' hpu]
          have := hi.node u hu
          rw [hkidσ u hu' hpu] at this
          rw [this, hpu, hσ', ite_eq_left rfl]
          simp [hu'.1]
        · rw [ite_eq_right hG, hi.node u hu]
          rcases hu with rfl | hu
          · simp
          · rw [ite_eq_right hu.1, ite_eq_right hu.1, hσ']
            have hpo' : s1.par u ≠ B' ^^^ l := fun hp => hG (by rw [hkidσ u hu hp]; exact hGkid u hu hp)
            rw [ite_eq_right hpo']
    · -- the reused slot
      rw [← hoT', hn7, ite_eq_left rfl]
    · -- child labels of images
      have hne2 : rσ B' B flag c (D ++ [l]) u ≠ rσ B' B flag c (D ++ [l]) n := fun e =>
        hun (h.rσ_inj hSD hu (Or.inr h.nocc) e)
      rw [hch7 _ (himg7 u hu) hne2, hσ']
      by_cases huo : u = B' ^^^ l
      · rw [ite_eq_left huo, hinf4S, ite_eq_left rfl]
        subst huo
        by_cases hl0 : l = 0
        · have hterm0 := (h.trie.term _ ⟨ho, hlo.trans hl0⟩).2.2
          simp only [hl0, ↓reduceIte] at hterm0 ⊢
          exact hterm0.symm
        · simp only [hl0, ↓reduceIte]
          have := hi.child _ (Or.inr ho) hun
          rwa [hσo] at this
      · rw [ite_eq_right huo, hinf4S, ite_eq_right (himgW u hu)]
        exact hi.child u hu hun
    · have hMw : M ≠ B ^^^ l := fun e => h.Mocc.not_free (e ▸ h.newFree l hlL)
      have hMf : M ≠ rσ B' B flag c (D ++ [l]) n := fun e =>
        hMn (h.rσ_inj hSD (Or.inr h.Mocc) (Or.inr h.nocc) ((h.rσ_M hSD).trans e))
      rw [hch7 M (fun e => hoM e.symm) hMf, hinf4S, ite_eq_right hMw]; exact hi.childM
    · -- the chain being built
      have hl'L := hSD l' hl'
      have hn1 : B ^^^ l' ≠ B' ^^^ l := fun e => h.oldNe hlL hm hl'L e.symm
      have hn2 : ∀ z, z < 256 → s1.Kid n z → B ^^^ l' ≠ s1.bse n ^^^ z := fun z hz hkz e =>
        (hslot z hz hkz).1.not_free (by rw [← e]; exact h.newFree l' hl'L)
      rw [hsib7 _ hn1 hn2]
      rcases List.mem_append.1 hl' with hl'' | hl''
      · have hne : l' ≠ l := fun e => hlD (e ▸ hl'')
        rw [hinf4S, ite_eq_right (fun e => hne (xor_inj_right e))]
        exact hi.sibNew l' hl''
      · simp at hl''; subst hl''
        rw [hinf4S, ite_eq_left rfl, ← hL, nextOf_split D (by rw [hL]; exact h.nodup)]
    · -- siblings of nodes that do not move
      have huo : u ≠ B' ^^^ l := fun e => h1 ⟨l, by simp, hm, e⟩
      have hne : ∀ z, z < 256 → s1.Kid n z → rσ B' B flag c D u ≠ s1.bse n ^^^ z := fun z hz hkz e => by
        have he := h.rσ_inj hi.sub hu (Or.inr (hslot z hz hkz).1) (e.trans (hkidσn z hz hkz).symm)
        exact h2 ⟨hfl, by rw [he]; exact (hslot z hz hkz).1, by rw [he]; exact (hslot z hz hkz).2⟩
      have hne1 := himg7 u hu
      rw [hσ', ite_eq_right huo] at hne1 ⊢
      rw [hsib7 _ hne1 hne, hinf4S, ite_eq_right (himgW u hu)]
      exact hi.sibOld u hu (fun ⟨l', hl', h3, h4⟩ => h1 ⟨l', List.mem_append_left _ hl', h3, h4⟩) h2
    · -- the chain of `n`, with the new child linked
      have hh7 : (S7.info (rσ B' B flag c (D ++ [l]) n)).child = (S5.info (rσ B' B flag c (D ++ [l]) n)).child := by
        rw [hinf7, hch5b, ite_eq_right (himg7 n (Or.inr h.nocc))]
      rw [hh7]
      refine ⟨rest'', ht''.congr fun z _ => by rw [hinf7, hsib5b], hnd'', fun z hz => ?_, fun z hz => ?_⟩
      · rcases (hmem'' z).1 hz with hz' | hz'
        · rw [hz']; exact h.cL
        · exact h256 z hz'
      · rw [hmem'' z, hk z hz]
        constructor
        · rintro (hz' | h1 | ⟨h1, _⟩)
          · exact Or.inr ⟨by rw [hlT']; simp, hz'⟩
          · exact Or.inl h1
          · exact absurd h1 hTD
        · rintro (h1 | ⟨_, hz'⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl hz'
    · rw [← hoT', hinf7, hch5b, ite_eq_left rfl]
    · -- free slots have empty info
      have hT' : (S.IsFree t ∧ t ≠ B ^^^ l) ∨ S.size ≤ t := by
        rcases ht with ht | ht
        · exact Or.inl ((hfree4 t).1 ((hfree7 t).1 ht))
        · exact Or.inr (by rw [hfS7.size] at ht; exact ht)
      have hto : t ≠ B' ^^^ l := by
        rintro rfl
        rcases hT' with ⟨h1, _⟩ | h1
        · exact hoF h1
        · rw [hsz] at h1; have := ho.2.1; omega
      have htw : t ≠ B ^^^ l := by
        rintro rfl
        rcases hT' with ⟨_, h1⟩ | h1
        · exact h1 rfl
        · rw [hsz] at h1; have := (h.newFree l hlL).2.1; omega
      have htf : t ≠ rσ B' B flag c (D ++ [l]) n := by
        rintro rfl
        rcases hT' with ⟨h1, h2⟩ | h1
        · by_cases hno : n = B' ^^^ l
          · rw [hσn', ite_eq_left hno] at h2; exact h2 rfl
          · rw [hσn', ite_eq_right hno] at h1; exact himgF n (Or.inr h.nocc) h1
        · rw [hsz] at h1; have := h.rσ_lt hSD (Or.inr h.nocc); omega
      have htk : ∀ z, z < 256 → s1.Kid n z → t ≠ s1.bse n ^^^ z := by
        rintro z hz hkz rfl
        rcases hT' with ⟨h1, _⟩ | h1
        · have := himgF _ (Or.inr (hslot z hz hkz).1); rw [hkidσn z hz hkz] at this; exact this h1
        · rw [hsz] at h1; have := (hslot z hz hkz).1.2.1; omega
      rw [hinfo7 t hto htf htk, hinf4S, ite_eq_right htw]
      apply hi.freeInfo
      rcases hT' with ⟨h1, _⟩ | h1
      · exact Or.inl h1
      · exact Or.inr h1
  · have hc6 : (!flag && ((B' ^^^ l : Nat) : Int) == (T : Int)) = false := by
      cases hf : flag
      · simp only [Bool.not_false, Bool.true_and]
        rw [beq_eq_false_iff_ne]; exact fun e => hre ⟨hf, by exact_mod_cast e⟩
      · rfl
    rw [hc6]; simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hS4 : mvS4 S1 B B' l (rest.headD 0) = S4 at ha4 hn4S hn4w hfree4 hinf4S hfS4 ⊢
    have ho4 : S4.node (B' ^^^ l) = S.node (B' ^^^ l) := by rw [hn4S _ hwo hoF, ite_eq_right hoG]
    have hos4 : B' ^^^ l < S4.size := by rw [hfS4.size, hsz]; exact ho.2.1
    obtain ⟨ha6, hfree6, hnode6, hinfoE6, hinfo6, _, hframe6, _⟩ :=
      pushENode_spec ha4 ho.1 hos4 (by rw [ho4, hoSc]; exact Int.natCast_nonneg M)
    generalize hS6 : S4.pushENode ((B' ^^^ l : Nat) : Int) = S6 at ha6 hfree6 hnode6 hinfoE6 hinfo6 hframe6 ⊢
    have hfS6 : S.Frame S6 := hfS4.trans hframe6
    -- slots other than the two slots of the moving child keep their info
    have hinfS : ∀ t, t ≠ B ^^^ l → t ≠ B' ^^^ l → S6.info t = S.info t := fun t h1 h2 => by
      rw [hinfo6 t h2, hinf4S, ite_eq_right h1]
    have hnodeS : ∀ t, t ≠ B ^^^ l → t ≠ B' ^^^ l → ¬ S.IsFree t → S6.node t =
        if t ∈ G then { S.node t with check := ((B ^^^ l : Nat) : Int) } else S.node t := by
      intro t h1 h2 h3
      rw [hnode6 t h2 (fun hf' => h3 ((hfree4 t).1 hf').1), hn4S t h1 h3]
    have hT6 : flag = false → s1.lab T ∈ D ++ [l] → s1.lab T ∈ D := by
      intro hfl hT
      rcases List.mem_append.1 hT with hT | hT
      · exact hT
      · simp at hT; exact absurd ⟨hfl, hlT hfl hT⟩ hre
    refine ⟨ha6, hfS6.reduced.trans hi.reduced, hfS6.size.trans hsz, hfS6.entries.trans hi.entries, rfl,
      fun t => ?_, fun u hu => ?_, ⟨fun hfl hcD => ?_, fun hfl hT => ?_⟩, fun u hu hun => ?_, ?_, fun l' hl' => ?_,
      fun u hu h1 h2 => ?_, fun hfl => ?_, ⟨fun hfl hcD => ?_, fun hfl hT => ?_⟩, fun t ht => ?_, hSD⟩
    · -- free slots
      rw [hfree6, hfree4, hi.free]
      constructor
      · rintro (⟨h1 | ⟨l', hl', h2, h3, h4⟩, h5⟩ | rfl)
        · exact Or.inl ⟨h1.1, fun l' hl' => by
            rcases List.mem_append.1 hl' with hl' | hl'
            · exact h1.2 l' hl'
            · simp at hl'; subst hl'; exact h5⟩
        · exact Or.inr ⟨l', List.mem_append_left _ hl', h2, h3, h4⟩
        · exact Or.inr ⟨l, by simp, hm, rfl, fun h' => hre ⟨h'.1, h'.2⟩⟩
      · rintro (⟨h1, h2⟩ | ⟨l', hl', h2, h3, h4⟩)
        · exact Or.inl ⟨Or.inl ⟨h1, fun l' hl' => h2 l' (List.mem_append_left _ hl')⟩, h2 l (by simp)⟩
        · rcases List.mem_append.1 hl' with hl'' | hl''
          · refine Or.inl ⟨Or.inr ⟨l', hl'', h2, h3, h4⟩, ?_⟩
            rw [h3]; exact h.oldNe (hi.sub l' hl'') h2 hlL
          · simp at hl''; subst hl''; exact Or.inr h3
    · -- nodes of images
      rw [hσ']
      by_cases huo : u = B' ^^^ l
      · subst huo
        rw [ite_eq_left rfl, hnode6 _ (Ne.symm hwo) (by rw [hfree4]; exact fun h' => h'.2 rfl), hn4w,
          ite_eq_right hoM, ite_eq_right ho.1, hpo, hσ', ite_eq_right (Ne.symm hoM), h.rσ_M hi.sub]
      · rw [ite_eq_right huo]
        have h1 := himgW u hu
        have h2 : rσ B' B flag c D u ≠ B' ^^^ l := fun e => huo (himgO u hu e)
        rw [hnodeS _ h1 h2 (himgF u hu)]
        by_cases hG : rσ B' B flag c D u ∈ G
        · obtain ⟨hu', hpu⟩ := himgG u hu hG
          rw [ite_eq_left hG, hkidσ u hu' hpu]
          have := hi.node u hu
          rw [hkidσ u hu' hpu] at this
          rw [this, hpu, hσ', ite_eq_left rfl]
          simp [hu'.1]
        · rw [ite_eq_right hG, hi.node u hu]
          rcases hu with rfl | hu
          · simp
          · rw [ite_eq_right hu.1, ite_eq_right hu.1, hσ']
            have hpo' : s1.par u ≠ B' ^^^ l := fun hp => hG (by rw [hkidσ u hu hp]; exact hGkid u hu hp)
            rw [ite_eq_right hpo']
    · -- the new child of `M`, if any
      have hcD' : c ∈ D := by
        rcases List.mem_append.1 hcD with h' | h'
        · exact h'
        · simp at h'; exact absurd ⟨hfl, h'.symm⟩ hm
      have hnc := hi.nodeNew.1 hfl hcD'
      have hcw : B ^^^ c ≠ B ^^^ l := fun e => hm ⟨hfl, (xor_inj_right e).symm⟩
      have hco : B ^^^ c ≠ B' ^^^ l := fun e => h.oldNe hlL hm (hi.sub c hcD') e.symm
      have hcF : ¬ S.IsFree (B ^^^ c) := fun hf' => by
        have := hf'.2.2; rw [hnc] at this; simp at this; have := Int.natCast_nonneg M; omega
      have hcG : B ^^^ c ∉ G := fun hG => by
        have := (hGc _ hG).1; rw [hnc] at this; simp at this; exact hoM (by exact_mod_cast this.symm)
      rw [hnodeS _ hcw hco hcF, ite_eq_right hcG]; exact hnc
    · -- the reused conflicting slot (not in this branch)
      have hT' := hT6 hfl hT
      have hnT := hi.nodeNew.2 hfl hT'
      have hTw : T ≠ B ^^^ l := fun e => h.Tocc.not_free (by rw [e]; exact h.newFree l hlL)
      have hTo' : T ≠ B' ^^^ l := fun e => hre ⟨hfl, e.symm⟩
      have hTF : ¬ S.IsFree T := fun hf' => by
        have := hf'.2.2; rw [hnT] at this; simp at this; have := Int.natCast_nonneg (rσ B' B flag c D n); omega
      rw [hnodeS _ hTw hTo' hTF, hσ']
      by_cases hno : n = B' ^^^ l
      · have hTG := hGT hfl hno.symm hT'
        rw [ite_eq_left hTG, ite_eq_left hno, hnT]
      · have hTG : T ∉ G := fun hG => by
          have := (hGc _ hG).1; rw [hnT] at this; simp only at this
          exact hno (himgO n (Or.inr h.nocc) (by exact_mod_cast this))
        rw [ite_eq_right hTG, ite_eq_right hno, hnT]
    · -- child labels of images
      rw [hσ']
      by_cases huo : u = B' ^^^ l
      · rw [ite_eq_left huo, hinfo6 _ (Ne.symm hwo), hinf4S, ite_eq_left rfl]
        subst huo
        by_cases hl0 : l = 0
        · have hterm0 := (h.trie.term _ ⟨ho, hlo.trans hl0⟩).2.2
          simp only [hl0, ↓reduceIte] at hterm0 ⊢
          exact hterm0.symm
        · simp only [hl0, ↓reduceIte]
          have := hi.child _ (Or.inr ho) hun
          rwa [hσo] at this
      · rw [ite_eq_right huo, hinfS _ (himgW u hu) (fun e => huo (himgO u hu e))]
        exact hi.child u hu hun
    · have hMw : M ≠ B ^^^ l := fun e => h.Mocc.not_free (e ▸ h.newFree l hlL)
      rw [hinfS M hMw (fun e => hoM e.symm)]; exact hi.childM
    · rcases List.mem_append.1 hl' with hl'' | hl''
      · have hne : l' ≠ l := fun e => hlD (e ▸ hl'')
        rw [hinfS _ (fun e => hne (xor_inj_right e)) (fun e => h.oldNe hlL hm (hi.sub l' hl'') e.symm)]
        exact hi.sibNew l' hl''
      · simp at hl''; subst hl''
        rw [hinfo6 _ (Ne.symm hwo), hinf4S, ite_eq_left rfl, ← hL, nextOf_split D (by rw [hL]; exact h.nodup)]
    · have huo : u ≠ B' ^^^ l := fun e => h1 ⟨l, by simp, hm, e⟩
      rw [hσ', ite_eq_right huo, hinfS _ (himgW u hu) (fun e => huo (himgO u hu e))]
      exact hi.sibOld u hu (fun ⟨l', hl', h3, h4⟩ => h1 ⟨l', List.mem_append_left _ hl', h3, h4⟩) h2
    · -- the chain of `n`
      obtain ⟨rest', ht, hnd', h256, hk⟩ := hi.nchain hfl
      have hT' : ∀ x, (s1.lab T ∈ D ++ [l] ∧ x = c) ↔ (s1.lab T ∈ D ∧ x = c) := fun x =>
        ⟨fun ⟨a, b⟩ => ⟨hT6 hfl a, b⟩, fun ⟨a, b⟩ => ⟨List.mem_append_left _ a, b⟩⟩
      have hMn : M ≠ n := by rw [h.nflagM hfl]; exact h.Tpar
      -- the slots of `n`'s chain are not slots of the moving child
      have hslot : ∀ z, z < 256 → (s1.Kid n z ∨ (s1.lab T ∈ D ∧ z = c)) →
          s1.bse n ^^^ z ≠ B ^^^ l ∧ s1.bse n ^^^ z ≠ B' ^^^ l := by
        intro z hz hkz
        rcases hkz with hkz | ⟨_, rfl⟩
        · rcases hkz with ⟨h0, _⟩ | hkz
          · exact absurd h0 h.n0
          · have hb := (h.trie.fb_base h.alloc (Or.inr ⟨h.nocc, h.nnt, by simp⟩)).1
            have hch : s1.child n z = some (s1.bse n ^^^ z) := by
              rw [child_of_base h.trie.reduced hb, ite_eq_left hkz]
            obtain ⟨h1, h2, _, _, _⟩ := h.trie.child_some h.alloc hch hz
            refine ⟨fun e => h1.not_free (by rw [e]; exact h.newFree l hlL), fun e => ?_⟩
            rw [e, hpo] at h2; exact hMn h2
        · rw [← h.Tslot]
          exact ⟨fun e => h.Tocc.not_free (by rw [e]; exact h.newFree l hlL), fun e => hre ⟨hfl, e.symm⟩⟩
      rw [hσ']
      by_cases hno : n = B' ^^^ l
      · rw [ite_eq_left hno]
        have hl0 : l ≠ 0 := fun h0 => h.nnt ⟨h.nocc, by rw [hno, hlo, h0]⟩
        have hσn : rσ B' B flag c D n = n := by rw [hno]; exact hσo
        rw [hσn] at ht hnd' h256 hk
        have hch : (S6.info (B ^^^ l)).child = (S.info n).child := by
          rw [hinfo6 _ (Ne.symm hwo), hinf4S, ite_eq_left rfl]; simp [hl0, hno]
        rw [hch]
        refine ⟨rest', ht.congr fun z hz => ?_, hnd', h256, fun l'' hl'' => by rw [hk l'' hl'', hT' l'']⟩
        have hsl := hslot z (h256 z hz) ((hk z (h256 z hz)).1 hz)
        rw [hinfS _ hsl.1 hsl.2]
      · rw [ite_eq_right hno]
        have hne1 : rσ B' B flag c D n ≠ B ^^^ l := himgW n (Or.inr h.nocc)
        have hne2 : rσ B' B flag c D n ≠ B' ^^^ l := fun e => hno (himgO n (Or.inr h.nocc) e)
        rw [hinfS _ hne1 hne2]
        refine ⟨rest', ht.congr fun z hz => ?_, hnd', h256, fun l'' hl'' => by rw [hk l'' hl'', hT' l'']⟩
        have hsl := hslot z (h256 z hz) ((hk z (h256 z hz)).1 hz)
        rw [hinfS _ hsl.1 hsl.2]
    · have hcD' : c ∈ D := by
        rcases List.mem_append.1 hcD with h' | h'
        · exact h'
        · simp at h'; exact absurd ⟨hfl, h'.symm⟩ hm
      have hcw : B ^^^ c ≠ B ^^^ l := fun e => hm ⟨hfl, (xor_inj_right e).symm⟩
      have hco : B ^^^ c ≠ B' ^^^ l := fun e => h.oldNe hlL hm (hi.sub c hcD') e.symm
      rw [hinfS _ hcw hco]; exact hi.childNew.1 hfl hcD'
    · have hT' := hT6 hfl hT
      have hTw : T ≠ B ^^^ l := fun e => h.Tocc.not_free (by rw [e]; exact h.newFree l hlL)
      have hTo' : T ≠ B' ^^^ l := fun e => hre ⟨hfl, e.symm⟩
      rw [hinfS _ hTw hTo']; exact hi.childNew.2 hfl hT'
    · -- free slots have empty info
      by_cases hto : t = B' ^^^ l
      · rw [hto]; exact hinfoE6
      · have htw : t ≠ B ^^^ l := by
          intro e; subst e
          rcases ht with ht | ht
          · rcases (hfree6 _).1 ht with h' | h'
            · exact ((hfree4 _).1 h').2 rfl
            · exact hwo h'.symm
          · rw [hfS6.size] at ht; omega
        rw [hinfS t htw hto]
        apply hi.freeInfo
        rcases ht with ht | ht
        · rcases (hfree6 _).1 ht with h' | h'
          · exact Or.inl ((hfree4 _).1 h').1
          · exact absurd h' hto
        · exact Or.inr (by rw [hfS6.size] at ht; exact ht)

/-- **The relocation loop**: from any state satisfying the invariant for a prefix `D` of `L`, the
loop over the rest of `L` ends in a state satisfying it for all of `L`. -/
theorem relocLoop_spec (h : s1.Setup M B' B L flag c n T) :
    ∀ (rest D : List Nat) (S : Cedar) (fromN : Nat), D ++ rest = L → s1.Inv S M B' B L flag c n T D fromN →
      s1.Inv (relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c rest S fromN).1 M B' B L flag c n T L
        (relocLoop (B : Int) (M : Int) (B' : Int) (T : Int) flag c rest S fromN).2
  | [], D, S, fromN, hL, hi => by
    simp only [List.append_nil] at hL; subst hL; exact hi
  | l :: rest, D, S, fromN, hL, hi => by
    by_cases hm : flag = true ∧ l = c
    · obtain ⟨hf, hlc⟩ := hm
      rw [hlc] at hL ⊢
      obtain ⟨S', he, hi'⟩ := relocStep_new h hi hL hf
      rw [he]
      exact relocLoop_spec h rest (D ++ [c]) S' fromN (by rw [List.append_assoc]; exact hL) hi'
    · obtain ⟨S', fromN', he, hi'⟩ := relocStep_moved h hi hL hm
      rw [he]
      exact relocLoop_spec h rest (D ++ [l]) S' fromN' (by rw [List.append_assoc]; exact hL) hi'

end Step

end Cedar
end Cedarwood
