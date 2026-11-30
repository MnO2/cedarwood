/-
# The trie invariant

`TrieOK s` is the structural invariant of a default-layout trie: the part of what
`validate_trie_graph` checks that is about the trie rather than the allocator.

* The root has base `0` and child label `0`. It acts as its own phantom terminal: its sibling
  chain is read starting from its own `sibling` field, exactly as `pop_sibling`, `push_sibling`,
  `begin` and `erase__` read it.
* Every occupied slot hangs below a branch node (the root or a non-terminal) under a byte label,
  and is reachable by `walk` from the root.
* A branch node other than the root has a base in `256 .. size`, and its **sibling chain** — the
  first label in `child`, then the `sibling` fields of the children — lists exactly its children,
  each once. In particular it has at least one child, and a terminal child (label `0`) can only
  come first.
* A terminal (the child labelled `0`) holds a value in `0 ..= MAX_VALUE` and has child label `0`.
* Free and inactive slots have zero node info.

`TrieCore s (some d)` is the same invariant with one exceptional node `d`: occupied, not a
terminal, without children, and exempt from the branch conditions. It describes the states in the
middle of an insertion (`d` has just been created and has no base yet) and of a deletion (`d` has
just lost its last child). `TrieOK s` is `TrieCore s none`.

With the allocator invariant it implies the lookup invariant (`TrieOK.safeInv`), and it holds for
the empty trie (`empty_trieOK`) and after overwriting a stored value (`updateBytes_overwrite_trieOK`).
-/
import Cedarwood.Init
import Cedarwood.Mutation

namespace Cedarwood
namespace Cedar

/-! ## Definitions -/

/-- A slot holding a trie node other than the root: active, with a parent link. -/
def Occ (s : Cedar) (t : Nat) : Prop := t ≠ 0 ∧ t < s.size ∧ 0 ≤ (s.node t).check

/-- The parent of a slot (its `check`). -/
def par (s : Cedar) (t : Nat) : Nat := (s.node t).check.toNat

/-- The base of a slot, as a slot index. -/
def bse (s : Cedar) (t : Nat) : Nat := (s.node t).base.toNat

/-- The label under which an occupied slot hangs below its parent. -/
def lab (s : Cedar) (t : Nat) : Nat := t ^^^ s.bse (s.par t)

/-- A terminal: the child labelled `0` of its parent. -/
def IsTerm (s : Cedar) (t : Nat) : Prop := s.Occ t ∧ s.lab t = 0

/-- `l` labels a child of `n`. The root's label `0` is its phantom terminal (slot `0` itself). -/
def Kid (s : Cedar) (n l : Nat) : Prop := (n = 0 ∧ l = 0) ∨ (s.node (s.bse n ^^^ l)).check = n

/-- In the sibling chain of a node with base `b`, the labels after `x` are `L`, and then the chain
ends: `sibling[b ^ x]` is the first of `L`, and so on; the last one's `sibling` is `0`. -/
def Tail (s : Cedar) (b : Nat) : Nat → List Nat → Prop
  | x, [] => (s.info (b ^^^ x)).sibling = 0
  | x, y :: ys => (s.info (b ^^^ x)).sibling = y ∧ y ≠ 0 ∧ Tail s b y ys

/-- The sibling chain of `n`, starting at its `child` label, lists exactly its children, each once. -/
def ChainOK (s : Cedar) (n : Nat) : Prop :=
  ∃ rest, s.Tail (s.bse n) (s.info n).child rest ∧ ((s.info n).child :: rest).Nodup ∧
    (∀ l ∈ (s.info n).child :: rest, l < 256) ∧
    ∀ l, l < 256 → (l ∈ (s.info n).child :: rest ↔ s.Kid n l)

/-- The trie invariant, with an optional exceptional node (see the module comment). -/
structure TrieCore (s : Cedar) (x : Option Nat) : Prop where
  reduced : s.reduced = false
  rootBase : (s.node 0).base = 0
  rootChild : (s.info 0).child = 0
  rootChain : s.ChainOK 0
  parent : ∀ t, s.Occ t → (s.par t = 0 ∨ (s.Occ (s.par t) ∧ ¬ s.IsTerm (s.par t))) ∧ s.lab t < 256
  branch : ∀ n, s.Occ n → ¬ s.IsTerm n → x ≠ some n →
    256 ≤ (s.node n).base ∧ (s.node n).base < s.size ∧ s.ChainOK n
  term : ∀ t, s.IsTerm t → 0 ≤ (s.node t).base ∧ (s.node t).base ≤ MAX_VALUE ∧ (s.info t).child = 0
  exc : ∀ d, x = some d → s.Occ d ∧ ¬ s.IsTerm d ∧ ∀ u, (s.node u).check ≠ d
  freeInfo : ∀ t, (s.IsFree t ∨ s.size ≤ t) → s.info t = default
  reach : ∀ t, s.Occ t → ∃ P, s.walk 0 P = some t

/-- The trie invariant. -/
abbrev TrieOK (s : Cedar) : Prop := s.TrieCore none

/-! ## Arithmetic and small facts -/

theorem pigeonhole : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, L, hnd, h => by
    have h1 : (L.erase n).length ≤ n := pigeonhole n (L.erase n) (hnd.erase n) (fun x hx => by
      have hx' := (List.Nodup.mem_erase_iff hnd).1 hx
      have := h x hx'.2
      omega)
    by_cases hn : n ∈ L
    · rw [List.length_erase_of_mem hn] at h1; omega
    · rw [List.erase_of_not_mem hn] at h1; omega

theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_lab {b t : Nat} : b ^^^ (t ^^^ b) = t := by
  rw [Nat.xor_comm t b, xor_cancel_left]

theorem Occ.check {s : Cedar} {t : Nat} (h : s.Occ t) : (s.node t).check = (s.par t : Int) := by
  simp only [par]; rw [Int.toNat_of_nonneg h.2.2]

theorem check_eq_par {s : Cedar} {t n : Nat} (h : (s.node t).check = (n : Int)) : s.par t = n := by
  simp only [par, h, Int.toNat_natCast]

/-- `child` for a node with a nonnegative base, in `Nat` arithmetic. -/
theorem child_of_base {s : Cedar} (hr : s.reduced = false) {n : Nat} (hb : 0 ≤ (s.node n).base)
    (c : Nat) : s.child n c =
      if (s.node (s.bse n ^^^ c)).check = n then some (s.bse n ^^^ c) else none := by
  unfold child
  rw [baseOf_default s hr, ixor_toNat hb]
  rfl

theorem bse_cast {s : Cedar} {n : Nat} (hb : 0 ≤ (s.node n).base) : (s.node n).base = (s.bse n : Int) := by
  simp only [bse]; rw [Int.toNat_of_nonneg hb]

/-! ## Tails of sibling chains -/

theorem Tail.ne_zero {s : Cedar} {b : Nat} : ∀ {x : Nat} {L : List Nat}, s.Tail b x L → ∀ z ∈ L, z ≠ 0
  | _, [], _, _, hz => absurd hz List.not_mem_nil
  | _, y :: ys, h, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.2.1
    · exact Tail.ne_zero h.2.2 z hz

/-- A tail only depends on the `sibling` fields of its members' slots. -/
theorem Tail.congr {s s' : Cedar} {b : Nat} : ∀ {x : Nat} {L : List Nat}, s.Tail b x L →
    (∀ z ∈ x :: L, (s'.info (b ^^^ z)).sibling = (s.info (b ^^^ z)).sibling) → s'.Tail b x L
  | x, [], h, hs => by
    show (s'.info (b ^^^ x)).sibling = 0
    rw [hs x List.mem_cons_self]; exact h
  | x, y :: ys, h, hs => by
    refine ⟨by rw [hs x List.mem_cons_self]; exact h.1, h.2.1, Tail.congr h.2.2 fun z hz => ?_⟩
    exact hs z (List.mem_cons_of_mem x hz)

/-- `child_labels`' loop reads a tail. -/
theorem childLabelsLoop_tail {s : Cedar} {b : Nat} : ∀ {x : Nat} {L : List Nat} (fuel : Nat),
    s.Tail b x L → L.length ≤ fuel →
    s.childLabelsLoop (b : Int) fuel (s.info (b ^^^ x)).sibling = L
  | x, [], fuel, h, _ => by
    have h' : (s.info (b ^^^ x)).sibling = 0 := h
    cases fuel <;> simp [childLabelsLoop, h']
  | x, y :: ys, fuel, h, hf => by
    obtain ⟨h1, h2, h3⟩ := h
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hy : (y == 0) = false := by simpa using h2
      simp only [childLabelsLoop, h1, hy, Bool.false_eq_true, ↓reduceIte, ixor_ofNat, Int.toNat_natCast]
      rw [childLabelsLoop_tail fuel h3 (by simp at hf; omega)]

/-! ## Basic consequences of the invariant -/

section Basic
variable {s : Cedar} {x : Option Nat}

theorem TrieCore.par_branch (h : s.TrieCore x) {t : Nat} (ht : s.Occ t) :
    s.par t = 0 ∨ (s.Occ (s.par t) ∧ ¬ s.IsTerm (s.par t) ∧ x ≠ some (s.par t)) := by
  rcases (h.parent t ht).1 with h0 | ⟨h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨h1, h2, fun hx => ?_⟩
    exact (h.exc _ hx).2.2 t ht.check

/-- The parent of an occupied slot has a base in range, and the slot is `base ^ label`. -/
theorem TrieCore.par_base (h : s.TrieCore x) (ha : s.AllocOK) {t : Nat} (ht : s.Occ t) :
    0 ≤ (s.node (s.par t)).base ∧ (s.node (s.par t)).base < s.size ∧
      s.bse (s.par t) ^^^ s.lab t = t ∧ s.lab t < 256 := by
  have hlab := (h.parent t ht).2
  have hx : s.bse (s.par t) ^^^ s.lab t = t := by simp only [lab]; exact xor_lab
  rcases h.par_branch ht with h0 | ⟨h1, h2, h3⟩
  · rw [h0, h.rootBase]
    have := ha.shape.sizeLo
    exact ⟨Int.le_refl 0, by omega, h0 ▸ hx, hlab⟩
  · have := h.branch _ h1 h2 h3
    exact ⟨by omega, this.2.1, hx, hlab⟩

/-- An occupied slot is a child of its parent. -/
theorem TrieCore.kid_par (h : s.TrieCore x) (ha : s.AllocOK) {t : Nat} (ht : s.Occ t) :
    s.Kid (s.par t) (s.lab t) := by
  right
  rw [(h.par_base ha ht).2.2.1]
  exact ht.check

/-- Only the root and occupied slots can be the parent of a slot. -/
theorem TrieCore.check_eq_occ (h : s.TrieCore x) (ha : s.AllocOK) {u n : Nat}
    (hu : (s.node u).check = (n : Int)) (hn : n ≠ 0) :
    s.Occ u ∧ s.par u = n ∧ s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n := by
  have hu0 : u ≠ 0 := by intro e; subst e; rw [ha.rootCheck] at hu; omega
  have hus : u < s.size := by
    apply Decidable.byContradiction; intro hlt
    rw [ha.inactiveNode u (by omega)] at hu
    have h0 : (default : Node).check = 0 := rfl
    exact hn (by omega)
  have hocc : s.Occ u := ⟨hu0, hus, by rw [hu]; exact Int.natCast_nonneg n⟩
  have hp : s.par u = n := check_eq_par hu
  rcases h.par_branch hocc with h0 | ⟨h1, h2, h3⟩
  · exact absurd (hp ▸ h0) hn
  · exact ⟨hocc, hp, hp ▸ h1, hp ▸ h2, hp ▸ h3⟩

/-- Terminals and the exceptional node have no children. -/
theorem TrieCore.noKids_term (h : s.TrieCore x) (ha : s.AllocOK) {t : Nat} (ht : s.IsTerm t) :
    ∀ u, (s.node u).check ≠ (t : Int) := fun _ hu => (h.check_eq_occ ha hu ht.1.1).2.2.2.1 ht

theorem TrieCore.noKids_exc (h : s.TrieCore x) {d : Nat} (hd : x = some d) :
    ∀ u, (s.node u).check ≠ (d : Int) := (h.exc d hd).2.2

/-- A node without children has no `child` transitions. -/
theorem child_none_of_noKids {s : Cedar} {n : Nat} (hn : ∀ u, (s.node u).check ≠ (n : Int)) (c : Nat) :
    s.child n c = none := by
  unfold child
  rw [ite_eq_right (hn _)]

/-- The base of a node that can have children: the root's is `0`, a branch's is in
`256 .. size`. -/
theorem TrieCore.fb_base (h : s.TrieCore x) (ha : s.AllocOK) {n : Nat}
    (hn : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)) :
    0 ≤ (s.node n).base ∧ (s.node n).base < s.size ∧ s.bse n < s.size ∧ (n ≠ 0 → 256 ≤ s.bse n) := by
  rcases hn with rfl | ⟨h1, h2, h3⟩
  · have := ha.shape.sizeLo
    simp only [bse, h.rootBase]; omega
  · have := h.branch n h1 h2 h3
    simp only [bse]; omega

/-- One step of a walk from the root or an occupied node, under a byte label. -/
theorem TrieCore.child_some (h : s.TrieCore x) (ha : s.AllocOK) {n c m : Nat}
    (hc : s.child n c = some m) (hc256 : c < 256) :
    s.Occ m ∧ s.par m = n ∧ s.lab m = c ∧ m = s.bse n ^^^ c ∧
      (n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n)) := by
  have hck := child_check hc
  have hm0 : m ≠ 0 := by intro e; subst e; rw [ha.rootCheck] at hck; omega
  have hfb : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ x ≠ some n) := by
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · exact Or.inr (h.check_eq_occ ha hck hn0).2.2
  have hb := h.fb_base ha hfb
  rw [child_of_base h.reduced hb.1] at hc
  split at hc
  · cases hc
    have hms : s.bse n ^^^ c < s.size := by
      rcases hfb with rfl | _
      · simp only [bse, h.rootBase, Int.toNat_zero, Nat.zero_xor]
        have := ha.shape.sizeLo; omega
      · exact xor_lt_size hb.2.2.1 ha.shape.sizeMod hc256
    have hp : s.par (s.bse n ^^^ c) = n := check_eq_par hck
    refine ⟨⟨hm0, hms, by rw [hck]; exact Int.natCast_nonneg n⟩, hp, ?_, rfl, hfb⟩
    simp only [lab, hp]
    rw [Nat.xor_comm, xor_cancel_left]
  · cases hc

/-- A walk along a byte path ends at the root (empty path) or at an occupied slot. -/
theorem TrieCore.walk_bytes (h : s.TrieCore x) (ha : s.AllocOK) :
    ∀ (P : List Nat) {n : Nat}, Bytes P → s.walk 0 P = some n → (P = [] ∧ n = 0) ∨ s.Occ n := by
  intro P
  induction P using snoc_induction with
  | nil => intro n _ hw; simp at hw; exact Or.inl ⟨rfl, hw.symm⟩
  | snoc P c _ =>
    intro n hb hw
    rw [walk_snoc] at hw
    cases hwP : s.walk 0 P with
    | none => simp [hwP] at hw
    | some p =>
      simp only [hwP, Option.bind_some] at hw
      exact Or.inr (h.child_some ha hw (hb c (by simp))).1

/-- The path to the root or to an occupied slot is a byte string. -/
theorem TrieCore.walk_node_bytes (h : s.TrieCore x) (ha : s.AllocOK) :
    ∀ (P : List Nat) {n : Nat}, s.walk 0 P = some n → (n = 0 ∨ s.Occ n) → Bytes P := by
  intro P
  induction P using snoc_induction with
  | nil => intro _ _ _; simp [Bytes]
  | snoc P c ih =>
    intro n hw hn
    rw [walk_snoc] at hw
    cases hwP : s.walk 0 P with
    | none => simp [hwP] at hw
    | some p =>
      simp only [hwP, Option.bind_some] at hw
      have hck := child_check hw
      have hn' : s.Occ n := by
        rcases hn with rfl | hn
        · rw [ha.rootCheck] at hck; omega
        · exact hn
      have hfb : p = 0 ∨ (s.Occ p ∧ ¬ s.IsTerm p ∧ x ≠ some p) := by
        by_cases hp0 : p = 0
        · exact Or.inl hp0
        · exact Or.inr (h.check_eq_occ ha hck hp0).2.2
      have hP := ih hwP (hfb.imp id (fun h => h.1))
      have heq := child_eq hw
      rw [baseOf_default s h.reduced, ixor_toNat (h.fb_base ha hfb).1] at heq
      have hpar : s.par n = p := check_eq_par hck
      have hlab : s.lab n = c := by
        show n ^^^ s.bse (s.par n) = c
        rw [hpar, heq]
        show (s.bse p ^^^ c) ^^^ s.bse p = c
        rw [Nat.xor_comm, xor_cancel_left]
      intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · exact hP d hd
      · simp at hd; subst hd; rw [← hlab]; exact (h.parent n hn').2

/-- Only byte keys can be stored. -/
theorem TrieCore.contents_bytes (h : s.TrieCore x) (ha : s.AllocOK) {k : List Nat} {v : Int}
    (hc : s.contents k = some v) : Bytes k := by
  obtain ⟨hk, n, hw, hck, _⟩ := contents_some hc
  apply h.walk_node_bytes ha k hw
  by_cases hn0 : n = 0
  · subst hn0; exact absurd (walk_root_ne ha.rootCheck hk.1 hw) (by simp)
  · exact Or.inr (h.check_eq_occ ha hck hn0).2.2.1

theorem TrieCore.contents_nonbytes (h : s.TrieCore x) (ha : s.AllocOK) {k : List Nat}
    (hk : ¬ Bytes k) : s.contents k = none := by
  cases hc : s.contents k with
  | none => rfl
  | some v => exact absurd (h.contents_bytes ha hc) hk

/-- The root's chain starts with its phantom terminal. -/
theorem ChainOK.root_child {s : Cedar} (h : s.ChainOK 0) : (s.info 0).child = 0 := by
  obtain ⟨rest, ht, _, _, hk⟩ := h
  have h0 := (hk 0 (by decide)).2 (Or.inl ⟨rfl, rfl⟩)
  rcases List.mem_cons.1 h0 with h0 | h0
  · exact h0.symm
  · exact absurd rfl (ht.ne_zero 0 h0)

end Basic

/-! ## The invariant implies the lookup invariant -/

/-- **A well-formed trie satisfies the lookup invariant** of `find_safe`. -/
theorem TrieOK.safeInv {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) : s.SafeInv := by
  refine ⟨h.reduced, ha.shape, fun P n hP hPb hw => ?_⟩
  rcases h.walk_bytes ha P hPb hw with ⟨rfl, rfl⟩ | hn
  · rw [h.rootBase]; have := ha.shape.sizeLo; simp; omega
  · -- the last label is not `0`, so `n` is a branch
    have hP0 : P ≠ [] := by rintro rfl; simp at hw; subst hw; exact hn.1 rfl
    obtain ⟨Q, c, rfl⟩ : ∃ Q c, P = Q ++ [c] := ⟨P.dropLast, P.getLast hP0,
      (List.dropLast_concat_getLast hP0).symm⟩
    rw [walk_snoc] at hw
    cases hwQ : s.walk 0 Q with
    | none => simp [hwQ] at hw
    | some p =>
      simp only [hwQ, Option.bind_some] at hw
      have hc := h.child_some ha hw (hPb c (by simp))
      have hc0 : c ≠ 0 := fun e => hP (by simp [e])
      have hnt : ¬ s.IsTerm n := fun ht => hc0 (hc.2.2.1 ▸ ht.2)
      have := h.branch n hn hnt (by simp)
      constructor
      · omega
      · omega

end Cedar
end Cedarwood

namespace Cedarwood
namespace Cedar

/-! ## The empty trie -/

theorem walk_congr {s s' : Cedar} (h : ∀ n c, s'.child n c = s.child n c) :
    ∀ (P : List Nat) (n : Nat), s'.walk n P = s.walk n P := by
  intro P
  induction P with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    rw [walk_cons, walk_cons, h]
    cases s.child n c with
    | none => rfl
    | some t => exact ih t

/-- **The empty trie is well formed.** -/
theorem empty_trieOK {ordered : Bool} {maxTrial : Int} : (empty false ordered maxTrial).TrieOK := by
  generalize hs : empty false ordered maxTrial = s
  have hnode : ∀ i, s.node i = if i < 256 then initialNode false i else default := by
    rw [← hs]; exact empty_node false ordered maxTrial
  have hinfo : ∀ i, s.info i = default := by
    intro i; rw [← hs]
    simp only [info, empty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hsize : s.size = 256 := by rw [← hs]; rfl
  have hred : s.reduced = false := by rw [← hs]; rfl
  have hnocc : ∀ t, ¬ s.Occ t := by
    intro t ⟨h0, hlt, hc⟩
    rw [hsize] at hlt
    rw [hnode, ite_eq_left hlt] at hc
    simp only [initialNode, h0, ↓reduceIte] at hc
    omega
  have hb0 : (s.node 0).base = 0 := by rw [hnode, ite_eq_left (by decide)]; rfl
  have hbse0 : s.bse 0 = 0 := by simp [bse, hb0]
  refine ⟨hred, hb0, (by rw [hinfo]; rfl), ?_, fun t ht => absurd ht (hnocc t),
    fun n hn => absurd hn (hnocc n), fun t ht => absurd ht.1 (hnocc t), fun d hd => (by cases hd),
    fun t _ => hinfo t, fun t ht => absurd ht (hnocc t)⟩
  refine ⟨[], ?_, by simp, ?_, fun l hl => ?_⟩
  · show (s.info (s.bse 0 ^^^ (s.info 0).child)).sibling = 0
    rw [hinfo]; rfl
  · intro l hl; rw [hinfo] at hl; simp at hl; subst hl; decide
  · rw [hinfo]
    simp only [List.mem_singleton, Kid, hbse0, Nat.zero_xor]
    show l = 0 ↔ (True ∧ l = 0) ∨ (s.node l).check = ((0 : Nat) : Int)
    rw [hnode, ite_eq_left hl]
    by_cases h0 : l = 0
    · simp [h0]
    · simp only [initialNode, h0, ↓reduceIte, true_and, false_or, false_iff]
      omega

/-! ## Overwriting a value -/

/-- Writing a valid value into a terminal preserves the invariant. -/
theorem TrieCore.setBase_term {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK)
    {t : Nat} (ht : s.IsTerm t) {v : Int} (hv : ValidValue v) : (s.setBase t v).TrieCore x := by
  have hta : t < s.array.size := ha.shape.lt_array ht.1.2.1
  have hnode : ∀ j, (s.setBase t v).node j = if j = t then { s.node t with base := v } else s.node j := by
    intro j; simp only [node_setBase, hta, and_true]
    by_cases hj : t = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hchk : ∀ j, ((s.setBase t v).node j).check = (s.node j).check := by
    intro j; rw [hnode]; split
    · rename_i hj; rw [hj]
    · rfl
  have hbase : ∀ j, j ≠ t → ((s.setBase t v).node j).base = (s.node j).base := by
    intro j hj; rw [hnode, ite_eq_right hj]
  have hnk := h.noKids_term ha ht
  generalize hs' : s.setBase t v = s' at hnode hchk hbase
  have hinfo : ∀ j, s'.info j = s.info j := fun j => by rw [← hs']; rfl
  have hsize : s'.size = s.size := by rw [← hs']; rfl
  have hred : s'.reduced = s.reduced := by rw [← hs']; rfl
  have hocc : ∀ j, s'.Occ j ↔ s.Occ j := fun j => by simp only [Occ, hsize, hchk]
  have hpar : ∀ j, s'.par j = s.par j := fun j => by simp only [par, hchk]
  have hbse : ∀ j, j ≠ t → s'.bse j = s.bse j := fun j hj => by simp only [bse, hbase j hj]
  have hpt : ∀ j, s.Occ j → s.par j ≠ t := fun j hj e => hnk j (by rw [hj.check, e])
  have hlab : ∀ j, s.Occ j → s'.lab j = s.lab j := fun j hj => by
    simp only [lab, hpar, hbse _ (hpt j hj)]
  have hterm : ∀ j, s'.IsTerm j ↔ s.IsTerm j := fun j => by
    simp only [IsTerm, hocc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hlab j h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hlab j h1]; exact h2⟩
  have hkid : ∀ n l, n ≠ t → (s'.Kid n l ↔ s.Kid n l) := fun n l hn => by
    simp only [Kid, hbse n hn, hchk]
  have hchain : ∀ n, n ≠ t → (s'.ChainOK n ↔ s.ChainOK n) := fun n hn => by
    simp only [ChainOK, hinfo, hbse n hn]
    have : ∀ (b : Nat) (y : Nat) (L : List Nat), s'.Tail b y L ↔ s.Tail b y L := fun b y L =>
      ⟨fun h => h.congr (fun z _ => by rw [hinfo]), fun h => h.congr (fun z _ => by rw [hinfo])⟩
    simp only [this, hkid _ _ hn]
  have ht0 : t ≠ 0 := ht.1.1
  have hchild : ∀ n c, s'.child n c = s.child n c := by
    intro n c
    by_cases hn : n = t
    · subst hn
      rw [child_none_of_noKids hnk, child_none_of_noKids (fun u => by rw [hchk]; exact hnk u)]
    · simp only [child, baseOf_default s' (hred.trans h.reduced), baseOf_default s h.reduced,
        hbase n hn, hchk]
  refine ⟨hred.trans h.reduced, (by rw [hbase 0 (Ne.symm ht0)]; exact h.rootBase),
    (by rw [hinfo]; exact h.rootChild), (hchain 0 (Ne.symm ht0)).2 h.rootChain, fun j hj => ?_,
    fun n hn hnt hx => ?_, fun j hj => ?_, fun d hd => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' := (hocc j).1 hj
    rw [hpar, hlab j hj', hocc, hterm]; exact h.parent j hj'
  · have hn' := (hocc n).1 hn
    have hnt' : ¬ s.IsTerm n := fun e => hnt ((hterm n).2 e)
    have hnt0 : n ≠ t := fun e => hnt' (e ▸ ht)
    rw [hbase n hnt0, hsize, hchain n hnt0]; exact h.branch n hn' hnt' hx
  · have hj' := (hterm j).1 hj
    by_cases hjt : j = t
    · subst hjt
      rw [hnode, ite_eq_left rfl, hinfo]
      exact ⟨hv.1, hv.2, (h.term j hj').2.2⟩
    · rw [hbase j hjt, hinfo]; exact h.term j hj'
  · obtain ⟨h1, h2, h3⟩ := h.exc d hd
    exact ⟨(hocc d).2 h1, fun e => h2 ((hterm d).1 e), fun u => by rw [hchk]; exact h3 u⟩
  · rw [hinfo]; apply h.freeInfo
    simp only [IsFree, hsize, hchk] at hj; simpa [IsFree] using hj
  · obtain ⟨P, hP⟩ := h.reach j ((hocc j).1 hj)
    exact ⟨P, by rw [walk_congr hchild]; exact hP⟩

/-- **Overwriting a stored key** keeps the trie well formed (with `updateBytes_overwrite`). -/
theorem updateBytes_overwrite_trieOK {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat}
    {v₀ v : Int} (hc : s.contents key = some v₀) (hv : ValidValue v) :
    ∃ s', s.updateBytes key v = .ok s' ∧ s'.TrieOK ∧ s'.AllocOK ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧ s'.entries = s.entries := by
  have hsafe := h.safeInv ha
  obtain ⟨hk, n, hw, hck, hval, _⟩ := contents_some hc
  have hbk := h.contents_bytes ha hc
  rw [baseOf_default s h.reduced] at hck hval
  have hn : n ≠ 0 := fun e => by subst e; exact walk_root_ne ha.rootCheck hk.1 hw rfl
  have hocc := h.check_eq_occ ha hck hn
  have hterm : s.IsTerm (s.node n).base.toNat := by
    refine ⟨hocc.1, ?_⟩
    show (s.node n).base.toNat ^^^ s.bse (s.par (s.node n).base.toNat) = 0
    rw [hocc.2.1]; exact Nat.xor_self _
  have hv₀ : ValidValue v₀ := by
    have := h.term _ hterm; rw [hval] at this; exact ⟨this.1, this.2.1⟩
  have heq := updateBytes_overwrite_eq hsafe hk hbk hc hv₀ hv hw
  obtain ⟨s', h1, h2, h3, h4⟩ := updateBytes_overwrite hsafe ha hk hbk hc hv₀ hv
  rw [heq] at h1
  cases h1
  exact ⟨_, heq, h.setBase_term ha hterm hv, h4, h2, h3⟩

end Cedar
end Cedarwood
