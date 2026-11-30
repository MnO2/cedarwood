/-
# Inserting a new key: `follow` and `update_`

* `findPlace_trie` — `find_place` (with or without `add_block`) returns a free slot outside block 0
  and changes nothing the trie can see;
* `follow_free` — `follow` at an existing node whose slot for the label is free;
* `follow_pending` — `follow` at the node created just before, which has no base yet.
-/
import Cedarwood.AddBlock

namespace Cedarwood
namespace Cedar

/-- **`find_place`**, including the case where it has to grow the array. -/
theorem findPlace_trie {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) :
    s.findPlace.1.AllocOK ∧ s.findPlace.1.TrieCore x ∧ s.findPlace.1.IsFree s.findPlace.2.toNat ∧
    256 ≤ s.findPlace.2.toNat ∧ 0 ≤ s.findPlace.2 ∧
    s.findPlace.1.reduced = s.reduced ∧ s.findPlace.1.entries = s.entries ∧
    (∀ t, t < s.size → s.findPlace.1.node t = s.node t) ∧ (∀ t, s.findPlace.1.info t = s.info t) ∧
    (∀ P n, Bytes P → (n = 0 ∨ s.Occ n) → s.findPlace.1.walk n P = s.walk n P) ∧
    (∀ k, s.findPlace.1.contents k = s.contents k) ∧ (∀ t, s.findPlace.1.Occ t ↔ s.Occ t) := by
  by_cases hne : s.headClosed ≠ 0 ∨ s.headOpen ≠ 0
  · obtain ⟨h1, h2, h3, h4⟩ := findPlace_spec ha hne
    rw [h1]
    exact ⟨ha, h, h2, h3, h4, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl,
      fun _ => Iff.rfl⟩
  · have hc : s.headClosed = 0 := by
      apply Decidable.byContradiction; intro hc; exact hne (Or.inl hc)
    have ho : s.headOpen = 0 := by
      apply Decidable.byContradiction; intro ho; exact hne (Or.inr ho)
    have heq : s.findPlace = (s.addBlock.1, s.addBlock.2 * 256) := by
      simp only [findPlace, hc, ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    dsimp only
    obtain ⟨ha', h2, hsz, hred, _, hent, _, hold, hnew, hhigh, hinfo⟩ := addBlock_spec ha
    obtain ⟨ht', _, hwalk, hcont⟩ := h.addBlock ha
    have hmod := ha.shape.sizeMod
    have hlo := ha.shape.sizeLo
    have he : s.addBlock.2 * 256 = (s.size : Int) := by rw [h2]; omega
    rw [he, Int.toNat_natCast]
    refine ⟨ha', ht', hnew _ (Nat.le_refl _) (by omega), hlo, Int.natCast_nonneg _, hred, hent, hold, hinfo,
      hwalk, hcont, fun t => ?_⟩
    by_cases ht : t < s.size
    · simp only [Occ, hold t ht, hsz]
      constructor
      · rintro ⟨a, _, c⟩; exact ⟨a, ht, c⟩
      · rintro ⟨a, _, c⟩; exact ⟨a, by omega, c⟩
    · refine ⟨fun h' => ?_, fun h' => absurd h'.2.1 ht⟩
      by_cases ht2 : t < s.size + 256
      · have := (hnew t (by omega) ht2).2.2; have := h'.2.2; omega
      · have := h'.2.1; rw [hsz] at this; omega

/-! ## `follow` -/

theorem bne_ite (c : Nat) (a b : Int) : (if (c != 0) = true then a else b) = (if c ≠ 0 then a else b) := by
  by_cases h : c = 0 <;> simp [h]

theorem follow_alloc_eq (s : Cedar) (n c : Nat)
    (hcond : (s.baseOf n < 0 || decide ((s.node (ixor (s.baseOf n) c).toNat).check < 0)) = true) :
    s.follow n c = ((s.popENode (s.baseOf n) c n).1.pushSibling n
      (ixor (s.popENode (s.baseOf n) c n).2 c) c (decide (s.baseOf n ≥ 0)),
      (s.popENode (s.baseOf n) c n).2) := by
  unfold follow
  simp only [hcond, ↓reduceIte]

/-- **`follow` at an existing node** whose slot for the new label `c` is free: the slot becomes a
new child (a terminal with value 0 if `c = 0`, otherwise a node without base, the exceptional node),
and exactly that edge is added. -/
theorem follow_free {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {n c : Nat}
    (hn : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n)) (hc : c < 256) (hfree : s.IsFree (s.bse n ^^^ c)) :
    (s.follow n c).2 = ((s.bse n ^^^ c : Nat) : Int) ∧ (s.follow n c).1.AllocOK ∧
    (s.follow n c).1.TrieCore (if c = 0 then none else some (s.bse n ^^^ c)) ∧
    (s.follow n c).1.node (s.bse n ^^^ c) = ⟨if c ≠ 0 then -1 else 0, n⟩ ∧
    ((s.follow n c).1.info (s.bse n ^^^ c)).child = 0 ∧
    (∀ P m u, Bytes P → (m = 0 ∨ s.Occ m) → s.walk m P = some u → (s.follow n c).1.walk m P = some u) ∧
    (∀ P, s.walk 0 P = some n → (s.follow n c).1.walk 0 (P ++ [c]) = some (s.bse n ^^^ c)) ∧
    (∀ k, (s.follow n c).1.contents k = if c = 0 ∧ s.walk 0 k = some n then some 0 else s.contents k) ∧
    (s.follow n c).1.entries = s.entries := by
  have hr := h.reduced
  have hsh := ha.shape
  have hfb : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n ∧ none ≠ some n) := hn.imp id (fun h' => ⟨h'.1, h'.2, by simp⟩)
  have hfbb := h.fb_base ha hfb
  have hbase : s.baseOf n = (s.bse n : Int) := by rw [baseOf_default s hr]; exact bse_cast hfbb.1
  generalize hb : s.bse n = b at hbase hfree hfbb ⊢
  generalize hm : b ^^^ c = m at hfree ⊢
  have hxm : (ixor (b : Int) (c : Int)).toNat = m := by rw [ixor_ofNat, Int.toNat_natCast, hm]
  have hnF : ¬ s.IsFree n := by
    rcases hn with rfl | hn
    · exact not_free_zero s
    · exact hn.1.not_free
  have hns : n < s.size := by
    rcases hn with rfl | hn
    · have := hsh.sizeLo; omega
    · exact hn.1.2.1
  have hcond : (s.baseOf n < 0 || decide ((s.node (ixor (s.baseOf n) c).toNat).check < 0)) = true := by
    rw [hbase, hxm]; simp [hfree.2.2]
  rw [follow_alloc_eq s n c hcond, hbase]
  have hfree' : s.IsFree (ixor (b : Int) (c : Int)).toNat := by rw [hxm]; exact hfree
  obtain ⟨hr2, ha1, hnode1, hnodes1, hfree1, hinfo1, hframe1⟩ :=
    popENode_spec ha hr (Int.natCast_nonneg b) hfree' hnF hns
  generalize hS1 : s.popENode (b : Int) c n = r at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1 ⊢
  obtain ⟨s1, e⟩ := r
  simp only at hr2 ha1 hnode1 hnodes1 hfree1 hinfo1 hframe1 ⊢
  rw [hxm] at hnode1 hnodes1 hfree1
  have he : e = (m : Int) := by rw [hr2, ixor_ofNat, hm]
  subst he
  have hxb : ixor ((m : Nat) : Int) (c : Int) = (b : Int) := by
    rw [ixor_ofNat, ← hm, xor_xor_cancel]
  rw [hxb, show decide ((b : Int) ≥ 0) = true by simp]
  rw [bne_ite] at hnode1
  have hnm : n ≠ m := fun e => hnF (e ▸ hfree)
  -- the chain of `n`
  have hchain : s.ChainOK n := by
    rcases hfb with h0 | ⟨h1, h2, h3⟩
    · rw [h0]; exact h.rootChain
    · exact (h.branch n h1 h2 h3).2.2
  obtain ⟨rest, ht, hnd, h256, hk⟩ := hchain
  rw [hb] at ht
  have hm256 : ∀ z, z < 256 → b ^^^ z < s1.ninfos.size := fun z hz => by
    rw [hframe1.ninfosSize]; exact hsh.lt_ninfos (xor_lt_size hfbb.2.2.1 hsh.sizeMod hz)
  have hn1 : n < s1.ninfos.size := by rw [hframe1.ninfosSize]; exact hsh.lt_ninfos hns
  have hnotkid : ¬ s.Kid n c := by
    rintro (⟨rfl, rfl⟩ | hkc)
    · rw [bse_zero h] at hb; subst hb; simp at hm; subst hm; exact hfree.1 rfl
    · rw [hb, hm] at hkc; have := hfree.2.2; rw [hkc] at this; have := Int.natCast_nonneg n; omega
  have hcl : c ∉ (s.info n).child :: rest := fun h' => hnotkid ((hk c hc).1 h')
  obtain ⟨⟨rest', ht', hnd', hmem'⟩, hch', hsib', ⟨i, v, j, w, heq⟩⟩ :=
    pushSibling_spec (s := s1) (frm := n) (b := b) (label := c) (rest := rest) hm256 hn1
      (by rw [hinfo1]; exact ht.congr fun z _ => by rw [hinfo1]) (by rw [hinfo1]; exact hnd)
      (by rw [hinfo1]; exact h256) hc (by rw [hinfo1]; exact hcl)
  generalize hS' : s1.pushSibling n (b : Int) c true = s' at ht' hnd' hmem' hch' hsib' heq ⊢
  have hn' : ∀ t, s'.node t = s1.node t := fun t => by rw [heq]; rfl
  have hframe' : s1.Frame s' := by rw [heq]; exact (frame_setInfo _ _ _).trans (frame_setInfo _ _ _)
  have ha' : s'.AllocOK := by rw [heq]; exact (ha1.setInfo i v).setInfo j w
  have hfree' : ∀ t, s'.IsFree t ↔ s.IsFree t ∧ t ≠ m := fun t => by
    rw [← hfree1 t]; simp only [IsFree, hn', hframe'.size]
  have hbse' : s'.bse n = b := by
    rw [← hb]; simp only [bse, hn', hnodes1 n hnm hnF]
  have hA : Added s s' n m c := by
    refine ⟨hframe'.reduced.trans hframe1.reduced, hframe'.size.trans hframe1.size, hfree',
      by rw [hn']; exact hnode1, ?_, fun t htm htp htf => ?_, fun t htn => ?_, fun t htm htk => ?_,
      hframe'.entries.trans hframe1.entries⟩
    · rw [hn', hnodes1 n hnm hnF]
    · rw [hn', hnodes1 t htm htf]
    · rw [hch' t htn, hinfo1]
    · rw [hsib' t (fun z hz => by
        rw [hbse'] at htk
        rcases hz with hz | hz
        · exact htk z (hz ▸ hc) (Or.inl hz)
        · rw [hinfo1] at hz
          exact htk z (h256 z hz) (Or.inr ((hk z (h256 z hz)).1 hz))), hinfo1]
  have hbase' : (s'.node n).base = (b : Int) := by
    rw [hn', hnodes1 n hnm hnF, ← hbase, baseOf_default s hr]
  have hcore := h.add ha ha' hA (Or.inl rfl) hn hfree hc (by rw [hbse', hm])
    ⟨by rw [hbase']; exact Int.natCast_nonneg b, fun hn0 => by
        rw [hbase', ← hb, hn0, bse_zero h]; rfl,
      fun hn0 => by
        rw [hbase']
        have := hfbb.2.2.2 hn0
        have := hfbb.2.2.1
        exact ⟨by omega, by omega⟩⟩
    (fun _ => by rw [hbase', ← hbase, baseOf_default s hr])
    ⟨rest', by rw [hbse']; exact ht', hnd', fun l hl => by
        rcases (hmem' l).1 hl with hl | hl
        · exact hl ▸ hc
        · rw [hinfo1] at hl; exact h256 l hl,
      fun l hl => by rw [hmem' l, hinfo1, hk l hl]⟩
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcore
  refine ⟨rfl, ha', hc1, by rw [hn']; exact hnode1, ?_, hc2, hc3, hc4, hframe'.entries.trans hframe1.entries⟩
  rw [hch' m (Ne.symm hnm), hinfo1, h.freeInfo m (Or.inl hfree)]; rfl

/-- **`follow` at the node created just before** (no base yet, no children): `find_place` chooses
a free slot `e` outside block 0, possibly growing the array; `e` becomes the node's only child and
the node's base becomes `e ^ c`. -/
theorem follow_pending {s : Cedar} {d : Nat} (h : s.TrieCore (some d)) (ha : s.AllocOK)
    (hdb : (s.node d).base = -1) (hdc : (s.info d).child = 0) {c : Nat} (hc : c < 256) :
    0 ≤ (s.follow d c).2 ∧ (s.follow d c).1.AllocOK ∧
    (s.follow d c).1.TrieCore (if c = 0 then none else some (s.follow d c).2.toNat) ∧
    (s.follow d c).1.node (s.follow d c).2.toNat = ⟨if c ≠ 0 then -1 else 0, d⟩ ∧
    ((s.follow d c).1.info (s.follow d c).2.toNat).child = 0 ∧
    (∀ P m u, Bytes P → (m = 0 ∨ s.Occ m) → s.walk m P = some u → (s.follow d c).1.walk m P = some u) ∧
    (∀ P, s.walk 0 P = some d → (s.follow d c).1.walk 0 (P ++ [c]) = some (s.follow d c).2.toNat) ∧
    (∀ k, (s.follow d c).1.contents k = if c = 0 ∧ s.walk 0 k = some d then some 0 else s.contents k) ∧
    (s.follow d c).1.entries = s.entries := by
  have hr := h.reduced
  have hsh := ha.shape
  obtain ⟨hdo, hdt, hdk⟩ := h.exc d rfl
  have hbase : s.baseOf d = -1 := by rw [baseOf_default s hr, hdb]
  have hcond : (s.baseOf d < 0 || decide ((s.node (ixor (s.baseOf d) c).toNat).check < 0)) = true := by
    rw [hbase]; simp
  rw [follow_alloc_eq s d c hcond, hbase, popENode_eq]
  simp only [show ((-1 : Int) < 0) = True by simp, ↓reduceIte, show decide ((-1 : Int) ≥ 0) = false by simp]
  -- the slot `find_place` chooses
  obtain ⟨ha0, h0, he0, he256, hep, hr0, hent0, hold0, hinfo0, hwalk0, hcont0, hocc0⟩ := findPlace_trie h ha
  generalize hF : s.findPlace = F at ha0 h0 he0 he256 hep hr0 hent0 hold0 hinfo0 hwalk0 hcont0 hocc0 ⊢
  obtain ⟨s0, e⟩ := F
  simp only at ha0 h0 he0 he256 hep hr0 hent0 hold0 hinfo0 hwalk0 hcont0 hocc0 ⊢
  obtain ⟨eN, rfl⟩ : ∃ eN : Nat, e = (eN : Int) := ⟨e.toNat, (Int.toNat_of_nonneg hep).symm⟩
  rw [Int.toNat_natCast] at he0 he256 ⊢
  have hd0 : d ≠ 0 := hdo.1
  have hds : d < s.size := hdo.2.1
  have hnd0 : s0.node d = s.node d := hold0 d hds
  have hdo0 : s0.Occ d := (hocc0 d).2 hdo
  have hdF0 : ¬ s0.IsFree d := hdo0.not_free
  -- claim the slot
  obtain ⟨ha1, hnode1, hbase1, hnodes1, hfree1, hinfo1, _, hframe1, _⟩ :=
    popAt_spec ha0 (hr0.trans hr) he0 (-1) c hdF0 hdo0.2.1
  generalize hS1 : (s0.unlinkAt (eN : Int)).occupyAt (eN : Int) (-1) c (d : Int) = s1
    at ha1 hnode1 hbase1 hnodes1 hfree1 hinfo1 hframe1 ⊢
  rw [bne_ite] at hnode1
  have hnd1 : s1.node d = { s0.node d with base := ixor (eN : Int) (c : Int) } := hbase1 (by decide)
  have hxe : ixor (eN : Int) (c : Int) = ((eN ^^^ c : Nat) : Int) := ixor_ofNat _ _
  rw [hxe] at hnd1 ⊢
  -- link the new child
  have hes : eN < s0.size := he0.2.1
  have hsz0 : s0.ninfos.size = s0.capacity := ha0.shape.ninfosSize
  have hexs : (eN ^^^ c) ^^^ c < s1.ninfos.size := by
    rw [xor_xor_cancel, hframe1.ninfosSize]; exact ha0.shape.lt_ninfos hes
  have hdn1 : d < s1.ninfos.size := by rw [hframe1.ninfosSize]; exact ha0.shape.lt_ninfos hdo0.2.1
  obtain ⟨hch', hsib0', hch'', hsib'', ⟨i, v, j, w, heq⟩⟩ :=
    pushSibling_first (s := s1) (frm := d) (b := eN ^^^ c) (label := c) hexs hdn1
      (by rw [hinfo1, hinfo0]; exact hdc)
  rw [xor_xor_cancel] at hsib0' hsib''
  generalize hS' : s1.pushSibling d ((eN ^^^ c : Nat) : Int) c false = s' at hch' hsib0' hch'' hsib'' heq ⊢
  have hn' : ∀ t, s'.node t = s1.node t := fun t => by rw [heq]; rfl
  have hframe' : s1.Frame s' := by rw [heq]; exact (frame_setInfo _ _ _).trans (frame_setInfo _ _ _)
  have ha' : s'.AllocOK := by rw [heq]; exact (ha1.setInfo i v).setInfo j w
  have hed : eN ≠ d := fun e' => hdF0 (e' ▸ he0)
  have hbse' : s'.bse d = eN ^^^ c := by simp only [bse, hn', hnd1, Int.toNat_natCast]
  have hA : Added s0 s' d eN c := by
    refine ⟨hframe'.reduced.trans hframe1.reduced, hframe'.size.trans hframe1.size,
      fun t => by rw [← hfree1 t]; simp only [IsFree, hn', hframe'.size], by rw [hn']; exact hnode1,
      by rw [hn', hnd1], fun t htm htp htf => by rw [hn', hnodes1 t htm (fun _ => htp) htf],
      fun t htd => by rw [hch'' t htd, hinfo1], fun t htm _ => by rw [hsib'' t htm, hinfo1],
      hframe'.entries.trans hframe1.entries⟩
  have hnk0 : ∀ l, ¬ s0.Kid d l := by
    rintro l (⟨h1, _⟩ | h1)
    · exact hd0 h1
    · exact h0.noKids_exc rfl _ h1
  have hdt0 : ¬ s0.IsTerm d := by
    rintro ⟨_, hl⟩
    apply hdt
    refine ⟨hdo, ?_⟩
    have hpd : s0.par d = s.par d := by simp only [par, hnd0]
    have hpb : s0.bse (s.par d) = s.bse (s.par d) := by
      rcases (h.parent d hdo).1 with hp0 | ⟨hpo, _⟩
      · rw [hp0]; simp only [bse, hold0 0 (by have := hsh.sizeLo; omega)]
      · simp only [bse, hold0 _ hpo.2.1]
    simp only [lab, hpd, hpb] at hl ⊢; exact hl
  have hcore := h0.add ha0 ha' hA (Or.inr rfl) (Or.inr ⟨hdo0, hdt0⟩) he0 hc (by rw [hbse', xor_xor_cancel])
    ⟨by rw [hn', hnd1]; exact Int.natCast_nonneg _, fun h' => absurd h' hd0, fun _ => by
        rw [hn', hnd1]
        have h1 : (eN ^^^ c) / 256 = eN / 256 := xor_div eN hc
        have h2 : eN ^^^ c < s0.size := xor_lt_size hes ha0.shape.sizeMod hc
        show 256 ≤ ((eN ^^^ c : Nat) : Int) ∧ ((eN ^^^ c : Nat) : Int) < s0.size
        exact ⟨by omega, by omega⟩⟩
    (fun h' => by cases h')
    ⟨[], by
        show (s'.info (s'.bse d ^^^ (s'.info d).child)).sibling = 0
        rw [hch', hbse', xor_xor_cancel]; exact hsib0',
      by rw [hch']; simp, fun l hl => by rw [hch'] at hl; simp at hl; omega,
      fun l _ => by rw [hch']; simp [hnk0 l]⟩
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcore
  have hentries : s'.entries = s.entries := (hframe'.entries.trans hframe1.entries).trans hent0
  refine ⟨Int.natCast_nonneg _, ha', hc1, by rw [hn']; exact hnode1, by
      rw [hch'' eN hed, hinfo1, hinfo0]; exact (h.freeInfo eN (by
        by_cases hlt : eN < s.size
        · left; exact ⟨he0.1, hlt, by rw [← hold0 eN hlt]; exact he0.2.2⟩
        · right; omega)) ▸ rfl,
    fun P m u hP hm hw => ?_, fun P hP => ?_, fun k => ?_, hentries⟩
  · rw [← hwalk0 P m hP hm] at hw
    exact hc2 P m u hP (hm.imp id (fun h' => (hocc0 m).2 h')) hw
  · have hP0 := hwalk0 P 0 (h.walk_node_bytes ha P hP (Or.inr hdo)) (Or.inl rfl)
    exact hc3 P (by rw [hP0]; exact hP)
  · rw [hc4 k, hcont0 k]
    by_cases hb : Bytes k
    · rw [hwalk0 k 0 hb (Or.inl rfl)]
    · have : ¬ s0.walk 0 k = some d := fun hw => hb (h0.walk_node_bytes ha0 k hw (Or.inr hdo0))
      have : ¬ s.walk 0 k = some d := fun hw => hb (h.walk_node_bytes ha k hw (Or.inr hdo))
      simp [*]

/-! ## The effect of `follow` along a missing edge -/

/-- What `follow` does along a missing edge `c` below the node at path `P`: a new child without
children (the exceptional node, or a terminal with value 0 if `c = 0`) at path `P ++ [c]`, and no
other change to `contents`. The slots of other nodes may change (`resolve` relocates siblings). -/
structure NewEdge (s : Cedar) (P : List Nat) (c : Nat) (r : Cedar × Int) : Prop where
  nonneg : 0 ≤ r.2
  alloc : r.1.AllocOK
  core : r.1.TrieCore (if c = 0 then none else some r.2.toNat)
  base : (r.1.node r.2.toNat).base = if c ≠ 0 then -1 else 0
  child : (r.1.info r.2.toNat).child = 0
  walk : r.1.walk 0 (P ++ [c]) = some r.2.toNat
  contents : ∀ k, r.1.contents k = if c = 0 ∧ k = P then some 0 else s.contents k
  entries : r.1.entries = s.entries

theorem walk_eq_iff {s : Cedar} (hroot : (s.node 0).check = -1) {P k : List Nat} {n : Nat}
    (hw : s.walk 0 P = some n) : s.walk 0 k = some n ↔ k = P :=
  ⟨fun h => walk_inj hroot k h hw, fun h => h ▸ hw⟩

theorem follow_free_edge {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {P : List Nat} {n c : Nat}
    (hw : s.walk 0 P = some n) (hn : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n)) (hc : c < 256)
    (hfree : s.IsFree (s.bse n ^^^ c)) : NewEdge s P c (s.follow n c) := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := follow_free h ha hn hc hfree
  have hnn : ((s.bse n ^^^ c : Nat) : Int).toNat = s.bse n ^^^ c := Int.toNat_natCast _
  refine ⟨by rw [h1]; exact Int.natCast_nonneg _, h2, by rw [h1, hnn]; exact h3, by rw [h1, hnn, h4],
    by rw [h1, hnn]; exact h5, by rw [h1, hnn]; exact h7 P hw, fun k => ?_, h9⟩
  rw [h8 k]
  by_cases hkP : k = P
  · subst hkP; simp [hw]
  · have : ¬ s.walk 0 k = some n := fun h' => hkP (walk_inj ha.rootCheck k h' hw)
    simp [hkP, this]

theorem follow_pending_edge {s : Cedar} {d : Nat} (h : s.TrieCore (some d)) (ha : s.AllocOK)
    (hdb : (s.node d).base = -1) (hdc : (s.info d).child = 0) {P : List Nat} (hw : s.walk 0 P = some d)
    {c : Nat} (hc : c < 256) : NewEdge s P c (s.follow d c) := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := follow_pending h ha hdb hdc hc
  refine ⟨h1, h2, h3, by rw [h4], h5, h7 P hw, fun k => ?_, h9⟩
  rw [h8 k]
  by_cases hkP : k = P
  · subst hkP; simp [hw]
  · have : ¬ s.walk 0 k = some d := fun h' => hkP (walk_inj ha.rootCheck k h' hw)
    simp [hkP, this]

/-! ## The loop of `update_` -/

theorem updateLoop_cons (c : Nat) (cs : List Nat) (s : Cedar) (frm : Nat) (hr : s.reduced = false) :
    updateLoop (c :: cs) s frm = updateLoop cs (s.follow frm c).1 (s.follow frm c).2.toNat := by
  simp only [updateLoop, hr, Bool.false_eq_true, ↓reduceIte]

theorem updateLoop_append : ∀ (P Q : List Nat) (s : Cedar) (frm : Nat),
    updateLoop (P ++ Q) s frm = updateLoop Q (updateLoop P s frm).1 (updateLoop P s frm).2 := by
  intro P
  induction P with
  | nil => intro Q s frm; rfl
  | cons c cs ih => intro Q s frm; simp only [List.cons_append, updateLoop]; exact ih _ _ _

/-- **The loop of `update_` below a new node**: every byte hangs a fresh node below the one created
just before. -/
theorem updateLoop_pending : ∀ (Q : List Nat) (s : Cedar) (P : List Nat) (d : Nat),
    s.TrieCore (some d) → s.AllocOK → (s.node d).base = -1 → (s.info d).child = 0 →
    s.walk 0 P = some d → Bytes Q → 0 ∉ Q →
    (updateLoop Q s d).1.TrieCore (some (updateLoop Q s d).2) ∧ (updateLoop Q s d).1.AllocOK ∧
    ((updateLoop Q s d).1.node (updateLoop Q s d).2).base = -1 ∧
    ((updateLoop Q s d).1.info (updateLoop Q s d).2).child = 0 ∧
    (updateLoop Q s d).1.walk 0 (P ++ Q) = some (updateLoop Q s d).2 ∧
    (∀ k, (updateLoop Q s d).1.contents k = s.contents k) ∧ (updateLoop Q s d).1.entries = s.entries := by
  intro Q
  induction Q with
  | nil =>
    intro s P d h ha hdb hdc hw _ _
    simp only [updateLoop, List.append_nil]
    refine ⟨h, ha, hdb, hdc, hw, ?_, ?_⟩ <;> simp
  | cons c cs ih =>
    intro s P d h ha hdb hdc hw hb h0
    have hc : c < 256 := hb c List.mem_cons_self
    have hc0 : c ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self)
    have hE := follow_pending_edge h ha hdb hdc hw hc
    rw [updateLoop_cons _ _ _ _ h.reduced]
    have hcore := hE.core
    rw [ite_eq_right hc0] at hcore
    have hbase := hE.base
    rw [ite_eq_left hc0] at hbase
    have := ih _ (P ++ [c]) _ hcore hE.alloc hbase hE.child hE.walk
      (fun x hx => hb x (List.mem_cons_of_mem c hx)) (fun e => h0 (List.mem_cons_of_mem c e))
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := this
    refine ⟨i1, i2, i3, i4, by simpa using i5, fun k => ?_, by rw [i7, hE.entries]⟩
    rw [i6 k, hE.contents k, ite_eq_right (fun h' => hc0 h'.1)]

/-! ## `update_bytes` of a new key -/

/-- A key splits into the part that exists and the first missing edge (if any). -/
theorem walk_split (s : Cedar) : ∀ (key : List Nat) (n : Nat), ∃ P Q m, key = P ++ Q ∧
    s.walk n P = some m ∧ (Q = [] ∨ ∃ c Q', Q = c :: Q' ∧ s.child m c = none) := by
  intro key
  induction key with
  | nil => intro n; exact ⟨[], [], n, rfl, rfl, Or.inl rfl⟩
  | cons c cs ih =>
    intro n
    cases hch : s.child n c with
    | none => exact ⟨[], c :: cs, n, rfl, rfl, Or.inr ⟨c, cs, rfl, hch⟩⟩
    | some t =>
      obtain ⟨P, Q, m, h1, h2, h3⟩ := ih t
      refine ⟨c :: P, Q, m, by rw [h1]; rfl, ?_, h3⟩
      rw [walk_cons, hch]; exact h2

theorem update_eq {s : Cedar} (key : List Nat) (value : Int) (hr : (updateLoop key s 0).1.reduced = false) :
    s.update_ key value =
      (((updateLoop key s 0).1.follow (updateLoop key s 0).2 0).1.setBase
          ((updateLoop key s 0).1.follow (updateLoop key s 0).2 0).2.toNat value,
        ((updateLoop key s 0).1.valueAtNode (updateLoop key s 0).2).isNone) := by
  unfold update_
  simp only [hr, Bool.false_eq_true, ↓reduceIte]

/-- The last step of `update_`: write the value into the new terminal. -/
theorem finish_insert {s s3 : Cedar} (h3 : s3.TrieOK) (ha3 : s3.AllocOK) {key : List Nat} {t : Nat}
    {v : Int} (hk : ValidKey key) (hw : s3.walk 0 (key ++ [0]) = some t) (hv : ValidValue v)
    (hcont : ∀ k, s3.contents k = if k = key then some 0 else s.contents k) :
    (s3.setBase t v).TrieOK ∧ (s3.setBase t v).AllocOK ∧
      ∀ k, (s3.setBase t v).contents k = if k = key then some v else s.contents k := by
  rw [walk_snoc] at hw
  cases hwk : s3.walk 0 key with
  | none => rw [hwk] at hw; cases hw
  | some p =>
    rw [hwk] at hw
    simp only [Option.bind_some] at hw
    obtain ⟨hto, htp, htl, hteq, hpfb⟩ := h3.child_some ha3 hw (by decide)
    have hterm : s3.IsTerm t := ⟨hto, htl⟩
    have hpb := (h3.fb_base ha3 hpfb).1
    have htb : t = (s3.node p).base.toNat := by rw [hteq, Nat.xor_zero]; rfl
    have hck : (s3.node (s3.node p).base.toNat).check = p := by rw [← htb, hto.check, htp]
    have hvne : v ≠ NO_VALUE := by have := hv.1; simp [MIN_VALUE, NO_VALUE] at this ⊢; omega
    refine ⟨h3.setBase_term ha3 hterm hv, allocOK_setBase ha3 hto.not_free hto.2.1 hto.1 v, fun k => ?_⟩
    rw [htb, contents_setBase_terminal h3.reduced ha3.rootCheck hk hwk hpb hck
      (ha3.shape.lt_array (by rw [← htb]; exact hto.2.1)) hvne k, hcont k]
    by_cases hkk : k = key
    · simp [hkk]
    · simp [hkk]

theorem valueAtNode_none_of_base {s : Cedar} (hr : s.reduced = false) {n : Nat} (hb : (s.node n).base < 0) :
    s.valueAtNode n = none := by
  unfold valueAtNode
  simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, baseOf_default s hr, hb]

/-- **Inserting a new key**, given what `follow` does at the key's first missing edge. -/
theorem updateBytes_new_of {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat} {v : Int}
    (hk : ValidKey key) (hb : Bytes key) (hv : ValidValue v) (hc : s.contents key = none)
    (hedge : ∀ P c Q n, key ++ [0] = P ++ c :: Q → s.walk 0 P = some n → s.child n c = none →
      NewEdge s P c (s.follow n c)) :
    ∃ s', s.updateBytes key v = .ok s' ∧ s'.TrieOK ∧ s'.AllocOK ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧ s'.entries = s.entries + 1 := by
  have hsafe := h.safeInv ha
  have hvalid : validateEntry key v = .ok () := by
    unfold validateEntry
    have h1 : key.isEmpty = false := by simpa using hk.1
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hk.2]
    rw [ite_eq_left (show MIN_VALUE ≤ v ∧ v ≤ MAX_VALUE from hv)]
  -- the state after `update_`, before the value is written
  suffices H : ∃ (s3 : Cedar) (t : Nat), s3.TrieOK ∧ s3.AllocOK ∧ s3.walk 0 (key ++ [0]) = some t ∧
      (∀ k, s3.contents k = if k = key then some 0 else s.contents k) ∧ s3.entries = s.entries ∧
      s.update_ key v = (s3.setBase t v, true) by
    obtain ⟨s3, t, h3, ha3, hw3, hc3, he3, hup⟩ := H
    obtain ⟨f1, f2, f3⟩ := finish_insert h3 ha3 hk hw3 hv hc3
    refine ⟨{ s3.setBase t v with entries := (s3.setBase t v).entries + 1 }, ?_, f1.with_entries _,
      f2.with_entries _, fun k => by rw [contents_with_entries]; exact f3 k, ?_⟩
    · unfold updateBytes updateValidated
      rw [hvalid, hup]
      rfl
    · show s3.entries + 1 = s.entries + 1
      rw [he3]
  obtain ⟨P, Q, n, hkey, hwP, hQ⟩ := walk_split s key 0
  have hPb : Bytes P := fun d hd => hb d (by rw [hkey]; exact List.mem_append_left Q hd)
  have hP0 : 0 ∉ P := fun hd => hk.2 (by rw [hkey]; exact List.mem_append_left Q hd)
  have hloopP : updateLoop P s 0 = (s, n) :=
    updateLoop_existing hsafe P [] 0 n (by simp) (by simp [Bytes]) hP0 hPb rfl hwP
  have hnfb : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n) := by
    rcases h.walk_bytes ha P hPb hwP with ⟨_, rfl⟩ | hno
    · exact Or.inl rfl
    · refine Or.inr ⟨hno, fun ht => ?_⟩
      have hPne : P ≠ [] := by rintro rfl; simp at hwP; exact hno.1 hwP.symm
      obtain ⟨R, d, rfl⟩ : ∃ R d, P = R ++ [d] := ⟨P.dropLast, P.getLast hPne,
        (List.dropLast_concat_getLast hPne).symm⟩
      rw [walk_snoc] at hwP
      cases hwR : s.walk 0 R with
      | none => rw [hwR] at hwP; cases hwP
      | some q =>
        rw [hwR] at hwP; simp only [Option.bind_some] at hwP
        have := (h.child_some ha hwP (hPb d (by simp))).2.2.1
        exact hP0 (by rw [← this, ht.2]; simp)
  rcases hQ with rfl | ⟨c, Q', rfl, hnone⟩
  · -- the whole key exists as a path: only the terminal is missing
    rw [List.append_nil] at hkey
    subst hkey
    have hnone : s.child n 0 = none := by
      cases hch : s.child n 0 with
      | none => rfl
      | some t =>
        exfalso
        obtain ⟨hto, htp, htl, hteq, _⟩ := h.child_some ha hch (by decide)
        have hv0 := h.term t ⟨hto, htl⟩
        have htv : s.termValue n = some (s.node t).base := by
          rw [termValue_eq h.reduced]
          have hbt : s.bse n = t := by rw [hteq, Nat.xor_zero]
          rw [hbt, ite_eq_left]
          exact ⟨by rw [hto.check, htp], by simp only [NO_VALUE]; omega⟩
        have : s.contents key = some (s.node t).base := by
          unfold contents; rw [ite_eq_left hk, hwP]; exact htv
        rw [hc] at this; cases this
    have hE := hedge key 0 [] n rfl hwP hnone
    have hcore := hE.core
    simp only [↓reduceIte] at hcore
    have hval : (s.valueAtNode n).isNone = true := by
      cases hvn : s.valueAtNode n with
      | none => rfl
      | some w =>
        exfalso
        unfold valueAtNode at hvn
        simp only [h.reduced, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hvn
        split at hvn
        · cases hvn
        · rename_i hb0
          split at hvn
          · rename_i hck
            have hck' : (s.node (s.baseOf n).toNat).check = n := by
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck; exact hck.1.1
            rw [baseOf_default s h.reduced] at hck'
            have hck'' : (s.node (s.bse n)).check = n := hck'
            rw [child_of_base h.reduced (by rw [← baseOf_default s h.reduced]; omega), Nat.xor_zero,
              ite_eq_left hck''] at hnone
            cases hnone
          · cases hvn
    refine ⟨(s.follow n 0).1, (s.follow n 0).2.toNat, hcore, hE.alloc, hE.walk, fun k => ?_, hE.entries, ?_⟩
    · rw [hE.contents k]; by_cases hkk : k = key <;> simp [hkk]
    · rw [update_eq key v (by rw [hloopP]; exact h.reduced), hloopP]
      simp only [hval]
  · -- a new suffix below `n`
    have hc256 : c < 256 := hb c (by rw [hkey]; simp)
    have hc0 : c ≠ 0 := fun e => hk.2 (by rw [hkey, e]; simp)
    have hQ'b : Bytes Q' := fun d hd => hb d (by rw [hkey]; simp [hd])
    have hQ'0 : 0 ∉ Q' := fun hd => hk.2 (by rw [hkey]; simp [hd])
    have hE := hedge P c (Q' ++ [0]) n (by rw [hkey]; simp) hwP hnone
    have hcore := hE.core
    rw [ite_eq_right hc0] at hcore
    have hbase := hE.base
    rw [ite_eq_left hc0] at hbase
    have hL := updateLoop_pending Q' _ (P ++ [c]) _ hcore hE.alloc hbase hE.child hE.walk hQ'b hQ'0
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hL
    have hloop : updateLoop key s 0 = updateLoop Q' (s.follow n c).1 (s.follow n c).2.toNat := by
      rw [hkey, updateLoop_append, hloopP, updateLoop_cons _ _ _ _ h.reduced]
    generalize hS2 : updateLoop Q' (s.follow n c).1 (s.follow n c).2.toNat = r2 at l1 l2 l3 l4 l5 l6 l7
    obtain ⟨s2, m2⟩ := r2
    simp only at l1 l2 l3 l4 l5 l6 l7
    have hkey' : P ++ [c] ++ Q' = key := by rw [hkey]; simp
    rw [hkey'] at l5
    have hE3 := follow_pending_edge l1 l2 l3 l4 l5 (c := 0) (by decide)
    have hcore3 := hE3.core
    simp only [↓reduceIte] at hcore3
    refine ⟨(s2.follow m2 0).1, (s2.follow m2 0).2.toNat, hcore3, hE3.alloc, hE3.walk, fun k => ?_,
      by rw [hE3.entries, l7, hE.entries], ?_⟩
    · rw [hE3.contents k, l6 k, hE.contents k, ite_eq_right (show ¬ (c = 0 ∧ k = P) from fun h' => hc0 h'.1)]
      by_cases hkk : k = key <;> simp [hkk]
    · rw [update_eq key v (by rw [hloop, hS2]; exact l1.reduced), hloop, hS2]
      simp only [valueAtNode_none_of_base l1.reduced (by rw [l3]; decide), Option.isNone_none]

theorem prefix_mem {key P Q : List Nat} {c : Nat} (h : key ++ [0] = P ++ c :: Q) :
    (∀ x ∈ P, x ∈ key) ∧ (c ∈ key ∨ c = 0) := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  refine ⟨fun x hx => ?_, ?_⟩
  · have hP : P = (key ++ [0]).take P.length := by rw [h]; simp
    rw [hP, List.take_append_of_le_length (by omega)] at hx
    exact List.mem_of_mem_take hx
  · have : c ∈ key ++ [0] := by rw [h]; simp
    simpa using this

/-- A walk along a byte path without `0` ends at the root or at a branch. -/
theorem TrieCore.walk_fb {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) {P : List Nat}
    {n : Nat} (hw : s.walk 0 P = some n) (hb : Bytes P) (h0 : 0 ∉ P) :
    n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n) := by
  rcases h.walk_bytes ha P hb hw with ⟨_, rfl⟩ | hno
  · exact Or.inl rfl
  · refine Or.inr ⟨hno, fun ht => ?_⟩
    have hPne : P ≠ [] := by rintro rfl; simp at hw; exact hno.1 hw.symm
    obtain ⟨R, d, rfl⟩ : ∃ R d, P = R ++ [d] := ⟨P.dropLast, P.getLast hPne,
      (List.dropLast_concat_getLast hPne).symm⟩
    rw [walk_snoc] at hw
    cases hwR : s.walk 0 R with
    | none => rw [hwR] at hw; cases hw
    | some q =>
      rw [hwR] at hw; simp only [Option.bind_some] at hw
      have := (h.child_some ha hw (hb d (by simp))).2.2.1
      exact h0 (by rw [← this, ht.2]; simp)

/-- **Inserting a new key without relocation** (default layout): when the slot at the key's first
missing edge is free, `update_bytes` stores exactly that key, increments `len` and preserves both
invariants. `updateBytes_insert` removes the hypothesis. -/
theorem updateBytes_insert_free {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat} {v : Int}
    (hk : ValidKey key) (hb : Bytes key) (hv : ValidValue v) (hc : s.contents key = none)
    (hfree : ∀ P c Q n, key ++ [0] = P ++ c :: Q → s.walk 0 P = some n → s.child n c = none →
      s.IsFree (s.bse n ^^^ c)) :
    ∃ s', s.updateBytes key v = .ok s' ∧ s'.TrieOK ∧ s'.AllocOK ∧
      (∀ k, s'.contents k = if k = key then some v else s.contents k) ∧ s'.entries = s.entries + 1 := by
  refine updateBytes_new_of h ha hk hb hv hc fun P c Q n heq hw hnone => ?_
  obtain ⟨hP, hc'⟩ := prefix_mem heq
  have hc256 : c < 256 := by
    rcases hc' with hc' | rfl
    · exact hb c hc'
    · decide
  exact follow_free_edge h ha hw (h.walk_fb ha hw (fun x hx => hb x (hP x hx))
    (fun hx => hk.2 (hP 0 hx))) hc256 (hfree P c Q n heq hw hnone)

end Cedar
end Cedarwood
