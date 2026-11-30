/-
# Inserting a new key

`update_` follows the key from the root; at the first missing edge `follow` claims a free slot for
the new child (`pop_e_node`) and links it into the parent's sibling chain (`push_sibling`). Every
later byte, and finally the terminal label `0`, hangs a fresh child below the node created just
before, which has no base yet: `pop_e_node` then also chooses its base (`find_place`).

* `TrieCore.add` is the trie-level fact: attaching a free slot as a new childless child of `p` and
  linking it into `p`'s chain re-establishes the invariant, with the new node as the exceptional
  node unless it is a terminal, and adds exactly one edge to the transition graph.
-/
import Cedarwood.Erase

namespace Cedarwood
namespace Cedar

/-- What attaching the free slot `m` below `p` under label `c` does to a state. -/
structure Added (s s' : Cedar) (p m c : Nat) : Prop where
  reduced : s'.reduced = s.reduced
  size : s'.size = s.size
  free : ∀ t, s'.IsFree t ↔ s.IsFree t ∧ t ≠ m
  nodeM : s'.node m = ⟨if c ≠ 0 then -1 else 0, p⟩
  checkP : (s'.node p).check = (s.node p).check
  node : ∀ t, t ≠ m → t ≠ p → ¬ s.IsFree t → s'.node t = s.node t
  child : ∀ t, t ≠ p → (s'.info t).child = (s.info t).child
  sibling : ∀ t, t ≠ m → (∀ l, l < 256 → (l = c ∨ s.Kid p l) → t ≠ s'.bse p ^^^ l) →
    (s'.info t).sibling = (s.info t).sibling
  entries : s'.entries = s.entries

section Add
variable {s s' : Cedar} {x : Option Nat}

/-- A walk from the root that ends at a branch (not a terminal) does not use the label `0`. -/
theorem TrieCore.walk_zero_free (h : s.TrieCore x) (ha : s.AllocOK) {k : List Nat} {n : Nat}
    (hw : s.walk 0 k = some n) (hn : n = 0 ∨ (s.Occ n ∧ ¬ s.IsTerm n)) : 0 ∉ k := by
  intro h0
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h0
  have hb := h.walk_node_bytes ha _ hw (hn.imp id (fun h' => h'.1))
  rw [walk_append] at hw
  cases hA : s.walk 0 A with
  | none => rw [hA] at hw; cases hw
  | some q =>
    rw [hA] at hw
    simp only [Option.bind_some] at hw
    rw [walk_cons] at hw
    cases hq : s.child q 0 with
    | none => rw [hq] at hw; cases hw
    | some t =>
      rw [hq] at hw
      simp only [Option.bind_some] at hw
      have ht := h.child_some ha hq (by decide)
      have hterm : s.IsTerm t := ⟨ht.1, ht.2.2.1⟩
      have hnk := h.noKids_term ha hterm
      cases B with
      | nil =>
        simp at hw; subst hw
        rcases hn with h1 | h1
        · exact ht.1.1 h1
        · exact h1.2 hterm
      | cons d B => rw [walk_cons, child_none_of_noKids hnk] at hw; cases hw

/-- **Attaching a fresh node.** If the free slot `m = base'(p) ^ c` becomes a child of `p` (a full
branch, or the exceptional node, which then gets its base) and `p`'s chain gains `c`, the invariant
holds again — with `m` as the exceptional node unless `c = 0` — and exactly one edge is added. -/
theorem TrieCore.add (h : s.TrieCore x) (ha : s.AllocOK) (ha' : s'.AllocOK) {p m c : Nat}
    (hA : Added s s' p m c) (hx : x = none ∨ x = some p) (hp : p = 0 ∨ (s.Occ p ∧ ¬ s.IsTerm p))
    (hm : s.IsFree m) (hc : c < 256) (hmc : m = s'.bse p ^^^ c)
    (hbase : 0 ≤ (s'.node p).base ∧ (p = 0 → (s'.node p).base = 0) ∧
      (p ≠ 0 → 256 ≤ (s'.node p).base ∧ (s'.node p).base < s.size))
    (hsame : x = none → (s'.node p).base = (s.node p).base)
    (hchain : ∃ rest', s'.Tail (s'.bse p) (s'.info p).child rest' ∧ ((s'.info p).child :: rest').Nodup ∧
      (∀ l ∈ (s'.info p).child :: rest', l < 256) ∧
      ∀ l, l < 256 → (l ∈ (s'.info p).child :: rest' ↔ l = c ∨ s.Kid p l)) :
    s'.TrieCore (if c = 0 then none else some m) ∧
    (∀ P n u, Bytes P → (n = 0 ∨ s.Occ n) → s.walk n P = some u → s'.walk n P = some u) ∧
    (∀ P, s.walk 0 P = some p → s'.walk 0 (P ++ [c]) = some m) ∧
    (∀ k, s'.contents k = if c = 0 ∧ s.walk 0 k = some p then some 0 else s.contents k) := by
  have hred : s'.reduced = false := hA.reduced.trans h.reduced
  obtain ⟨hm0, hms, hmck⟩ := hm
  have hmF : s.IsFree m := ⟨hm0, hms, hmck⟩
  have hpF : ¬ s.IsFree p := by
    rcases hp with rfl | hp
    · exact not_free_zero s
    · exact hp.1.not_free
  have hpm : p ≠ m := fun e => hpF (e ▸ hmF)
  have hpnk : x = some p → ∀ u, (s.node u).check ≠ p := fun hxp => h.noKids_exc hxp
  have hp0x : x = some p → p ≠ 0 := fun hxp e => (h.exc p hxp).1.1 e
  have hnn : ∀ n : Nat, (0 : Int) ≤ n := fun n => Int.natCast_nonneg n
  -- the new node
  have hnodeM := hA.nodeM
  have hcheckM : (s'.node m).check = p := by rw [hnodeM]
  have hfreeF : ∀ u, s.IsFree u → u ≠ m → (s'.node u).check < 0 := fun u hu hum =>
    ((hA.free u).2 ⟨hu, hum⟩).2.2
  have hcheck' : ∀ u, u ≠ m → ¬ s.IsFree u → (s'.node u).check = (s.node u).check := by
    intro u hum huf
    by_cases hup : u = p
    · rw [hup]; exact hA.checkP
    · rw [hA.node u hum hup huf]
  have hOcc : ∀ t, s'.Occ t ↔ s.Occ t ∨ t = m := by
    intro t
    by_cases htm : t = m
    · subst htm
      refine ⟨fun _ => Or.inr rfl, fun _ => ⟨hm0, by rw [hA.size]; exact hms, by rw [hcheckM]; exact hnn p⟩⟩
    · by_cases htf : s.IsFree t
      · have := hfreeF t htf htm
        exact ⟨fun h' => absurd h'.2.2 (by omega), fun h' => by
          rcases h' with h' | h'
          · exact absurd htf h'.not_free
          · exact absurd h' htm⟩
      · simp only [Occ, hA.size, hcheck' t htm htf]
        exact ⟨fun h' => Or.inl h', fun h' => h'.resolve_right htm⟩
  have hparM : s'.par m = p := check_eq_par hcheckM
  have hpar' : ∀ t, t ≠ m → ¬ s.IsFree t → s'.par t = s.par t := fun t htm htf => by
    simp only [par, hcheck' t htm htf]
  have hbse' : ∀ t, t ≠ m → t ≠ p → ¬ s.IsFree t → s'.bse t = s.bse t := fun t htm htp htf => by
    simp only [bse, hA.node t htm htp htf]
  have hbseP : x = none → s'.bse p = s.bse p := fun hx0 => by simp only [bse, hsame hx0]
  have hparOcc : ∀ t, s.Occ t → s.par t = 0 ∨ s.Occ (s.par t) := fun t ht =>
    ((h.parent t ht).1).imp id (fun h' => h'.1)
  have hnotfree : ∀ t, (t = 0 ∨ s.Occ t) → ¬ s.IsFree t := by
    rintro t (rfl | ht)
    · exact not_free_zero s
    · exact ht.not_free
  have hne_m : ∀ t, (t = 0 ∨ s.Occ t) → t ≠ m := fun t ht e => hnotfree t ht (e ▸ hmF)
  have hbsePar : ∀ t, s.Occ t → s'.bse (s.par t) = s.bse (s.par t) := by
    intro t ht
    by_cases hpp : s.par t = p
    · have hx0 : x = none := by
        rcases hx with hx | hx
        · exact hx
        · exact absurd (by rw [ht.check, hpp]) (hpnk hx t)
      rw [hpp]; exact hbseP hx0
    · exact hbse' _ (hne_m _ (hparOcc t ht)) hpp (hnotfree _ (hparOcc t ht))
  have hlab' : ∀ t, s.Occ t → s'.lab t = s.lab t := fun t ht => by
    simp only [lab, hpar' t (hne_m t (Or.inr ht)) ht.not_free, hbsePar t ht]
  have hlabM : s'.lab m = c := by
    simp only [lab, hparM]; rw [hmc, Nat.xor_comm, xor_cancel_left]
  have hTerm : ∀ t, s'.IsTerm t ↔ s.IsTerm t ∨ (t = m ∧ c = 0) := by
    intro t
    by_cases htm : t = m
    · rw [htm]
      constructor
      · intro h'; exact Or.inr ⟨rfl, hlabM ▸ h'.2⟩
      · rintro (h' | ⟨_, h'⟩)
        · exact absurd hmF h'.1.not_free
        · exact ⟨(hOcc m).2 (Or.inr rfl), hlabM ▸ h'⟩
    · simp only [IsTerm, hOcc]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := h1.resolve_right htm
        exact Or.inl ⟨h1', by rw [← hlab' t h1']; exact h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨Or.inl h1, by rw [hlab' t h1]; exact h2⟩
        · exact absurd h1 htm
  -- children
  have hKidO : ∀ n l, (n = 0 ∨ s.Occ n) → n ≠ p → (s'.Kid n l ↔ s.Kid n l) := by
    intro n l hn hnp
    have hb := hbse' n (hne_m n hn) hnp (hnotfree n hn)
    simp only [Kid, hb]
    by_cases hu : s.bse n ^^^ l = m
    · rw [hu, hcheckM]
      have h1 : ¬ (p : Int) = n := fun e => hnp (by exact_mod_cast e.symm)
      have h2 : ¬ (s.node m).check = n := by have := hnn n; omega
      simp [h1, h2]
    · by_cases hf : s.IsFree (s.bse n ^^^ l)
      · have h1 := hfreeF _ hf hu; have h2 := hf.2.2
        have h3 : ¬ (s'.node (s.bse n ^^^ l)).check = n := by have := hnn n; omega
        have h4 : ¬ (s.node (s.bse n ^^^ l)).check = n := by have := hnn n; omega
        simp [h3, h4]
      · rw [hcheck' _ hu hf]
  have hKidP : ∀ l, s'.Kid p l ↔ l = c ∨ s.Kid p l := by
    intro l
    by_cases hlc : l = c
    · subst hlc
      refine ⟨fun _ => Or.inl rfl, fun _ => Or.inr ?_⟩
      rw [← hmc, hcheckM]
    · simp only [hlc, false_or]
      have hum : s'.bse p ^^^ l ≠ m := fun e => hlc (xor_inj_right (e.trans hmc))
      rcases hx with hx0 | hxp
      · simp only [Kid, hbseP hx0]
        rw [hbseP hx0] at hum
        by_cases hf : s.IsFree (s.bse p ^^^ l)
        · have h1 := hfreeF _ hf hum; have h2 := hf.2.2
          have h3 : ¬ (s'.node (s.bse p ^^^ l)).check = p := by have := hnn p; omega
          have h4 : ¬ (s.node (s.bse p ^^^ l)).check = p := by have := hnn p; omega
          simp [h3, h4]
        · rw [hcheck' _ hum hf]
      · have hp0 := hp0x hxp
        simp only [Kid, hp0, false_and, false_or]
        refine ⟨fun h' => ?_, fun h' => absurd h' (hpnk hxp _)⟩
        by_cases hf : s.IsFree (s'.bse p ^^^ l)
        · have := hfreeF _ hf hum; have := hnn p; omega
        · rw [hcheck' _ hum hf] at h'; exact absurd h' (hpnk hxp _)
  -- chains of nodes other than `p`
  have hbaseN : ∀ n, (n = 0 ∨ s.Occ n) → n ≠ p → 0 ≤ (s.node n).base := by
    intro n hn hnp
    rcases hn with rfl | hn
    · rw [h.rootBase]; exact Int.le_refl 0
    · by_cases ht : s.IsTerm n
      · exact (h.term n ht).1
      · have hxn : x ≠ some n := by
          rcases hx with hx | hx
          · rw [hx]; simp
          · rw [hx]; exact fun e => hnp (Option.some.inj e).symm
        have := h.branch n hn ht hxn; omega
  have hChainO : ∀ n, (n = 0 ∨ s.Occ n) → n ≠ p → s.ChainOK n → s'.ChainOK n := by
    intro n hn hnp hc
    obtain ⟨rest, ht, hnd, h256, hk⟩ := hc
    have hb := hbse' n (hne_m n hn) hnp (hnotfree n hn)
    have hch : (s'.info n).child = (s.info n).child := hA.child n hnp
    refine ⟨rest, ?_, by rw [hch]; exact hnd, by rw [hch]; exact h256, fun l hl => ?_⟩
    · rw [hb, hch]
      refine ht.congr fun z hz => hA.sibling _ ?_ ?_
      · have hkz := (hk z (h256 z hz)).1 hz
        intro e
        rcases hkz with ⟨rfl, rfl⟩ | hkz
        · rw [bse_zero h] at e; exact hm0 e.symm
        · rw [e] at hkz; have := hnn n; omega
      · intro l' _ hkl e
        have hkz := (hk z (h256 z hz)).1 hz
        rcases hkl with hlc | hkl'
        · rw [hlc, ← hmc] at e
          rcases hkz with ⟨rfl, rfl⟩ | hkz
          · rw [bse_zero h] at e; exact hm0 e.symm
          · rw [e] at hkz; have := hnn n; omega
        · have hx0 : x = none := by
            rcases hx with hx | hx
            · exact hx
            · exfalso
              rcases hkl' with ⟨h1, _⟩ | h1
              · exact hp0x hx h1
              · exact hpnk hx _ h1
          rw [hbseP hx0] at e
          have hc0 : (s.node 0).check = -1 := ha.rootCheck
          rcases hkz with ⟨rfl, rfl⟩ | hkz <;> rcases hkl' with ⟨rfl, rfl⟩ | hkl'
          · exact hnp rfl
          · rw [← e, bse_zero h] at hkl'; simp at hkl'; rw [hc0] at hkl'; omega
          · rw [e, bse_zero h] at hkz; simp at hkz; rw [hc0] at hkz; omega
          · rw [e, hkl'] at hkz; exact hnp (by exact_mod_cast hkz.symm)
    · rw [hch, hk l hl, hKidO n l hn hnp]
  have hChainP : s'.ChainOK p := by
    obtain ⟨rest', ht', hnd', h256', hk'⟩ := hchain
    exact ⟨rest', ht', hnd', h256', fun l hl => by rw [hk' l hl, hKidP]⟩
  -- the new node has no children in `s'`
  have hmk : ∀ u, (s'.node u).check ≠ m := by
    intro u hu
    by_cases hum : u = m
    · rw [hum, hcheckM] at hu; exact hpm (by exact_mod_cast hu)
    · by_cases huf : s.IsFree u
      · have := hfreeF u huf hum; have := hnn m; omega
      · rw [hcheck' u hum huf] at hu
        exact (h.check_eq_occ ha hu hm0).2.2.1.not_free hmF
  -- walks gain exactly the edge into `m`
  have hbaseP' : 0 ≤ (s'.node p).base := hbase.1
  have hW1 : ∀ P n u, Bytes P → (n = 0 ∨ s.Occ n) → s.walk n P = some u → s'.walk n P = some u := by
    intro P
    induction P with
    | nil => intro n u _ _ hw; exact hw
    | cons l Q ih =>
      intro n u hb hn hw
      rw [walk_cons] at hw ⊢
      cases hch : s.child n l with
      | none => rw [hch] at hw; cases hw
      | some v =>
        rw [hch] at hw
        simp only [Option.bind_some] at hw
        have hv := h.child_some ha hch (hb l List.mem_cons_self)
        have hbn : s'.bse n = s.bse n := by
          by_cases hnp : n = p
          · have hx0 : x = none := by
              rcases hx with hx | hx
              · exact hx
              · exact absurd (by rw [hv.1.check, hv.2.1, hnp]) (hpnk hx v)
            rw [hnp]; exact hbseP hx0
          · exact hbse' n (hne_m n hn) hnp (hnotfree n hn)
        have hb0 : 0 ≤ (s'.node n).base := by
          by_cases hnp : n = p
          · rw [hnp]; exact hbaseP'
          · rw [hA.node n (hne_m n hn) hnp (hnotfree n hn)]; exact hbaseN n hn hnp
        have hch' : s'.child n l = some v := by
          rw [child_of_base hred hb0, hbn, ← hv.2.2.2.1, hcheck' v (hne_m v (Or.inr hv.1)) hv.1.not_free,
            hv.1.check, hv.2.1, ite_eq_left rfl]
        rw [hch']
        simp only [Option.bind_some]
        exact ih v u (fun d hd => hb d (List.mem_cons_of_mem l hd)) (Or.inr hv.1) hw
  have hchildPC : s'.child p c = some m := by
    rw [child_of_base hred hbaseP', ← hmc, hcheckM, ite_eq_left rfl]
  have hW3 : ∀ P, s.walk 0 P = some p → s'.walk 0 (P ++ [c]) = some m := by
    intro P hw
    have hb := h.walk_node_bytes ha P hw (hp.imp id (fun h' => h'.1))
    rw [walk_snoc, hW1 P 0 p hb (Or.inl rfl) hw]
    exact hchildPC
  have hchildM : ∀ l, s'.child m l = none := child_none_of_noKids hmk
  have hW2 : ∀ P n u, Bytes P → (n = 0 ∨ s.Occ n) → s'.walk n P = some u →
      s.walk n P = some u ∨ (u = m ∧ ∃ Q, P = Q ++ [c] ∧ s.walk n Q = some p) := by
    intro P
    induction P with
    | nil => intro n u _ _ hw; exact Or.inl hw
    | cons l Q ih =>
      intro n u hb hn hw
      rw [walk_cons] at hw
      cases hch : s'.child n l with
      | none => rw [hch] at hw; cases hw
      | some v =>
        rw [hch] at hw
        simp only [Option.bind_some] at hw
        have hck := child_check hch
        by_cases hvm : v = m
        · rw [hvm] at hck hw
          rw [hcheckM] at hck
          have hnp : n = p := by exact_mod_cast hck.symm
          have hlc : l = c := by
            have := child_eq hch
            rw [baseOf_default s' hred, hnp, ixor_toNat hbaseP', hvm] at this
            exact xor_inj_right (hmc.symm.trans this).symm
          cases Q with
          | nil =>
            simp at hw
            exact Or.inr ⟨hw.symm, [], by rw [hlc]; rfl, by rw [hnp]; rfl⟩
          | cons d Q => rw [walk_cons, hchildM] at hw; cases hw
        · have hvF : ¬ s.IsFree v := by
            intro hf
            have := hfreeF v hf hvm
            rw [hck] at this; have := hnn n; omega
          have hck' : (s.node v).check = n := by rw [← hcheck' v hvm hvF]; exact hck
          have hbn : s'.bse n = s.bse n := by
            by_cases hnp : n = p
            · have hx0 : x = none := by
                rcases hx with hx | hx
                · exact hx
                · exact absurd (by rw [hck', hnp]) (hpnk hx v)
              rw [hnp]; exact hbseP hx0
            · exact hbse' n (hne_m n hn) hnp (hnotfree n hn)
          have hb0 : 0 ≤ (s'.node n).base := by
            by_cases hnp : n = p
            · rw [hnp]; exact hbaseP'
            · rw [hA.node n (hne_m n hn) hnp (hnotfree n hn)]; exact hbaseN n hn hnp
          have hveq : v = s.bse n ^^^ l := by
            have := child_eq hch
            rw [baseOf_default s' hred, ixor_toNat hb0] at this
            rw [this]; exact congrArg (· ^^^ l) hbn
          have hx0n : n = p → x = none := fun hnp => by
            rcases hx with hx | hx
            · exact hx
            · exact absurd (by rw [hck', hnp]) (hpnk hx v)
          have hbs : 0 ≤ (s.node n).base := by
            by_cases hnp : n = p
            · have hfb : p = 0 ∨ (s.Occ p ∧ ¬ s.IsTerm p ∧ x ≠ some p) := by
                rcases hp with h0 | ⟨h1, h2⟩
                · exact Or.inl h0
                · exact Or.inr ⟨h1, h2, by rw [hx0n hnp]; simp⟩
              rw [hnp]; exact (h.fb_base ha hfb).1
            · exact hbaseN n hn hnp
          have hchs : s.child n l = some v := by
            rw [child_of_base h.reduced hbs, ← hveq, hck', ite_eq_left rfl]
          have hv := h.child_some ha hchs (hb l List.mem_cons_self)
          rcases ih v u (fun d hd => hb d (List.mem_cons_of_mem l hd)) (Or.inr hv.1) hw with h1 | ⟨h1, Q', h2, h3⟩
          · left; rw [walk_cons, hchs]; exact h1
          · right; refine ⟨h1, l :: Q', by rw [h2]; rfl, ?_⟩
            rw [walk_cons, hchs]; exact h3
  -- terminal values change only at `p`, when the new node is its terminal
  have hTM : s'.termValue m = none := by
    rw [termValue_eq hred, ite_eq_right]; intro h'; exact hmk _ h'.1
  have hTN : ∀ n, (n = 0 ∨ s.Occ n) →
      s'.termValue n = if n = p ∧ c = 0 then some 0 else s.termValue n := by
    intro n hn
    by_cases hnp : n = p
    · rw [hnp]
      by_cases hc0 : c = 0
      · rw [ite_eq_left ⟨rfl, hc0⟩, termValue_eq hred]
        have hm' : s'.bse p = m := by rw [hmc, hc0, Nat.xor_zero]
        rw [hm', hnodeM, hc0]
        simp [NO_VALUE]
      · rw [ite_eq_right (fun h' => hc0 h'.2), termValue_eq hred, termValue_eq h.reduced]
        have hum : s'.bse p ≠ m := fun e => hc0 (by
          have := hmc.symm.trans e.symm
          exact (xor_inj_right (this.trans (Nat.xor_zero _).symm)))
        rcases hx with hx0 | hxp
        · rw [hbseP hx0] at hum ⊢
          by_cases hf : s.IsFree (s.bse p)
          · have h1 := hfreeF _ hf hum; have h2 := hf.2.2
            rw [ite_eq_right (fun h' => by have := hnn p; omega),
              ite_eq_right (fun h' => by have := hnn p; omega)]
          · by_cases hpp : s.bse p = p
            · have hck : (s.node p).check ≠ p := by
                intro e
                rcases hp with h0 | ⟨h1, h2⟩
                · rw [h0, ha.rootCheck] at e; omega
                · exact h2 ⟨h1, by
                    show p ^^^ s.bse (s.par p) = 0
                    rw [check_eq_par e, hpp, Nat.xor_self]⟩
              rw [hpp, ite_eq_right (fun h' => hck (by rw [← hA.checkP]; exact h'.1)),
                ite_eq_right (fun h' => hck h'.1)]
            · rw [hA.node _ hum hpp hf]
        · have hT : s.termValue p = none := by
            rw [termValue_eq h.reduced, ite_eq_right]; intro h'; exact hpnk hxp _ h'.1
          rw [← termValue_eq h.reduced, hT, ite_eq_right]
          intro h'
          by_cases hf : s.IsFree (s'.bse p)
          · have := hfreeF _ hf hum; have := hnn p; omega
          · rw [hcheck' _ hum hf] at h'; exact hpnk hxp _ h'.1
    · rw [ite_eq_right (fun h' => hnp h'.1), termValue_eq hred, termValue_eq h.reduced,
        hbse' n (hne_m n hn) hnp (hnotfree n hn)]
      by_cases hum : s.bse n = m
      · rw [hum, hcheckM, ite_eq_right (fun h' => hnp (by exact_mod_cast h'.1.symm)),
          ite_eq_right (fun h' => by have := hmck; have := hnn n; omega)]
      · by_cases hf : s.IsFree (s.bse n)
        · have h1 := hfreeF _ hf hum; have h2 := hf.2.2
          rw [ite_eq_right (fun h' => by have := hnn n; omega), ite_eq_right (fun h' => by have := hnn n; omega)]
        · by_cases hpp : s.bse n = p
          · -- `p` is not the terminal of `n`
            have hck : (s.node p).check ≠ n := by
              intro e
              rcases hp with h0 | ⟨h1, h2⟩
              · rw [h0, ha.rootCheck] at e; have := hnn n; omega
              · exact h2 ⟨h1, by
                  show p ^^^ s.bse (s.par p) = 0
                  rw [check_eq_par e, hpp, Nat.xor_self]⟩
            rw [hpp, ite_eq_right (fun h' => hck (by rw [← hA.checkP]; exact h'.1)),
              ite_eq_right (fun h' => hck h'.1)]
          · rw [hA.node _ hum hpp hf]
  -- the invariant
  have hcore : s'.TrieCore (if c = 0 then none else some m) := by
    refine ⟨hred, ?_, ?_, ?_, fun t ht => ?_, fun n hn hnt hx'n => ?_, fun t ht => ?_,
      fun d hd => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases hp0 : p = 0
      · rw [← hp0]; exact hbase.2.1 hp0
      · rw [hA.node 0 (Ne.symm hm0) (Ne.symm hp0) (not_free_zero s)]; exact h.rootBase
    · by_cases hp0 : p = 0
      · have := hChainP; rw [hp0] at this; exact this.root_child
      · rw [hA.child 0 (Ne.symm hp0)]; exact h.rootChild
    · by_cases hp0 : p = 0
      · have := hChainP; rw [hp0] at this; exact this
      · exact hChainO 0 (Or.inl rfl) (Ne.symm hp0) h.rootChain
    · rcases (hOcc t).1 ht with ht' | htm
      · have htm : t ≠ m := hne_m t (Or.inr ht')
        rw [hpar' t htm ht'.not_free, hlab' t ht', hOcc, hTerm]
        refine ⟨?_, (h.parent t ht').2⟩
        rcases (h.parent t ht').1 with h0 | ⟨h2, h3⟩
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl h2, fun h' => by
            rcases h' with h' | ⟨h', _⟩
            · exact h3 h'
            · exact hne_m _ (Or.inr h2) h'⟩
      · rw [htm, hparM, hlabM, hOcc, hTerm]
        refine ⟨?_, hc⟩
        rcases hp with h0 | ⟨h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl h1, fun h' => by
            rcases h' with h' | ⟨h', _⟩
            · exact h2 h'
            · exact hpm h'⟩
    · rcases (hOcc n).1 hn with hn' | hnm
      · have hnt' : ¬ s.IsTerm n := fun h' => hnt ((hTerm n).2 (Or.inl h'))
        have hnm : n ≠ m := hne_m n (Or.inr hn')
        by_cases hnp : n = p
        · rw [hnp]
          have hp0 : p ≠ 0 := by rw [← hnp]; exact hn'.1
          refine ⟨(hbase.2.2 hp0).1, by rw [hA.size]; exact (hbase.2.2 hp0).2, hChainP⟩
        · have hxn : x ≠ some n := by
            rcases hx with hx | hx
            · rw [hx]; simp
            · rw [hx]; exact fun e => hnp (Option.some.inj e).symm
          have hb := h.branch n hn' hnt' hxn
          rw [hA.node n hnm hnp hn'.not_free, hA.size]
          exact ⟨hb.1, hb.2.1, hChainO n (Or.inr hn') hnp hb.2.2⟩
      · rw [hnm] at hnt hx'n
        have hc0 : c ≠ 0 := fun hc0 => hnt ((hTerm m).2 (Or.inr ⟨rfl, hc0⟩))
        exact absurd (by rw [ite_eq_right hc0]) hx'n
    · rcases (hTerm t).1 ht with ht' | ⟨htm, hc0⟩
      · have htm : t ≠ m := hne_m t (Or.inr ht'.1)
        have htp : t ≠ p := fun e => by
          rcases hp with h0 | ⟨_, h2⟩
          · exact ht'.1.1 (e.trans h0)
          · exact h2 (e ▸ ht')
        rw [hA.node t htm htp ht'.1.not_free, hA.child t htp]
        exact h.term t ht'
      · rw [htm, hnodeM, hA.child m (Ne.symm hpm), h.freeInfo m (Or.inl hmF), hc0]
        exact ⟨by simp, by simp [MAX_VALUE], rfl⟩
    · have hc0 : c ≠ 0 := by intro hc0; rw [ite_eq_left hc0] at hd; cases hd
      rw [ite_eq_right hc0] at hd
      have hdm : d = m := (Option.some.inj hd).symm
      rw [hdm]
      refine ⟨(hOcc m).2 (Or.inr rfl), fun h' => ?_, hmk⟩
      rcases (hTerm m).1 h' with h' | ⟨_, h'⟩
      · exact hmF.2.2 |> fun _ => h'.1.not_free hmF
      · exact hc0 h'
    · have htm : t ≠ m := by
        intro e; rw [e] at ht
        rcases ht with ht | ht
        · exact ((hA.free m).1 ht).2 rfl
        · rw [hA.size] at ht; omega
      have hold : s.IsFree t ∨ s.size ≤ t := by
        rcases ht with ht | ht
        · exact Or.inl ((hA.free t).1 ht).1
        · exact Or.inr (hA.size ▸ ht)
      have htp : t ≠ p := by
        intro e; rw [e] at hold
        rcases hold with hold | hold
        · exact hpF hold
        · rcases hp with h0 | ⟨h1, _⟩
          · rw [h0] at hold; have := ha.shape.sizeLo; omega
          · have := h1.2.1; omega
      rw [← h.freeInfo t hold]
      refine ninfo_ext (hA.sibling t htm fun l hl256 hl hu => ?_) (hA.child t htp)
      rcases hl with hlc | hl'
      · rw [hlc, ← hmc] at hu; exact htm hu
      · have hx0 : x = none := by
          rcases hx with hx | hx
          · exact hx
          · exfalso
            rcases hl' with ⟨h1, _⟩ | h1
            · exact hp0x hx h1
            · exact hpnk hx _ h1
        rw [hbseP hx0] at hu
        rcases hl' with ⟨h0, rfl⟩ | hl'
        · rw [hu, h0, bse_zero h, Nat.xor_zero] at hold
          rcases hold with hold | hold
          · exact not_free_zero s hold
          · have := ha.shape.sizeLo; omega
        · -- `t` is a child of `p` in `s`, so it is occupied
          have htu : t < s.size ∧ ¬ s.IsFree t := by
            rw [hu]
            by_cases hp0 : p = 0
            · rw [hp0, bse_zero h, Nat.zero_xor] at hl' ⊢
              refine ⟨by have := ha.shape.sizeLo; omega, fun hf => ?_⟩
              have := hf.2.2; rw [hl'] at this; omega
            · have := h.check_eq_occ ha hl' hp0
              exact ⟨this.1.2.1, this.1.not_free⟩
          rcases hold with hold | hold
          · exact htu.2 hold
          · omega
    · rcases (hOcc t).1 ht with ht' | htm
      · obtain ⟨P, hP⟩ := h.reach t ht'
        exact ⟨P, hW1 P 0 t (h.walk_node_bytes ha P hP (Or.inr ht')) (Or.inl rfl) hP⟩
      · rw [htm]
        rcases hp with h0 | ⟨h1, _⟩
        · exact ⟨[c], by have := hW3 [] (by rw [h0]; rfl); simpa using this⟩
        · obtain ⟨P, hP⟩ := h.reach p h1
          exact ⟨P ++ [c], hW3 P hP⟩
  -- contents
  have hchPC : s.child p c = none := by
    rcases hx with hx0 | hxp
    · have hbp : 0 ≤ (s.node p).base := by rw [← hsame hx0]; exact hbaseP'
      rw [child_of_base h.reduced hbp, ← hbseP hx0, ← hmc, ite_eq_right]
      intro e; have := hnn p; omega
    · exact child_none_of_noKids (hpnk hxp) c
  have hp0c : c = 0 → p ≠ 0 := by
    intro hc0 hp0
    have hb0 := hbase.2.1 hp0
    have : m = 0 := by rw [hmc, hc0, Nat.xor_zero, hp0]; rw [hp0] at hb0; simp [bse, hb0]
    exact hm0 this
  refine ⟨hcore, hW1, hW3, fun k => ?_⟩
  have hnotk : ¬ ValidKey k → ¬ (c = 0 ∧ s.walk 0 k = some p) := by
    rintro hv ⟨hc0, hw⟩
    apply hv
    refine ⟨fun hk0 => ?_, h.walk_zero_free ha hw hp⟩
    rw [hk0] at hw; simp at hw; exact hp0c hc0 hw.symm
  have hnotb : ¬ Bytes k → ¬ (c = 0 ∧ s.walk 0 k = some p) := fun hb ⟨_, hw⟩ =>
    hb (h.walk_node_bytes ha k hw (hp.imp id (fun h' => h'.1)))
  unfold contents
  by_cases hv : ValidKey k
  · rw [ite_eq_left hv, ite_eq_left hv]
    by_cases hb : Bytes k
    · cases hw' : s'.walk 0 k with
      | none =>
        have hw : s.walk 0 k = none := by
          cases hw0 : s.walk 0 k with
          | none => rfl
          | some u => rw [hW1 k 0 u hb (Or.inl rfl) hw0] at hw'; cases hw'
        simp [hw]
      | some u =>
        rcases hW2 k 0 u hb (Or.inl rfl) hw' with hw | ⟨hum, Q, hk, hQ⟩
        · have hu : u = 0 ∨ s.Occ u := (h.walk_bytes ha k hb hw).imp (fun h' => h'.2) id
          simp only [Option.bind_some, hw, hTN u hu]
          by_cases hc0 : c = 0 <;> by_cases hup : u = p <;> simp [hc0, hup]
        · have hw : s.walk 0 k = none := by
            rw [hk, walk_snoc, hQ]
            simp only [Option.bind_some]
            exact hchPC
          rw [hum]
          simp [hTM, hw]
    · have h1 := h.contents_nonbytes ha hb
      have h2 := hcore.contents_nonbytes ha' hb
      unfold contents at h1 h2
      rw [ite_eq_left hv] at h1 h2
      rw [h2, ite_eq_right (hnotb hb), h1]
  · rw [ite_eq_right hv, ite_eq_right (hnotk hv), ite_eq_right hv]

end Add

end Cedar
end Cedarwood
