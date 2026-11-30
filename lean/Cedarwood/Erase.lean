/-
# Deleting a stored key

`erase__` frees the terminal of the key and then every ancestor that is left without children,
walking up the `check` links; at the first ancestor that keeps another child it unlinks the freed
child from the sibling chain with `pop_sibling` and stops.

The proof has two layers.

* `TrieCore.remove` is the trie-level fact: freeing a node `e` without children (a terminal, or
  the exceptional node) and unlinking it from its parent's chain re-establishes the invariant — with
  the parent as the new exceptional node if it lost its last child — and removes exactly one edge
  from the transition graph. It is stated for any state change with the effect `Removed`.
* `eraseStep_removed` shows that one iteration of `erase__` (`pop_sibling` when the parent keeps a
  child, then `push_e_node`) has that effect; `eraseLoop_spec` runs the loop.

The headline theorem is `eraseBytes_erase`.
-/
import Cedarwood.Chains

namespace Cedarwood
namespace Cedar

theorem ninfo_ext {a b : NInfo} (h1 : a.sibling = b.sibling) (h2 : a.child = b.child) : a = b := by
  cases a; cases b; simp_all

/-- What freeing the childless node `e` does to a state. -/
structure Removed (s s' : Cedar) (e : Nat) : Prop where
  reduced : s'.reduced = s.reduced
  size : s'.size = s.size
  free : ∀ t, s'.IsFree t ↔ s.IsFree t ∨ t = e
  node : ∀ t, t ≠ e → ¬ s.IsFree t → s'.node t = s.node t
  infoE : s'.info e = default
  child : ∀ t, t ≠ e → t ≠ s.par e → (s'.info t).child = (s.info t).child
  sibling : ∀ t, t ≠ e → (∀ l, l < 256 → s.Kid (s.par e) l → t ≠ s.bse (s.par e) ^^^ l) →
    (s'.info t).sibling = (s.info t).sibling
  entries : s'.entries = s.entries

/-- `termValue` in terms of `bse`. -/
theorem termValue_eq {s : Cedar} (hr : s.reduced = false) (n : Nat) :
    s.termValue n = if (s.node (s.bse n)).check = n ∧ (s.node (s.bse n)).base ≠ NO_VALUE then
      some (s.node (s.bse n)).base else none := by
  simp only [termValue, baseOf_default s hr]; rfl

section Remove
variable {s s' : Cedar} {x x' : Option Nat} {e : Nat}

theorem Occ.not_free {s : Cedar} {t : Nat} (h : s.Occ t) : ¬ s.IsFree t := fun hf => by
  have := hf.2.2; have := h.2.2; omega

theorem not_free_zero (s : Cedar) : ¬ s.IsFree 0 := fun hf => hf.1 rfl

theorem bse_zero {s : Cedar} {x : Option Nat} (h : s.TrieCore x) : s.bse 0 = 0 := by
  simp [bse, h.rootBase]

/-- **Freeing a node without children.** If `e` (a terminal or the exceptional node) is freed and
unlinked from its parent `p`'s chain, the invariant holds again — with `p` as the exceptional node
when it lost its last child — and exactly the edge into `e` disappears. -/
theorem TrieCore.remove (h : s.TrieCore x) (ha : s.AllocOK) (ha' : s'.AllocOK)
    (he : s.Occ e) (hek : ∀ u, (s.node u).check ≠ e) (hx : x = some e ∨ (x = none ∧ s.IsTerm e))
    (hR : Removed s s' e)
    (hx' : (x' = none ∧ ∃ l, l < 256 ∧ l ≠ s.lab e ∧ s.Kid (s.par e) l) ∨
      (x' = some (s.par e) ∧ ¬ ∃ l, l < 256 ∧ l ≠ s.lab e ∧ s.Kid (s.par e) l))
    (hchain : x' = none → ∀ rest, s.Tail (s.bse (s.par e)) (s.info (s.par e)).child rest →
      ∃ rest', s'.Tail (s.bse (s.par e)) (s'.info (s.par e)).child rest' ∧
        (s'.info (s.par e)).child :: rest' = ((s.info (s.par e)).child :: rest).erase (s.lab e)) :
    s'.TrieCore x' ∧
    (∀ P, Bytes P → s'.walk 0 P = if s.walk 0 P = some e then none else s.walk 0 P) ∧
    (∀ k, ¬ (s.IsTerm e ∧ s.walk 0 k = some (s.par e)) → s'.contents k = s.contents k) ∧
    (∀ k, s.IsTerm e → s.walk 0 k = some (s.par e) → s'.contents k = none) := by
  generalize hp : s.par e = p at hx' hchain ⊢
  have hred : s'.reduced = false := hR.reduced.trans h.reduced
  have he0 : e ≠ 0 := he.1
  have heF : ¬ s.IsFree e := he.not_free
  have hfb : p = 0 ∨ (s.Occ p ∧ ¬ s.IsTerm p ∧ x ≠ some p) := hp ▸ h.par_branch he
  have hpe : p ≠ e := fun e' => hek e (by rw [he.check, hp, e'])
  have hpb := h.par_base ha he
  rw [hp] at hpb
  have hxe : ∀ n, n ≠ e → x ≠ some n := fun n hn hxn => by
    rcases hx with hx | hx
    · rw [hx] at hxn; exact hn (Option.some.inj hxn).symm
    · rw [hx.1] at hxn; cases hxn
  have hlabe : p = 0 → s.lab e ≠ 0 := fun hp0 he' => by
    have : s.lab e = e := by simp only [lab, hp, hp0, bse_zero h, Nat.xor_zero]
    exact he0 (this ▸ he')
  -- nodes and their parents
  have hnodeX : ∀ t, (t = 0 ∨ s.Occ t) → t ≠ e → s'.node t = s.node t := fun t ht hte =>
    hR.node t hte (by rcases ht with rfl | ht; exact not_free_zero s; exact ht.not_free)
  have hfreeE : (s'.node e).check < 0 := ((hR.free e).2 (Or.inr rfl)).2.2
  have hfreeF : ∀ u, s.IsFree u → (s'.node u).check < 0 := fun u hu => ((hR.free u).2 (Or.inl hu)).2.2
  have hOcc : ∀ t, s'.Occ t ↔ s.Occ t ∧ t ≠ e := by
    intro t
    by_cases hte : t = e
    · subst hte
      exact ⟨fun h' => absurd h'.2.2 (by omega), fun h' => absurd rfl h'.2⟩
    · by_cases hf : s.IsFree t
      · have := hfreeF t hf
        exact ⟨fun h' => absurd h'.2.2 (by omega), fun h' => absurd hf h'.1.not_free⟩
      · have := hR.node t hte hf
        simp only [Occ, hR.size, this]
        exact ⟨fun h' => ⟨h', hte⟩, fun h' => h'.1⟩
  have hparN : ∀ t, (t = 0 ∨ s.Occ t) → t ≠ e → s'.par t = s.par t ∧ s'.bse t = s.bse t :=
    fun t ht hte => by constructor <;> simp only [par, bse, hnodeX t ht hte]
  have hparE : ∀ t, s.Occ t → s.par t ≠ e := fun t ht e' => hek t (by rw [ht.check, e'])
  have hparFB : ∀ t, s.Occ t → (s.par t = 0 ∨ s.Occ (s.par t)) := fun t ht =>
    ((h.parent t ht).1).imp id (fun h' => h'.1)
  have hlab : ∀ t, s.Occ t → t ≠ e → s'.lab t = s.lab t := fun t ht hte => by
    have h1 := hparN t (Or.inr ht) hte
    have h2 := hparN (s.par t) (hparFB t ht) (hparE t ht)
    simp only [lab, h1.1, h2.2]
  have hTerm : ∀ t, s'.IsTerm t ↔ s.IsTerm t ∧ t ≠ e := by
    intro t
    simp only [IsTerm, hOcc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by rw [← hlab t h1 h2]; exact h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, by rw [hlab t h1 h2]; exact h3⟩
  -- children
  have hKid : ∀ n l, (n = 0 ∨ s.Occ n) → n ≠ e →
      (s'.Kid n l ↔ s.Kid n l ∧ ¬ (n = p ∧ l = s.lab e)) := by
    intro n l hn hne
    have hb := (hparN n hn hne).2
    simp only [Kid, hb]
    by_cases hu : s.bse n ^^^ l = e
    · rw [hu]
      have h1 : ¬ (s'.node e).check = (n : Int) := by have := Int.natCast_nonneg n; omega
      by_cases hnp : n = p
      · subst hnp
        have hl : l = s.lab e := xor_inj_right (hu.trans hpb.2.2.1.symm)
        simp only [h1, or_false, hl, and_self, not_true_eq_false, and_false, iff_false, not_and]
        intro h0 h0'; exact hlabe h0 h0'
      · have h2 : ¬ (s.node e).check = (n : Int) := by
          rw [he.check, hp]; exact fun e' => hnp (by exact_mod_cast e'.symm)
        simp [h1, h2, hnp]
    · by_cases hf : s.IsFree (s.bse n ^^^ l)
      · have h1 := hfreeF _ hf
        have h2 := hf.2.2
        have h3 : ¬ (s'.node (s.bse n ^^^ l)).check = (n : Int) := by have := Int.natCast_nonneg n; omega
        have h4 : ¬ (s.node (s.bse n ^^^ l)).check = (n : Int) := by have := Int.natCast_nonneg n; omega
        simp only [h3, h4, or_false]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, fun ⟨h5, h6⟩ => hlabe h5.symm h6.symm⟩
        · exact fun h' => h'.1
      · rw [hR.node _ hu hf]
        constructor
        · intro h'; refine ⟨h', fun ⟨h5, h6⟩ => hu ?_⟩
          rw [h5, h6]; exact hpb.2.2.1
        · exact fun h' => h'.1
  -- chains of nodes other than `p`
  have hbaseN : ∀ n, (n = 0 ∨ s.Occ n) → n ≠ e → 0 ≤ (s.node n).base := by
    intro n hn hne
    rcases hn with rfl | hn
    · rw [h.rootBase]; exact Int.le_refl 0
    · by_cases ht : s.IsTerm n
      · exact (h.term n ht).1
      · have := h.branch n hn ht (hxe n hne); omega
  have hslot : ∀ n z, (n = 0 ∨ s.Occ n) → n ≠ e → n ≠ p → s.Kid n z →
      s.bse n ^^^ z ≠ e ∧ ∀ l, l < 256 → s.Kid p l → s.bse n ^^^ z ≠ s.bse p ^^^ l := by
    intro n z hn hne hnp hk
    have hc0 : (s.node 0).check = -1 := ha.rootCheck
    refine ⟨fun hu => ?_, fun l _ hl hu => ?_⟩
    · rcases hk with ⟨rfl, rfl⟩ | hk
      · rw [bse_zero h] at hu; exact he0 hu.symm
      · rw [hu, he.check, hp] at hk; exact hnp (by exact_mod_cast hk.symm)
    · rcases hk with ⟨rfl, rfl⟩ | hk <;> rcases hl with ⟨rfl, rfl⟩ | hl
      · exact hnp rfl
      · rw [← hu, bse_zero h] at hl; simp at hl; rw [hc0] at hl; omega
      · rw [hu, bse_zero h] at hk; simp at hk; rw [hc0] at hk; omega
      · rw [hu, hl] at hk; exact hnp (by exact_mod_cast hk.symm)
  have hChainOther : ∀ n, (n = 0 ∨ s.Occ n) → n ≠ e → n ≠ p → s.ChainOK n → s'.ChainOK n := by
    intro n hn hne hnp hc
    obtain ⟨rest, ht, hnd, h256, hk⟩ := hc
    have hb := (hparN n hn hne).2
    have hch : (s'.info n).child = (s.info n).child := hR.child n hne (hp ▸ hnp)
    refine ⟨rest, ?_, by rw [hch]; exact hnd, by rw [hch]; exact h256, fun l hl => ?_⟩
    · rw [hb, hch]
      refine ht.congr fun z hz => hR.sibling _ ?_ ?_
      · exact (hslot n z hn hne hnp ((hk z (h256 z hz)).1 hz)).1
      · rw [hp]; exact (hslot n z hn hne hnp ((hk z (h256 z hz)).1 hz)).2
    · rw [hch, hk l hl, hKid n l hn hne]
      exact ⟨fun h' => ⟨h', fun h'' => hnp h''.1⟩, fun h' => h'.1⟩
  -- the chain of `p` when it keeps a child
  have hChainP : x' = none → s.ChainOK p → s'.ChainOK p := by
    intro hx'n hc
    obtain ⟨rest, ht, hnd, h256, hk⟩ := hc
    obtain ⟨rest', ht', heq⟩ := hchain hx'n rest ht
    have hpne : p = 0 ∨ s.Occ p := hfb.imp id (fun h' => h'.1)
    have hb := (hparN p hpne hpe).2
    refine ⟨rest', by rw [hb]; exact ht', by rw [heq]; exact hnd.erase _, ?_, fun l hl => ?_⟩
    · rw [heq]; intro z hz; exact h256 z (List.mem_of_mem_erase hz)
    · rw [heq, List.Nodup.mem_erase_iff hnd, hKid p l hpne hpe, hk l hl]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h' => h1 h'.2⟩, fun ⟨h1, h2⟩ => ⟨fun h' => h2 ⟨rfl, h'⟩, h1⟩⟩
  have hChainOfP : s.ChainOK p := by
    rcases hfb with rfl | ⟨h1, h2, h3⟩
    · exact h.rootChain
    · exact (h.branch p h1 h2 h3).2.2
  have hkeep0 : p = 0 → x' = none := by
    intro hp0
    rcases hx' with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd ⟨0, by decide, fun h' => hlabe hp0 h'.symm, Or.inl ⟨hp0, rfl⟩⟩ h2
  -- walks lose exactly the edge into `e`
  have hwalk_e : ∀ cs, s.walk e cs = if cs = [] then some e else none := by
    intro cs; cases cs with
    | nil => rfl
    | cons c cs => simp [walk_cons, child_none_of_noKids hek]
  have hWalk : ∀ (P : List Nat) (n : Nat), Bytes P → (n = 0 ∨ s.Occ n) → n ≠ e →
      s'.walk n P = if s.walk n P = some e then none else s.walk n P := by
    intro P
    induction P with
    | nil => intro n _ _ hne; simp [hne]
    | cons c cs ih =>
      intro n hb hn hne
      have hc256 : c < 256 := hb c List.mem_cons_self
      have hbcs : Bytes cs := fun d hd => hb d (List.mem_cons_of_mem c hd)
      have hb0 := hbaseN n hn hne
      have hb0' : 0 ≤ (s'.node n).base := by rw [hnodeX n hn hne]; exact hb0
      have hnn := Int.natCast_nonneg n
      rw [walk_cons, walk_cons, child_of_base hred hb0', child_of_base h.reduced hb0, (hparN n hn hne).2]
      by_cases hu : s.bse n ^^^ c = e
      · rw [hu, ite_eq_right (show ¬ (s'.node e).check = (n : Int) by omega)]
        simp only [Option.bind_none]
        by_cases h2 : (s.node e).check = (n : Int)
        · rw [ite_eq_left h2]; simp only [Option.bind_some, hwalk_e]; split <;> simp
        · rw [ite_eq_right h2]; simp
      · by_cases hf : s.IsFree (s.bse n ^^^ c)
        · have h1 := hfreeF _ hf; have h2 := hf.2.2
          rw [ite_eq_right (show ¬ (s'.node (s.bse n ^^^ c)).check = (n : Int) by omega),
            ite_eq_right (show ¬ (s.node (s.bse n ^^^ c)).check = (n : Int) by omega)]
          simp
        · rw [hR.node _ hu hf]
          by_cases h2 : (s.node (s.bse n ^^^ c)).check = (n : Int)
          · rw [ite_eq_left h2]
            simp only [Option.bind_some]
            have hch : s.child n c = some (s.bse n ^^^ c) := by
              rw [child_of_base h.reduced hb0, ite_eq_left h2]
            exact ih _ hbcs (Or.inr (h.child_some ha hch hc256).1) hu
          · rw [ite_eq_right h2]; simp
  -- terminal values change only at `p`, and only when `e` was its terminal
  have hpne : p = 0 ∨ s.Occ p := hfb.imp id (fun h' => h'.1)
  have hT1 : s.IsTerm e → s'.termValue p = none := by
    intro hte
    have hep : e = s.bse p := by
      have := hpb.2.2.1; rw [show s.lab e = 0 from hte.2, Nat.xor_zero] at this; exact this.symm
    rw [termValue_eq hred, (hparN p hpne hpe).2, ← hep, ite_eq_right]
    intro hc; have := hc.1; have := Int.natCast_nonneg p; omega
  have hT2 : ∀ n, (n = 0 ∨ s.Occ n) → n ≠ e → ¬ (n = p ∧ s.IsTerm e) →
      s'.termValue n = s.termValue n := by
    intro n hn hne hnp
    have hnn := Int.natCast_nonneg n
    rw [termValue_eq hred, termValue_eq h.reduced, (hparN n hn hne).2]
    by_cases hu : s.bse n = e
    · rw [hu]
      have h2 : ¬ (s.node e).check = (n : Int) := by
        intro h2
        rw [he.check, hp] at h2
        have hnp' : n = p := by exact_mod_cast h2.symm
        refine hnp ⟨hnp', he, ?_⟩
        show e ^^^ s.bse (s.par e) = 0
        rw [hp, ← hnp', hu, Nat.xor_self]
      rw [ite_eq_right (fun h' => (show ¬ (s'.node e).check = (n : Int) by omega) h'.1),
        ite_eq_right (fun h' => h2 h'.1)]
    · by_cases hf : s.IsFree (s.bse n)
      · have h1 := hfreeF _ hf; have h2 := hf.2.2
        rw [ite_eq_right (fun h' => (show ¬ (s'.node (s.bse n)).check = (n : Int) by omega) h'.1),
          ite_eq_right (fun h' => (show ¬ (s.node (s.bse n)).check = (n : Int) by omega) h'.1)]
      · rw [hR.node _ hu hf]
  -- the invariant
  have hcore : s'.TrieCore x' := by
    refine ⟨hred, ?_, ?_, ?_, fun t ht => ?_, fun n hn hnt hx'n => ?_, fun t ht => ?_,
      fun d hd => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hnodeX 0 (Or.inl rfl) (Ne.symm he0)]; exact h.rootBase
    · by_cases hp0 : p = 0
      · have hc := hChainP (hkeep0 hp0) hChainOfP
        rw [hp0] at hc; exact hc.root_child
      · rw [hR.child 0 (Ne.symm he0) (by rw [hp]; exact Ne.symm hp0)]; exact h.rootChild
    · by_cases hp0 : p = 0
      · have := hChainP (hkeep0 hp0) hChainOfP; rw [hp0] at this; exact this
      · exact hChainOther 0 (Or.inl rfl) (Ne.symm he0) (Ne.symm hp0) h.rootChain
    · obtain ⟨ht', hte⟩ := (hOcc t).1 ht
      have h1 := (hparN t (Or.inr ht') hte).1
      rw [h1, hlab t ht' hte, hOcc, hTerm]
      refine ⟨?_, (h.parent t ht').2⟩
      rcases (h.parent t ht').1 with h0 | ⟨h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨h2, hparE t ht'⟩, fun h' => h3 h'.1⟩
    · obtain ⟨hn', hne⟩ := (hOcc n).1 hn
      have hnt' : ¬ s.IsTerm n := fun h' => hnt ((hTerm n).2 ⟨h', hne⟩)
      have hb := h.branch n hn' hnt' (hxe n hne)
      rw [hnodeX n (Or.inr hn') hne, hR.size]
      refine ⟨hb.1, hb.2.1, ?_⟩
      by_cases hnp : n = p
      · subst hnp
        have : x' = none := by
          rcases hx' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd h1 hx'n
        exact hChainP this hb.2.2
      · exact hChainOther n (Or.inr hn') hne hnp hb.2.2
    · obtain ⟨ht', hte⟩ := (hTerm t).1 ht
      have hb := h.term t ht'
      have htp : t ≠ p := by
        rintro rfl
        rcases hfb with h0 | ⟨_, h2, _⟩
        · exact ht'.1.1 h0
        · exact h2 ht'
      rw [hnodeX t (Or.inr ht'.1) hte, hR.child t hte (by rw [hp]; exact htp)]
      exact hb
    · rcases hx' with ⟨h1, _⟩ | ⟨h1, hnk⟩
      · rw [h1] at hd; cases hd
      · rw [h1] at hd
        have hdp : d = p := (Option.some.inj hd).symm
        subst hdp
        have hd0 : d ≠ 0 := fun hd0 => hnk ⟨0, by decide, fun h' => hlabe hd0 h'.symm,
          Or.inl ⟨hd0, rfl⟩⟩
        have hdocc : s.Occ d := (hfb.resolve_left hd0).1
        refine ⟨(hOcc d).2 ⟨hdocc, hpe⟩, fun h' => (hfb.resolve_left hd0).2.1 ((hTerm d).1 h').1,
          fun u hu => ?_⟩
        by_cases hue : u = e
        · subst hue; have := Int.natCast_nonneg d; omega
        · by_cases hf : s.IsFree u
          · have := hfreeF u hf; have := Int.natCast_nonneg d; omega
          · rw [hR.node u hue hf] at hu
            obtain ⟨hu1, hu2, _⟩ := h.check_eq_occ ha hu hd0
            apply hnk
            refine ⟨s.lab u, (h.parent u hu1).2, fun hl => hue ?_, hu2 ▸ h.kid_par ha hu1⟩
            have h1 := (h.par_base ha hu1).2.2.1
            rw [hu2, hl, hpb.2.2.1] at h1
            exact h1.symm
    · by_cases hte : t = e
      · subst hte; exact hR.infoE
      · have hnt : ¬ (t = 0 ∨ s.Occ t) := by
          rintro (rfl | hto)
          · rcases ht with ht | ht
            · exact ht.1 rfl
            · have := ha.shape.sizeLo; rw [hR.size] at ht; omega
          · rcases ht with ht | ht
            · rcases (hR.free t).1 ht with ht | ht
              · exact hto.not_free ht
              · exact hte ht
            · rw [hR.size] at ht; exact absurd hto.2.1 (by omega)
        have hold : s.IsFree t ∨ s.size ≤ t := by
          rcases ht with ht | ht
          · rcases (hR.free t).1 ht with ht | ht
            · exact Or.inl ht
            · exact absurd ht hte
          · exact Or.inr (hR.size ▸ ht)
        rw [← h.freeInfo t hold]
        refine ninfo_ext (hR.sibling t hte fun l _ hl hu => hnt ?_) (hR.child t hte fun htp => hnt ?_)
        · rw [hp] at hl hu
          rcases hl with ⟨rfl, rfl⟩ | hl
          · left; rw [hu, bse_zero h]; rfl
          · by_cases hp0 : p = 0
            · subst hp0
              right
              rw [bse_zero h, Nat.zero_xor] at hu hl
              have hl256 : l < 256 := by assumption
              refine ⟨fun h0 => ?_, ?_, ?_⟩
              · have hl0 : l = 0 := hu.symm.trans h0
                rw [hl0, ha.rootCheck] at hl; omega
              · rw [hu]; have := ha.shape.sizeLo; omega
              · rw [hu, hl]; exact Int.natCast_nonneg 0
            · right; rw [hu]; exact (h.check_eq_occ ha hl hp0).1
        · rw [htp, hp]; exact hfb.imp id (fun h' => h'.1)
    · obtain ⟨ht', hte⟩ := (hOcc t).1 ht
      obtain ⟨P, hP⟩ := h.reach t ht'
      have hPb := h.walk_node_bytes ha P hP (Or.inr ht')
      refine ⟨P, ?_⟩
      rw [hWalk P 0 hPb (Or.inl rfl) (Ne.symm he0), hP]
      simp [hte]
  refine ⟨hcore, fun P hP => hWalk P 0 hP (Or.inl rfl) (Ne.symm he0), fun k hk => ?_, fun k hte hw => ?_⟩
  · unfold contents
    by_cases hv : ValidKey k
    · rw [ite_eq_left hv, ite_eq_left hv]
      by_cases hb : Bytes k
      · rw [hWalk k 0 hb (Or.inl rfl) (Ne.symm he0)]
        cases hw : s.walk 0 k with
        | none => simp
        | some m =>
          by_cases hme : m = e
          · subst hme
            simp only [ite_true, Option.bind_none, Option.bind_some]
            rw [termValue_eq h.reduced, ite_eq_right]
            intro hc; exact hek _ hc.1
          · have : (some m = some e) = False := by simp [hme]
            simp only [this, ite_false, Option.bind_some]
            have hm : m = 0 ∨ s.Occ m := (h.walk_bytes ha k hb hw).imp (fun h' => h'.2) id
            exact hT2 m hm hme (fun ⟨h1, h2⟩ => hk ⟨h2, by rw [hw, h1]⟩)
      · have h1 := h.contents_nonbytes ha hb
        have h2 := hcore.contents_nonbytes ha' hb
        unfold contents at h1 h2
        rw [ite_eq_left hv] at h1 h2
        rw [h1, h2]
    · rw [ite_eq_right hv, ite_eq_right hv]
  · unfold contents
    by_cases hv : ValidKey k
    · rw [ite_eq_left hv]
      have hb : Bytes k := h.walk_node_bytes ha k hw hpne
      rw [hWalk k 0 hb (Or.inl rfl) (Ne.symm he0), hw]
      have : (some p = some e) = False := by simp [hpe]
      simp only [this, ite_false, Option.bind_some]
      exact hT1 hte
    · rw [ite_eq_right hv]

/-- A chain's tail is determined by its first label. -/
theorem Tail.unique {s : Cedar} {b : Nat} : ∀ {x : Nat} {L M : List Nat}, s.Tail b x L → s.Tail b x M → L = M
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => absurd (h2.1.symm.trans h1) h2.2.1
  | _, _ :: _, [], h1, h2 => absurd (h1.1.symm.trans h2) h1.2.1
  | _, y :: ys, z :: zs, h1, h2 => by
    have hyz : y = z := h1.1.symm.trans h2.1
    subst hyz
    rw [Tail.unique h1.2.2 h2.2.2]

theorem nodup_map_of_inj {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj (List.nodup_cons.1 hnd).2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    have := hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm
    subst this; exact (List.nodup_cons.1 hnd).1 hb

/-- A path to an occupied slot is no longer than the number of slots: its nodes are distinct. -/
theorem TrieCore.walk_length (h : s.TrieCore x) (ha : s.AllocOK) {P : List Nat} {n : Nat}
    (hw : s.walk 0 P = some n) (hn : s.Occ n) : P.length ≤ s.size := by
  have hb := h.walk_node_bytes ha P hw (Or.inr hn)
  have hpre : ∀ j, ∃ m, s.walk 0 (P.take j) = some m := by
    intro j
    have := List.take_append_drop j P
    rw [← this, walk_append] at hw
    cases hj : s.walk 0 (P.take j) with
    | none => rw [hj] at hw; cases hw
    | some m => exact ⟨m, rfl⟩
  let f : Nat → Nat := fun j => (s.walk 0 (P.take (j + 1))).getD 0
  have hf : ∀ j, j < P.length → s.walk 0 (P.take (j + 1)) = some (f j) ∧ s.Occ (f j) := by
    intro j hj
    obtain ⟨m, hm⟩ := hpre (j + 1)
    have hbt : Bytes (P.take (j + 1)) := fun d hd => hb d (List.mem_of_mem_take hd)
    refine ⟨by simp [f, hm], ?_⟩
    rcases h.walk_bytes ha _ hbt hm with ⟨h1, _⟩ | h1
    · have := congrArg List.length h1
      rw [List.length_take, List.length_nil] at this; omega
    · simpa [f, hm] using h1
  have hnd : ((List.range P.length).map f).Nodup := by
    refine nodup_map_of_inj List.nodup_range fun i hi j hj hij => ?_
    rw [List.mem_range] at hi hj
    have := walk_inj ha.rootCheck _ (hf i hi).1 (by rw [hij]; exact (hf j hj).1)
    have := congrArg List.length this
    simp only [List.length_take] at this
    omega
  have := pigeonhole s.size _ hnd fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact (hf j (List.mem_range.1 hj)).2.2.1
  simpa using this

end Remove

/-! ## One iteration of `erase__` -/

/-- `has_sibling` in `erase__`: the first child of `frm` has a successor. -/
def eraseHasSib (s : Cedar) (frm : Nat) : Bool :=
  (s.info (ixor (s.baseOf frm) (s.info frm).child).toNat).sibling != 0

/-- The state after one iteration of `erase__`. -/
def eraseStep (s : Cedar) (frm : Nat) (e : Int) : Cedar :=
  (if s.eraseHasSib frm then s.popSibling frm (s.baseOf frm) (toU8 (ixor (s.baseOf frm) e)) else s).pushENode e

theorem eraseLoop_succ (fuel : Nat) (s : Cedar) (frm : Nat) (e : Int) :
    eraseLoop (fuel + 1) s frm e =
      if s.eraseHasSib frm then s.eraseStep frm e
      else eraseLoop fuel (s.eraseStep frm e) ((s.eraseStep frm e).node frm).check.toNat frm :=
  eraseLoop.eq_2 _ _ _ _

theorem toU8_lab {b e : Nat} (h : b ^^^ e < 256) : toU8 (ixor (b : Int) (e : Int)) = b ^^^ e := by
  simp only [toU8, ixor_ofNat]
  rw [Int.toNat_emod (Int.natCast_nonneg _) (by decide)]
  simp only [Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- **One iteration of `erase__`** on a childless node `e` below `frm = par e`: unlink it from
`frm`'s chain if `frm` keeps another child, then free it. -/
theorem eraseStep_spec {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (ha : s.AllocOK) {e : Nat}
    (he : s.Occ e) (hek : ∀ u, (s.node u).check ≠ e) (_hx : x = some e ∨ (x = none ∧ s.IsTerm e)) :
    (s.eraseStep (s.par e) e).AllocOK ∧ Removed s (s.eraseStep (s.par e) e) e ∧
    (s.eraseHasSib (s.par e) = true ↔ ∃ l, l < 256 ∧ l ≠ s.lab e ∧ s.Kid (s.par e) l) ∧
    (s.eraseHasSib (s.par e) = true → ∀ rest, s.Tail (s.bse (s.par e)) (s.info (s.par e)).child rest →
      ∃ rest', (s.eraseStep (s.par e) e).Tail (s.bse (s.par e))
          ((s.eraseStep (s.par e) e).info (s.par e)).child rest' ∧
        ((s.eraseStep (s.par e) e).info (s.par e)).child :: rest' =
          ((s.info (s.par e)).child :: rest).erase (s.lab e)) := by
  have hpb := h.par_base ha he
  have hfb : s.par e = 0 ∨ (s.Occ (s.par e) ∧ ¬ s.IsTerm (s.par e) ∧ x ≠ some (s.par e)) :=
    h.par_branch he
  have hfrme : s.par e ≠ e := fun e' => hek e (by rw [he.check, e'])
  generalize hfrm_def : s.par e = frm at hpb hfb hfrme ⊢
  generalize hbase_def : s.baseOf frm = base
  generalize hhas_def : s.eraseHasSib frm = hasSib
  generalize hS1 : (if hasSib then s.popSibling frm base (toU8 (ixor base e)) else s) = s1
  have hstep : s.eraseStep frm e = s1.pushENode e := by
    rw [← hS1, ← hbase_def, ← hhas_def]; rfl
  rw [hstep]
  generalize hS' : s1.pushENode e = s'
  have hsh := ha.shape
  have hfbb := h.fb_base ha hfb
  have hbase : base = (s.bse frm : Int) := by
    rw [← hbase_def, baseOf_default s h.reduced]; exact bse_cast hfbb.1
  have hchain : s.ChainOK frm := by
    rcases hfb with h0 | ⟨h1, h2, h3⟩
    · rw [h0]; exact h.rootChain
    · exact (h.branch frm h1 h2 h3).2.2
  obtain ⟨rest, ht, hnd, h256, hk⟩ := hchain
  generalize hb : s.bse frm = b at ht hpb hbase hfbb
  generalize hc0 : (s.info frm).child = c0 at ht hnd h256 hk
  have hsz : ∀ z, z < 256 → b ^^^ z < s.ninfos.size := fun z hz =>
    hsh.lt_ninfos (xor_lt_size hfbb.2.2.1 hsh.sizeMod hz)
  have hfrm : frm < s.ninfos.size := by
    rcases hfb with h0 | h1
    · rw [h0]; exact hsh.lt_ninfos (by have := hsh.sizeLo; omega)
    · exact hsh.lt_ninfos h1.1.2.1
  have hsib0 : (s.info (b ^^^ c0)).sibling = rest.head?.getD 0 := by
    cases rest with
    | nil => exact ht
    | cons r rs => exact ht.1
  have hhas : hasSib = decide (rest ≠ []) := by
    rw [← hhas_def]
    simp only [eraseHasSib, hbase_def, hbase, hc0, ixor_ofNat, Int.toNat_natCast, hsib0]
    cases rest with
    | nil => simp
    | cons r rs => simp [ht.2.1]
  have hlab_in : s.lab e ∈ c0 :: rest := (hk _ hpb.2.2.2).2 (hfrm_def ▸ h.kid_par ha he)
  have hkeep : (rest ≠ []) ↔ ∃ l, l < 256 ∧ l ≠ s.lab e ∧ s.Kid frm l := by
    constructor
    · intro hne
      obtain ⟨r, rs, rfl⟩ : ∃ r rs, rest = r :: rs := by
        cases rest with
        | nil => exact absurd rfl hne
        | cons r rs => exact ⟨r, rs, rfl⟩
      have hcr : c0 ≠ r := fun e' => (List.nodup_cons.1 hnd).1 (by simp [e'])
      by_cases hc : c0 = s.lab e
      · exact ⟨r, h256 r (by simp), fun e' => hcr (hc.trans e'.symm), (hk r (h256 r (by simp))).1 (by simp)⟩
      · exact ⟨c0, h256 c0 (by simp), hc, (hk c0 (h256 c0 (by simp))).1 (by simp)⟩
    · rintro ⟨l, hl, hle, hkl⟩ rfl
      have h1 := (hk l hl).2 hkl
      simp at h1 hlab_in
      exact hle (h1.trans hlab_in.symm)
  have hlen : rest.length ≤ 256 := by
    have := pigeonhole 256 _ hnd h256; simp at this; omega
  have hlabe : toU8 (ixor (b : Int) (e : Int)) = s.lab e := by
    have h1 : b ^^^ e = s.lab e := by
      simp only [lab]; rw [hfrm_def, hb, Nat.xor_comm]
    rw [toU8_lab (by rw [h1]; exact hpb.2.2.2), h1]
  -- the state after `pop_sibling`
  have hs1 : s1.AllocOK ∧ (∀ t, s1.node t = s.node t) ∧ s.Frame s1 ∧
      (∀ t, t ≠ frm → (s1.info t).child = (s.info t).child) ∧
      (∀ t, (∀ l, l < 256 → s.Kid frm l → t ≠ b ^^^ l) → (s1.info t).sibling = (s.info t).sibling) ∧
      (hasSib = true → ∃ rest', s1.Tail b (s1.info frm).child rest' ∧
        (s1.info frm).child :: rest' = (c0 :: rest).erase (s.lab e)) := by
    by_cases hs : hasSib = true
    · have hne : rest ≠ [] := by rw [hhas] at hs; simpa using hs
      have hp := popSibling_spec (frm := frm) (label := s.lab e) hsz hfrm (hc0 ▸ ht) (hc0 ▸ hnd)
        (hc0 ▸ h256) (hc0 ▸ hlab_in) hne hlen
      have he1 : s1 = s.popSibling (frm : Int) (b : Int) (s.lab e) := by
        rw [← hS1, ite_eq_left hs, hbase, hlabe]
      rw [he1]
      obtain ⟨⟨rest', h1, h2⟩, h3, h4, ⟨i, v, h5⟩⟩ := hp
      refine ⟨by rw [h5]; exact ha.setInfo i v, fun t => by rw [h5]; rfl, by rw [h5]; exact frame_setInfo _ _ _,
        h3, fun t ht' => h4 t fun z hz => ht' z (h256 z (hc0 ▸ hz)) ((hk z (h256 z (hc0 ▸ hz))).1 (hc0 ▸ hz)),
        fun _ => ⟨rest', h1, by rw [h2, hc0]⟩⟩
    · have he1 : s1 = s := by rw [← hS1, ite_eq_right hs]
      rw [he1]
      exact ⟨ha, fun _ => rfl, Frame.refl _, fun _ _ => rfl, fun _ _ => rfl, fun h' => absurd h' hs⟩
  obtain ⟨ha1, hn1, hf1, hc1, hsb1, htail1⟩ := hs1
  have hfree1 : ∀ t, s1.IsFree t ↔ s.IsFree t := fun t => by simp only [IsFree, hn1, hf1.size]
  have hocc1 : 0 ≤ (s1.node e).check := by rw [hn1]; exact he.2.2
  have hes1 : e < s1.size := by rw [hf1.size]; exact he.2.1
  obtain ⟨ha', hfree', hnode', hinfoE, hinfo', _, hframe', _⟩ := pushENode_spec ha1 he.1 hes1 hocc1
  rw [hS'] at ha' hfree' hnode' hinfoE hinfo' hframe'
  have hfrmF : ¬ s.IsFree frm := by
    rcases hfb with h0 | h1
    · rw [h0]; exact not_free_zero s
    · exact h1.1.not_free
  refine ⟨ha', ⟨hframe'.reduced.trans hf1.reduced, hframe'.size.trans hf1.size, fun t => ?_,
    fun t hte htf => ?_, hinfoE, fun t hte htp => ?_, fun t hte htk => ?_,
    hframe'.entries.trans hf1.entries⟩, ?_, ?_⟩
  · rw [hfree' t, hfree1 t]
  · rw [hnode' t hte (by rw [hfree1]; exact htf), hn1]
  · rw [hinfo' t hte, hc1 t (hfrm_def ▸ htp)]
  · rw [hinfo' t hte, hsb1 t (fun l hl hkl => hb ▸ hfrm_def ▸ htk l hl (hfrm_def ▸ hkl))]
  · rw [hhas]; simp only [decide_eq_true_eq]; exact hkeep
  · intro hs rest₂ ht₂
    have hr : rest₂ = rest := Tail.unique ht₂ ht
    rw [hr]
    obtain ⟨rest', h1, h2⟩ := htail1 hs
    refine ⟨rest', ?_, ?_⟩
    · rw [hinfo' frm hfrme]
      refine h1.congr fun z hz => ?_
      rw [hinfo' _ ?_]
      intro e'
      have hz' : z ∈ (c0 :: rest).erase (s.lab e) := h2 ▸ hz
      have hze : z ≠ s.lab e := ((List.Nodup.mem_erase_iff hnd).1 hz').1
      apply hze
      apply xor_inj_right (a := b)
      exact e'.trans hpb.2.2.1.symm
    · rw [hinfo' frm hfrme]; exact h2

/-! ## The loop of `erase__` -/

/-- The invariant only depends on the nodes, the node infos, the size and the layout. -/
theorem TrieCore.of_view {s s' : Cedar} {x : Option Nat} (h : s.TrieCore x)
    (hred : s'.reduced = s.reduced) (hsize : s'.size = s.size)
    (hn : ∀ j, s'.node j = s.node j) (hi : ∀ j, s'.info j = s.info j) : s'.TrieCore x := by
  have hOcc : ∀ t, s'.Occ t ↔ s.Occ t := fun t => by simp only [Occ, hsize, hn]
  have hpar : ∀ t, s'.par t = s.par t := fun t => by simp only [par, hn]
  have hbse : ∀ t, s'.bse t = s.bse t := fun t => by simp only [bse, hn]
  have hlab : ∀ t, s'.lab t = s.lab t := fun t => by simp only [lab, hpar, hbse]
  have hTerm : ∀ t, s'.IsTerm t ↔ s.IsTerm t := fun t => by simp only [IsTerm, hOcc, hlab]
  have hKid : ∀ n l, s'.Kid n l ↔ s.Kid n l := fun n l => by simp only [Kid, hbse, hn]
  have hTail : ∀ b y L, s'.Tail b y L ↔ s.Tail b y L := fun b y L =>
    ⟨fun h => h.congr fun z _ => by rw [hi], fun h => h.congr fun z _ => by rw [hi]⟩
  have hChain : ∀ n, s'.ChainOK n ↔ s.ChainOK n := fun n => by
    simp only [ChainOK, hbse, hi, hTail, hKid]
  have hFree : ∀ t, s'.IsFree t ↔ s.IsFree t := fun t => by simp only [IsFree, hsize, hn]
  have hbo : ∀ n, s'.baseOf n = s.baseOf n := fun n => by simp only [baseOf, hred, hn]
  have hchild : ∀ n c, s'.child n c = s.child n c := fun n c => by
    unfold child; rw [hbo, hn]
  have hwalk := walk_congr hchild
  refine ⟨hred.trans h.reduced, by rw [hn]; exact h.rootBase, by rw [hi]; exact h.rootChild,
    (hChain 0).2 h.rootChain, fun t ht => ?_, fun n hn' hnt hx => ?_, fun t ht => ?_, fun d hd => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hOcc] at ht; rw [hpar, hOcc, hTerm, hlab]; exact h.parent t ht
  · rw [hOcc] at hn'; rw [hTerm] at hnt; rw [hn, hsize, hChain]; exact h.branch n hn' hnt hx
  · rw [hTerm] at ht; rw [hn, hi]; exact h.term t ht
  · obtain ⟨h1, h2, h3⟩ := h.exc d hd
    exact ⟨(hOcc d).2 h1, fun h' => h2 ((hTerm d).1 h'), fun u => by rw [hn]; exact h3 u⟩
  · rw [hFree, hsize] at ht; rw [hi]; exact h.freeInfo t ht
  · rw [hOcc] at ht; obtain ⟨P, hP⟩ := h.reach t ht; exact ⟨P, by rw [hwalk]; exact hP⟩

theorem contents_of_view {s s' : Cedar} (hred : s'.reduced = s.reduced) (hn : ∀ j, s'.node j = s.node j)
    (k : List Nat) : s'.contents k = s.contents k := by
  have hbo : ∀ n, s'.baseOf n = s.baseOf n := fun n => by simp only [baseOf, hred, hn]
  have hchild : ∀ n c, s'.child n c = s.child n c := fun n c => by
    unfold child; rw [hbo, hn]
  have ht : s'.termValue = s.termValue := funext fun n => by unfold termValue; rw [hbo, hn]
  unfold contents; rw [walk_congr hchild, ht]

theorem TrieCore.with_entries {s : Cedar} {x : Option Nat} (h : s.TrieCore x) (n : Nat) :
    ({ s with entries := n } : Cedar).TrieCore x :=
  h.of_view rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem AllocOK.with_entries {s : Cedar} (h : s.AllocOK) (n : Nat) : ({ s with entries := n } : Cedar).AllocOK := by
  have hcl : ({ s with entries := n } : Cedar).classify = s.classify := classify_eq_of_blk (fun _ => rfl) rfl
  refine ⟨⟨h.shape.1, h.shape.2, h.shape.3, h.shape.4, h.shape.5, h.shape.6, h.shape.7⟩, fun k hk => ?_, ?_,
    h.num, h.trial, h.maxTrial, h.inactive, h.inactiveNode, h.rootCheck⟩
  · obtain ⟨L, hL⟩ := h.free k hk
    exact ⟨L, hL.congr (fun _ _ => rfl) rfl rfl rfl⟩
  · rw [hcl]; exact h.lists.congr rfl (fun _ => rfl) (fun _ => rfl) (fun t => by cases t <;> rfl)

theorem contents_with_entries (s : Cedar) (n : Nat) (k : List Nat) :
    ({ s with entries := n } : Cedar).contents k = s.contents k :=
  contents_of_view (s := s) (s' := { s with entries := n }) rfl (fun _ => rfl) k

/-- **The loop of `erase__`**, from a childless node `e` (the terminal of the key, or the node that
has just lost its last child) up to the first ancestor that keeps a child. -/
theorem eraseLoop_spec : ∀ (fuel : Nat) (s : Cedar) (x : Option Nat) (e : Nat) (P : List Nat),
    s.TrieCore x → s.AllocOK → s.Occ e → (∀ u, (s.node u).check ≠ e) →
    (x = some e ∨ (x = none ∧ s.IsTerm e)) → s.walk 0 P = some e → P.length ≤ fuel →
    let s' := eraseLoop fuel s (s.par e) e
    s'.TrieOK ∧ s'.AllocOK ∧
    (∀ k, ¬ (s.IsTerm e ∧ s.walk 0 k = some (s.par e)) → s'.contents k = s.contents k) ∧
    (∀ k, s.IsTerm e → s.walk 0 k = some (s.par e) → s'.contents k = none) ∧
    s'.entries = s.entries := by
  intro fuel
  induction fuel with
  | zero =>
    intro s x e P _ _ he _ _ hw hP
    have : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp at hw; exact absurd hw.symm he.1
  | succ fuel ih =>
    intro s x e P h ha he hek hx hw hP
    obtain ⟨ha', hR, hkeep, htail⟩ := eraseStep_spec h ha he hek hx
    rw [eraseLoop_succ]
    by_cases hs : s.eraseHasSib (s.par e) = true
    · rw [ite_eq_left hs]
      have hrem := h.remove (x' := none) ha ha' he hek hx hR (Or.inl ⟨rfl, hkeep.1 hs⟩)
        (fun _ => htail hs)
      exact ⟨hrem.1, ha', hrem.2.2.1, hrem.2.2.2, hR.entries⟩
    · rw [ite_eq_right hs]
      have hnk : ¬ ∃ l, l < 256 ∧ l ≠ s.lab e ∧ s.Kid (s.par e) l := fun h' => hs (hkeep.2 h')
      have hrem := h.remove (x' := some (s.par e)) ha ha' he hek hx hR (Or.inr ⟨rfl, hnk⟩)
        (fun h' => by cases h')
      generalize hS : s.eraseStep (s.par e) e = s' at ha' hR htail hrem ⊢
      rw [show (s'.node (s.par e)).check.toNat = s'.par (s.par e) from rfl]
      obtain ⟨hcore, hwalk, hc1, hc2⟩ := hrem
      obtain ⟨hpo, hpt, hpk⟩ := hcore.exc (s.par e) rfl
      -- the path to the parent
      have hP0 : P ≠ [] := by rintro rfl; simp at hw; exact he.1 hw.symm
      obtain ⟨Q, c, rfl⟩ : ∃ Q c, P = Q ++ [c] := ⟨P.dropLast, P.getLast hP0,
        (List.dropLast_concat_getLast hP0).symm⟩
      rw [walk_snoc] at hw
      cases hwQ : s.walk 0 Q with
      | none => rw [hwQ] at hw; cases hw
      | some q =>
        rw [hwQ] at hw
        simp only [Option.bind_some] at hw
        have hq : q = s.par e := by rw [← check_eq_par (child_check hw)]
        subst hq
        have hQb : Bytes Q := h.walk_node_bytes ha Q hwQ (by
          rcases h.par_branch he with h0 | h1
          · exact Or.inl h0
          · exact Or.inr h1.1)
        have hpe : s.par e ≠ e := fun e' => hek e (by rw [he.check, e'])
        have hwQ' : s'.walk 0 Q = some (s.par e) := by
          rw [hwalk Q hQb, hwQ]; simp [hpe]
        have hIH := ih s' (some (s.par e)) (s.par e) Q hcore ha' hpo hpk (Or.inl rfl) hwQ'
          (by simp at hP; omega)
        obtain ⟨i1, i2, i3, _, i5⟩ := hIH
        refine ⟨i1, i2, fun k hk => ?_, fun k hte hwk => ?_, by rw [i5, hR.entries]⟩
        · rw [i3 k (fun h' => hpt h'.1), hc1 k hk]
        · rw [i3 k (fun h' => hpt h'.1), hc2 k hte hwk]

/-! ## `erase_bytes` -/

/-- **Erasing a stored key** (default layout): `erase_bytes` reports `true`, the key is gone, no
other key changes, `len` drops by one, and both invariants are preserved. -/
theorem eraseBytes_erase {s : Cedar} (h : s.TrieOK) (ha : s.AllocOK) {key : List Nat} {v : Int}
    (hc : s.contents key = some v) :
    let r := s.eraseBytes key
    r.2 = true ∧ r.1.TrieOK ∧ r.1.AllocOK ∧ r.1.entries = s.entries - 1 ∧
      ∀ k, r.1.contents k = if k = key then none else s.contents k := by
  intro r
  obtain ⟨hk, n, hw, hck, hval, hvne⟩ := contents_some hc
  have hr := h.reduced
  rw [baseOf_default s hr] at hck hval
  have hn0 : n ≠ 0 := fun e => by subst e; exact walk_root_ne ha.rootCheck hk.1 hw rfl
  have hocc := h.check_eq_occ ha hck hn0
  -- the terminal
  generalize htdef : (s.node n).base.toNat = t at hck hval hocc
  have hterm : s.IsTerm t := by
    refine ⟨hocc.1, ?_⟩
    show t ^^^ s.bse (s.par t) = 0
    rw [hocc.2.1, bse, htdef, Nat.xor_self]
  have hbt : (s.node n).base = (t : Int) := by
    rw [← htdef, Int.toNat_of_nonneg (h.fb_base ha (Or.inr hocc.2.2)).1]
  have hnt : s.child n 0 = some t := by
    rw [child_of_base hr (by rw [hbt]; exact Int.natCast_nonneg t), bse, htdef, Nat.xor_zero,
      ite_eq_left hck]
  have hwt : s.walk 0 (key ++ [0]) = some t := by rw [walk_snoc, hw]; exact hnt
  have hlen : key.length ≤ s.size := h.walk_length ha hw hocc.2.2.1
  -- `erase_bytes` runs the loop from the terminal
  have hfind : s.find key = (some v, n) := by
    rw [find_eq hr, hw]
    simp only [baseOf_default s hr, htdef, hck, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hval]
  have hkey : (key.isEmpty || key.contains 0) = false := by simp [hk.1, hk.2]
  have hvne' : (v != NO_VALUE) = true := by simpa using hvne
  have hrun : s.eraseBytes key = ({ eraseLoop (s.size + 1) s (s.par t) t with
      entries := (eraseLoop (s.size + 1) s (s.par t) t).entries - 1 }, true) := by
    unfold eraseBytes
    simp only [hkey, Bool.false_eq_true, ↓reduceIte, hfind, hvne', erase__, hr, baseOf_default s hr, hbt,
      hocc.2.1]
  have hloop := eraseLoop_spec (s.size + 1) s none t (key ++ [0]) h ha hterm.1
    (h.noKids_term ha hterm) (Or.inr ⟨rfl, hterm⟩) hwt (by simp; omega)
  simp only at hloop
  obtain ⟨l1, l2, l3, l4, l5⟩ := hloop
  have hr2 : r = _ := hrun
  rw [hr2]
  refine ⟨rfl, l1.with_entries _, l2.with_entries _, by rw [l5], fun k => ?_⟩
  rw [contents_with_entries]
  have hw' : s.walk 0 key = some (s.par t) := by rw [hocc.2.1]; exact hw
  by_cases hkk : k = key
  · subst hkk; rw [ite_eq_left rfl]; exact l4 k hterm hw'
  · rw [ite_eq_right hkk]
    exact l3 k fun ⟨_, hwk⟩ => hkk (walk_inj ha.rootCheck k hwk hw')

end Cedar
end Cedarwood
