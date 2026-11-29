/-
# Cyclic doubly linked lists

The allocator keeps two kinds of cyclic doubly linked lists: the free slots of each block (linked
through negated `base`/`check`) and the Open/Closed/Full block lists (linked through
`Block::prev`/`Block::next`). `IsCycle next prev L` says that `L` lists such a cycle in order. The
three operations the allocator performs are proved here once:

* `IsCycle.remove` — unlink an element at any position (`pop_e_node`, `pop_block`);
* `IsCycle.insertAfterHead` — link a new element after the first one (`push_e_node`);
* `IsCycle.insertFront` — link a new element before the first one (`push_block`).
-/
namespace Cedarwood

/-- Induction from the right end of a list. -/
theorem snoc_induction {α} {P : List α → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a]))
    (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons a r ih => simpa using snoc r.reverse a ih

/-- Consecutive elements of `L` are linked both ways. -/
def Linked (next prev : Nat → Nat) : List Nat → Prop
  | u :: v :: rest => next u = v ∧ prev v = u ∧ Linked next prev (v :: rest)
  | _ => True

/-- `L` lists a cyclic doubly linked list in order. The empty list is the empty cycle. -/
structure IsCycle (next prev : Nat → Nat) (L : List Nat) : Prop where
  nodup : L.Nodup
  linked : Linked next prev L
  wrap : ∀ h t, L.head? = some h → L.getLast? = some t → next t = h ∧ prev h = t

theorem getLast?_cons_cons {α} (a b : α) (l : List α) :
    (a :: b :: l).getLast? = (b :: l).getLast? := by
  simp [List.getLast?_cons]

theorem getLast?_snoc {α} : ∀ (l : List α) (a : α), (l ++ [a]).getLast? = some a
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: l, a => by
    rw [List.cons_append, List.cons_append, getLast?_cons_cons, ← List.cons_append]
    exact getLast?_snoc (b :: l) a

theorem getLast?_cons_snoc {α} (x : α) (l : List α) (a : α) : (x :: (l ++ [a])).getLast? = some a := by
  rw [← List.cons_append]; exact getLast?_snoc _ _

theorem ne_getLast_of_mem_dropLast {L : List Nat} (hnd : L.Nodup) {u t : Nat}
    (hu : u ∈ L.dropLast) (ht : L.getLast? = some t) : u ≠ t := by
  have hL : L ≠ [] := by rintro rfl; simp at ht
  have hsplit := List.dropLast_concat_getLast hL
  have ht' : L.getLast hL = t := by
    rw [List.getLast?_eq_some_getLast hL] at ht; exact Option.some.inj ht
  rw [← hsplit, List.nodup_append] at hnd
  intro hut
  exact hnd.2.2 u hu (L.getLast hL) (by simp) (hut.trans ht'.symm)

theorem ne_head_of_mem_tail {L : List Nat} (hnd : L.Nodup) {v h : Nat}
    (hv : v ∈ L.tail) (hh : L.head? = some h) : v ≠ h := by
  cases L with
  | nil => simp at hh
  | cons a L =>
    simp at hh hv
    subst hh
    intro hva
    subst hva
    exact (List.nodup_cons.1 hnd).1 hv

theorem mem_of_mem_dropLast {L : List Nat} {a : Nat} (h : a ∈ L.dropLast) : a ∈ L :=
  (List.dropLast_sublist L).subset h

theorem getLast_mem_some {L : List Nat} (hL : L ≠ []) : L.getLast? = some (L.getLast hL) :=
  List.getLast?_eq_some_getLast hL

namespace Linked

variable {next prev next' prev' : Nat → Nat}

@[simp] theorem nil : Linked next prev [] := trivial
@[simp] theorem single (x : Nat) : Linked next prev [x] := trivial

theorem cons_cons {u v : Nat} {rest : List Nat} :
    Linked next prev (u :: v :: rest) ↔ next u = v ∧ prev v = u ∧ Linked next prev (v :: rest) :=
  Iff.rfl

theorem tail {u : Nat} {rest : List Nat} (h : Linked next prev (u :: rest)) : Linked next prev rest := by
  cases rest with
  | nil => trivial
  | cons v rest => exact h.2.2

theorem append_iff : ∀ {A B : List Nat}, Linked next prev (A ++ B) ↔
    Linked next prev A ∧ Linked next prev B ∧
      ∀ a b, A.getLast? = some a → B.head? = some b → next a = b ∧ prev b = a
  | [], B => by simp
  | [a], [] => by simp
  | [a], b :: B => by
    show (next a = b ∧ prev b = a ∧ Linked next prev (b :: B)) ↔
      (True ∧ Linked next prev (b :: B) ∧
        ∀ x y, some a = some x → some b = some y → next x = y ∧ prev y = x)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨trivial, h3, fun x y hx hy => by cases hx; cases hy; exact ⟨h1, h2⟩⟩
    · rintro ⟨_, h3, h4⟩
      exact ⟨(h4 a b rfl rfl).1, (h4 a b rfl rfl).2, h3⟩
  | a :: a' :: A, B => by
    have ih := @append_iff (a' :: A) B
    simp only [List.cons_append, cons_cons] at ih ⊢
    rw [getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := ih.1 h3
      exact ⟨⟨h1, h2, this.1⟩, this.2.1, this.2.2⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨h1, h2, ih.2 ⟨h3, h4, h5⟩⟩

/-- `Linked` only depends on `next` below the last element and `prev` after the first. -/
theorem congr : ∀ {L : List Nat}, Linked next prev L →
    (∀ u ∈ L.dropLast, next' u = next u) → (∀ v ∈ L.tail, prev' v = prev v) → Linked next' prev' L
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | u :: v :: rest, h, hn, hp => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hn u (by simp)]; exact h.1
    · rw [hp v (by simp)]; exact h.2.1
    · refine congr h.2.2 (fun w hw => hn w ?_) (fun w hw => hp w ?_)
      · simp only [List.dropLast_cons_cons, List.mem_cons] at hw ⊢
        exact Or.inr hw
      · simp only [List.tail_cons, List.mem_cons] at hw ⊢
        exact Or.inr hw

end Linked

namespace IsCycle

variable {next prev next' prev' : Nat → Nat}

theorem nil : IsCycle next prev [] := ⟨List.nodup_nil, trivial, by simp⟩

theorem single {x : Nat} : IsCycle next prev [x] ↔ next x = x ∧ prev x = x := by
  constructor
  · intro h; exact h.wrap x x rfl rfl
  · intro h; exact ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, trivial, by simp [h]⟩

theorem congr {L : List Nat} (h : IsCycle next prev L) (hn : ∀ u ∈ L, next' u = next u)
    (hp : ∀ v ∈ L, prev' v = prev v) : IsCycle next' prev' L := by
  refine ⟨h.nodup, h.linked.congr (fun u hu => hn u (mem_of_mem_dropLast hu))
    (fun v hv => hp v (List.mem_of_mem_tail hv)), ?_⟩
  intro a b ha hb
  rw [hn b (List.mem_of_getLast? hb), hp a (List.mem_of_head? ha)]
  exact h.wrap a b ha hb

/-- Remove `e` from anywhere in the cycle. Only the predecessor's `next` and the successor's
`prev` change. -/
theorem remove {A B : List Nat} {e : Nat} (h : IsCycle next prev (A ++ e :: B))
    (hn : ∀ u ∈ A ++ B, next' u = if u = prev e then next e else next u)
    (hp : ∀ v ∈ A ++ B, prev' v = if v = next e then prev e else prev v) :
    IsCycle next' prev' (A ++ B) := by
  have hnd := h.nodup
  have hndA : A.Nodup := (List.nodup_append.1 hnd).1
  have hndeB : (e :: B).Nodup := (List.nodup_append.1 hnd).2.1
  have hndB : B.Nodup := (List.nodup_cons.1 hndeB).2
  have hdisj : ∀ a ∈ A, ∀ b ∈ e :: B, a ≠ b := (List.nodup_append.1 hnd).2.2
  have hnd' : (A ++ B).Nodup :=
    List.nodup_append.2 ⟨hndA, hndB, fun a ha b hb => hdisj a ha b (by simp [hb])⟩
  have hsplit := Linked.append_iff.1 h.linked
  have hLA : Linked next prev A := hsplit.1
  have hLeB : Linked next prev (e :: B) := hsplit.2.1
  have hLB : Linked next prev B := hLeB.tail
  cases A with
  | nil =>
    cases B with
    | nil => exact IsCycle.nil
    | cons b B =>
      -- the cycle is `e :: b :: B`; the result is `b :: B`
      simp only [List.nil_append] at hn hp h ⊢
      have hL : b :: B ≠ [] := by simp
      have hlast := getLast_mem_some hL
      have hw : next ((b :: B).getLast hL) = e ∧ prev e = (b :: B).getLast hL :=
        h.wrap e _ rfl (by rw [List.getLast?_cons, hlast]; rfl)
      have hne : next e = b := hLeB.1
      refine ⟨hndB, hLB.congr (fun u hu => ?_) (fun v hv => ?_), ?_⟩
      · rw [hn u (mem_of_mem_dropLast hu), ite_eq_right]
        rw [hw.2]; exact ne_getLast_of_mem_dropLast hndB hu hlast
      · rw [hp v (List.mem_of_mem_tail hv), ite_eq_right]
        rw [hne]; exact ne_head_of_mem_tail hndB hv rfl
      · intro x y hx hy
        have hxb : x = b := (Option.some.inj hx).symm
        have hyt : y = (b :: B).getLast hL := Option.some.inj (hy.symm.trans hlast)
        rw [hxb, hyt, hn _ (List.mem_of_getLast? hlast), ite_eq_left hw.2.symm, hp b (by simp),
          ite_eq_left hne.symm]
        exact ⟨hne, hw.2⟩
  | cons a A =>
    have hLa : a :: A ≠ [] := by simp
    have hlastA := getLast_mem_some hLa
    have hjoin := hsplit.2.2 _ e hlastA rfl
    have hlA_mem : (a :: A).getLast hLa ∈ a :: A := List.mem_of_getLast? hlastA
    cases B with
    | nil =>
      -- the cycle is `a :: A ++ [e]`; the result is `a :: A`
      simp only [List.append_nil] at hn hp ⊢
      have hw := h.wrap a e (by simp) (getLast?_cons_snoc a A e)
      refine ⟨hndA, hLA.congr (fun u hu => ?_) (fun v hv => ?_), ?_⟩
      · rw [hn u (mem_of_mem_dropLast hu), ite_eq_right]
        rw [hjoin.2]; exact ne_getLast_of_mem_dropLast hndA hu hlastA
      · rw [hp v (List.mem_of_mem_tail hv), ite_eq_right]
        rw [hw.1]; exact ne_head_of_mem_tail hndA hv rfl
      · intro x y hx hy
        have hxa : x = a := (Option.some.inj hx).symm
        have hyl : y = (a :: A).getLast hLa := Option.some.inj (hy.symm.trans hlastA)
        rw [hxa, hyl, hn _ hlA_mem, ite_eq_left hjoin.2.symm, hp a (by simp), ite_eq_left hw.1.symm]
        exact ⟨hw.1, hjoin.2⟩
    | cons b B =>
      -- the cycle is `a :: A ++ e :: b :: B`; the result is `a :: A ++ b :: B`
      have hne : next e = b := hLeB.1
      have hLb : b :: B ≠ [] := by simp
      have hlastB := getLast_mem_some hLb
      have hlB_mem : (b :: B).getLast hLb ∈ b :: B := List.mem_of_getLast? hlastB
      have hlast_all : (a :: A ++ e :: b :: B).getLast? = some ((b :: B).getLast hLb) := by
        rw [List.getLast?_append, List.getLast?_cons, hlastB]; rfl
      have hw : next ((b :: B).getLast hLb) = a ∧ prev a = (b :: B).getLast hLb :=
        h.wrap a _ (by simp) hlast_all
      have hl_notB : (a :: A).getLast hLa ∉ b :: B := fun hm =>
        hdisj _ hlA_mem _ (List.mem_cons_of_mem e hm) rfl
      have hb_notA : b ∉ a :: A := fun hm => hdisj b hm b (by simp) rfl
      have ht_ne_l : (b :: B).getLast hLb ≠ (a :: A).getLast hLa := fun he =>
        hl_notB (he ▸ hlB_mem)
      have ha_ne_b : a ≠ b := fun he => hb_notA (he ▸ List.mem_cons_self)
      have memA : ∀ u ∈ a :: A, u ∈ a :: A ++ b :: B := fun u hu => List.mem_append_left _ hu
      have memB : ∀ u ∈ b :: B, u ∈ a :: A ++ b :: B := fun u hu => List.mem_append_right _ hu
      refine ⟨hnd', Linked.append_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · refine hLA.congr (fun u hu => ?_) (fun v hv => ?_)
        · rw [hn u (memA u (mem_of_mem_dropLast hu)), ite_eq_right]
          rw [hjoin.2]; exact ne_getLast_of_mem_dropLast hndA hu hlastA
        · rw [hp v (memA v (List.mem_of_mem_tail hv)), ite_eq_right]
          rw [hne]; intro hvb; subst hvb; exact hb_notA (List.mem_of_mem_tail hv)
      · refine hLB.congr (fun u hu => ?_) (fun v hv => ?_)
        · have hu' := mem_of_mem_dropLast hu
          rw [hn u (memB u hu'), ite_eq_right]
          rw [hjoin.2]; intro hul; subst hul; exact hl_notB hu'
        · rw [hp v (memB v (List.mem_of_mem_tail hv)), ite_eq_right]
          rw [hne]; exact ne_head_of_mem_tail hndB hv rfl
      · intro x y hx hy
        have hxl : x = (a :: A).getLast hLa := Option.some.inj (hx.symm.trans hlastA)
        have hyb : y = b := (Option.some.inj hy).symm
        rw [hxl, hyb, hn _ (memA _ hlA_mem), ite_eq_left hjoin.2.symm, hp b (memB b (by simp)),
          ite_eq_left hne.symm]
        exact ⟨hne, hjoin.2⟩
      · intro x y hx hy
        have hxa : x = a := (Option.some.inj hx).symm
        have hy' : (a :: A ++ b :: B).getLast? = some ((b :: B).getLast hLb) := by
          rw [List.getLast?_append, hlastB]; rfl
        have hyt : y = (b :: B).getLast hLb := Option.some.inj (hy.symm.trans hy')
        rw [hxa, hyt, hn _ (memB _ hlB_mem), ite_eq_right (by rw [hjoin.2]; exact ht_ne_l),
          hp a (memA a (by simp)), ite_eq_right (by rw [hne]; exact ha_ne_b)]
        exact hw

/-- Link `x` after the first element `h`. -/
theorem insertAfterHead {h x : Nat} {M : List Nat} (hc : IsCycle next prev (h :: M))
    (hx : x ∉ h :: M)
    (hn : ∀ u ∈ h :: x :: M, next' u = if u = h then x else if u = x then next h else next u)
    (hp : ∀ v ∈ h :: x :: M, prev' v = if v = x then h else if v = next h then x else prev v) :
    IsCycle next' prev' (h :: x :: M) := by
  have hnd := hc.nodup
  have hxh : x ≠ h := fun e => hx (by simp [e])
  have hxM : x ∉ M := fun e => hx (by simp [e])
  have hhM : h ∉ M := (List.nodup_cons.1 hnd).1
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_cons.2 ⟨by simp [Ne.symm hxh, hhM], List.nodup_cons.2 ⟨hxM, (List.nodup_cons.1 hnd).2⟩⟩
  · cases M with
    | nil =>
      have hs := IsCycle.single.1 hc
      refine ⟨?_, ?_, trivial⟩
      · rw [hn h (by simp), ite_eq_left rfl]
      · rw [hp x (by simp), ite_eq_left rfl]
    | cons m M =>
      have hl := hc.linked
      have hnm : next h = m := hl.1
      have hpm : prev m = h := hl.2.1
      have hmx : m ≠ x := fun e => hxM (by simp [e])
      have hmh : m ≠ h := fun e => hhM (by simp [e])
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hn h (by simp), ite_eq_left rfl]
      · rw [hp x (by simp), ite_eq_left rfl]
      · rw [hn x (by simp), ite_eq_right hxh, ite_eq_left rfl, hnm]
      · rw [hp m (by simp), ite_eq_right hmx, ite_eq_left hnm.symm]
      · refine hl.2.2.congr (fun u hu => ?_) (fun v hv => ?_)
        · have hu' := mem_of_mem_dropLast hu
          rw [hn u (by simp [hu']), ite_eq_right, ite_eq_right]
          · intro e; subst e; exact hxM hu'
          · intro e; subst e; exact hhM hu'
        · have hv' : v ∈ M := by simpa using hv
          have hnd2 := (List.nodup_cons.1 hnd).2
          rw [hp v (by simp [hv']), ite_eq_right, ite_eq_right]
          · rw [hnm]; intro e; subst e; exact (List.nodup_cons.1 hnd2).1 hv'
          · intro e; subst e; exact hxM (List.mem_cons_of_mem m hv')
  · intro a b ha hb
    have hah : a = h := (Option.some.inj ha).symm
    rw [hah]
    cases M with
    | nil =>
      have hbx : b = x := Option.some.inj (hb.symm.trans rfl)
      rw [hbx]
      have hs := IsCycle.single.1 hc
      rw [hn x (by simp), ite_eq_right hxh, ite_eq_left rfl, hs.1, hp h (by simp), ite_eq_right (Ne.symm hxh),
        ite_eq_left hs.1.symm]
      exact ⟨rfl, rfl⟩
    | cons m M =>
      have hb' : (m :: M).getLast? = some b := by
        rw [getLast?_cons_cons, getLast?_cons_cons] at hb; exact hb
      have hw := hc.wrap h b rfl (by rw [List.getLast?_cons_cons]; exact hb')
      have hbM : b ∈ m :: M := List.mem_of_getLast? hb'
      have hbx : b ≠ x := fun e => hxM (e ▸ hbM)
      have hba : b ≠ h := fun e => hhM (e ▸ hbM)
      have hnm : next h = m := hc.linked.1
      have ham : h ≠ m := fun e => hhM (by simp [e])
      rw [hn b (by simp [hbM]), ite_eq_right hba, ite_eq_right hbx, hp h (by simp), ite_eq_right (Ne.symm hxh),
        hnm, ite_eq_right ham]
      exact hw

/-- Link `x` before the first element `h`; `x` becomes the first element. -/
theorem insertFront {h x : Nat} {M : List Nat} (hc : IsCycle next prev (h :: M)) (hx : x ∉ h :: M)
    (hn : ∀ u ∈ x :: h :: M, next' u = if u = x then h else if u = prev h then x else next u)
    (hp : ∀ v ∈ x :: h :: M, prev' v = if v = x then prev h else if v = h then x else prev v) :
    IsCycle next' prev' (x :: h :: M) := by
  have hnd := hc.nodup
  have hxh : x ≠ h := fun e => hx (by simp [e])
  have hxM : x ∉ M := fun e => hx (by simp [e])
  have hhM : h ∉ M := (List.nodup_cons.1 hnd).1
  -- the last element of the old cycle is `prev h`
  obtain ⟨t, ht⟩ : ∃ t, (h :: M).getLast? = some t := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  have hw := hc.wrap h t rfl ht
  have htmem : t ∈ h :: M := List.mem_of_getLast? ht
  have htx : t ≠ x := fun e => hx (e ▸ htmem)
  refine ⟨List.nodup_cons.2 ⟨hx, hnd⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hn x (by simp), ite_eq_left rfl]
    · rw [hp h (by simp), ite_eq_right (Ne.symm hxh), ite_eq_left rfl]
    · refine hc.linked.congr (fun u hu => ?_) (fun v hv => ?_)
      · have hu' := mem_of_mem_dropLast hu
        rw [hn u (by simp [hu']), ite_eq_right, ite_eq_right]
        · rw [hw.2]; exact ne_getLast_of_mem_dropLast hnd hu ht
        · intro e; subst e; exact hx hu'
      · have hv' : v ∈ M := by simpa using hv
        rw [hp v (by simp [hv']), ite_eq_right, ite_eq_right]
        · intro e; subst e; exact hhM hv'
        · intro e; subst e; exact hxM hv'
  · intro a b ha hb
    have hax : a = x := (Option.some.inj ha).symm
    have hb' : (h :: M).getLast? = some b := by
      rw [List.getLast?_cons_cons] at hb; exact hb
    have hbt : b = t := Option.some.inj (hb'.symm.trans ht)
    rw [hax, hbt, hn t (by simp [htmem]), ite_eq_right htx, ite_eq_left hw.2.symm, hp x (by simp), ite_eq_left rfl,
      hw.2]
    exact ⟨rfl, rfl⟩

/-- Members of a cycle are linked to members. -/
theorem next_mem {L : List Nat} (hc : IsCycle next prev L) {u : Nat} (hu : u ∈ L) : next u ∈ L := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
  have hs := Linked.append_iff.1 hc.linked
  cases B with
  | nil =>
    cases hA : A with
    | nil =>
      subst hA
      have hs : next u = u ∧ prev u = u := IsCycle.single.1 (by simpa using hc)
      rw [hs.1]; simp
    | cons a A' =>
      subst hA
      have := (hc.wrap a u (by simp) (getLast?_cons_snoc a A' u)).1
      rw [this]; simp
  | cons b B =>
    rw [hs.2.1.1]; simp

theorem prev_mem {L : List Nat} (hc : IsCycle next prev L) {u : Nat} (hu : u ∈ L) : prev u ∈ L := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
  have hs := Linked.append_iff.1 hc.linked
  cases hA : A.getLast? with
  | none =>
    simp at hA; subst hA
    obtain ⟨t, ht⟩ : ∃ t, (u :: B).getLast? = some t := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have := (hc.wrap u t rfl (by simpa using ht)).2
    rw [this]; simpa using List.mem_of_getLast? ht
  | some a =>
    have := (hs.2.2 a u hA rfl).2
    rw [this]; simp [List.mem_of_getLast? hA]

/-- In a cycle of at least two elements nothing is its own successor. -/
theorem next_ne {L : List Nat} (hc : IsCycle next prev L) {x : Nat} (hx : x ∈ L)
    (hlen : 2 ≤ L.length) : next x ≠ x := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hnd := hc.nodup
  have hs := Linked.append_iff.1 hc.linked
  cases B with
  | cons b B =>
    rw [hs.2.1.1]
    intro e; subst e
    have := (List.nodup_append.1 hnd).2.1
    exact (List.nodup_cons.1 this).1 (by simp)
  | nil =>
    cases A with
    | nil => simp at hlen
    | cons a A =>
      have := (hc.wrap a x (by simp) (getLast?_cons_snoc a A x)).1
      rw [this]
      intro e; subst e
      exact (List.nodup_append.1 hnd).2.2 a (by simp) a (by simp) rfl

end IsCycle
end Cedarwood
