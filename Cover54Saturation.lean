import CoveringDesigns.SaturatedMatching.Split
import Cover54SaturationLocal
import Cover54SaturationBoards
import Mathlib.Tactic

namespace Cover54

open Finset CoveringDesigns CoveringDesigns.C20_11_3 CoveringDesigns.TwoKMinusTwo
open CoveringDesigns.SaturatedMatching

local notation "Point" => Fin 54
local notation "Block" => Finset Point

variable {C : Family Point} {p q : Point}

private theorem ground_size : Fintype.card Point = 2 * 28 - 2 := by decide

private theorem endpoint_bounds (s : Split C p q 28) (hC : IsCover C 28 3) :
    4 ≤ s.P.card ∧ 4 ≤ s.Q.card := by
  have hP := onlyBlocks_card_add_pair C p q
  have hQ := onlyBlocks_card_add_pair C q p
  rw [s.saturated] at hP
  rw [pair_degree_comm C q p, s.saturated] at hQ
  change s.P.card + 2 = degree C p at hP
  change s.Q.card + 2 = degree C q at hQ
  have hp := degree_ge_six ground_size (by decide : 9 ≤ 28) hC p
  have hq := degree_ge_six ground_size (by decide : 9 ≤ 28) hC q
  omega

private theorem initial_loss_arithmetic (u w n c d e : ℕ)
    (hu : 4 ≤ u) (hw : 4 ≤ w) (hb : u + w + n + 2 ≤ 13)
    (hc : c ≤ u*w) (hcount : d+e+2028 = 182*(u+w)+196*n+c) :
    d ≤ 32 := by
  have hu' : u ≤ 7 := by omega
  have hw' : w ≤ 7 := by omega
  interval_cases u <;> interval_cases w <;> norm_num at * <;> omega

private theorem initial_loss (s : Split C p q 28) (hC : IsCover C 28 3)
    (hb : C.card ≤ 13) : s.loss ≤ 32 := by
  obtain ⟨hp, hq⟩ := endpoint_bounds s hC
  have hparts := s.parts
  have hcap := s.exact_budget ground_size (by decide) hC
  norm_num [capacity] at hcap
  exact initial_loss_arithmetic _ _ _ _ _ _ hp hq (by omega)
    (s.cross_card_le ground_size (by decide) hC) hcap

private theorem split_no_second (s : Split C p q 28) (hC : IsCover C 28 3) (hb : C.card ≤ 13) :
    ∀ z, z ≠ p → z ≠ q → degree (star C q) z ≠ 2 := by
  intro z hzp hzq hsat
  have hz : z ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hzp,hzq]
  obtain ⟨E, hE, hw⟩ := second_partner_trace ground_size (by decide) hC s.endpoints
    s.left_mem s.right_mem s.union_eq s.inter_eq hz hsat
  have hcap := s.cap_Q hE
  have hl := s.loss_at hC (mem_onlyBlocks.mp hE).1
  change s.weight E = 28 - 2 at hw
  rw [hcap, hw] at hl
  norm_num [capacity] at hl
  have hbudget := initial_loss s hC hb
  omega

private theorem refined_arithmetic (u w n c d e : ℕ)
    (hu : 4 ≤ u) (hw : 4 ≤ w) (hb : u + w + n + 2 ≤ 13)
    (hc : c ≤ u*w) (hcount : d+e+2028 = 182*(u+w)+196*n+c)
    (h₁ : 25*c ≤ u*((w-2)*27)) (h₂ : 25*c ≤ w*((u-2)*27)) :
    d ≤ 24 := by
  have hu' : u ≤ 7 := by omega
  have hw' : w ≤ 7 := by omega
  interval_cases u <;> interval_cases w <;> norm_num at * <;> omega

private theorem refined_loss (s : Split C p q 28) (hC : IsCover C 28 3) (hb : C.card ≤ 13) :
    s.loss ≤ 24 := by
  obtain ⟨hp, hq⟩ := endpoint_bounds s hC
  have hparts := s.parts
  have hcap := s.exact_budget ground_size (by decide) hC
  have h₁ := s.refined_bound ground_size (by decide) hC (by omega) (split_no_second s hC hb)
  have h₂ := s.swap.refined_bound ground_size (by decide) hC (by simpa using (by omega : 2 ≤ s.P.card))
    (split_no_second s.swap hC hb)
  simp only [Split.swap_crosses, Split.swap_P, Split.swap_Q] at h₂
  norm_num [capacity] at hcap h₁ h₂
  exact refined_arithmetic _ _ _ _ _ _ hp hq (by omega)
    (s.cross_card_le ground_size (by decide) hC) hcap h₁ h₂

/-! The separation argument adapts `SaturatedMatching.Separation` by Rob Gardiner
to the 54-point capacity and loss bounds. -/

private theorem saturated_matching (hC : IsCover C 28 3) (hb : C.card ≤ 13)
    (hpq : p ≠ q) (hs : degree (star C p) q = 2) :
    ∀ z, z ≠ q → degree (star C q) z = 2 → z = p := by
  obtain ⟨s⟩ := Split.exists_of_saturated ground_size (by decide) hC hpq hs
  intro z hz hsat
  by_contra hzp
  exact split_no_second s hC hb z hzp hz hsat

private def reverseSides (s : Split C p q 28) : Split C p q 28 where
  left := s.right
  right := s.left
  distinct := s.distinct.symm
  left_mem := s.right_mem
  right_mem := s.left_mem
  left_card := s.right_card
  right_card := s.left_card
  endpoints := s.endpoints
  star_eq := s.star_eq.trans (pair_comm _ _)
  union_eq := (union_comm _ _).trans s.union_eq
  inter_eq := (inter_comm _ _).trans s.inter_eq

/-- A second saturated pair cannot be wholly in one residual side. -/
private theorem no_internal_left (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ∈ s.X) (hy : y ∈ s.X) (hxy : x ≠ y) :
    degree (star C x) y ≠ 2 := by
  intro hsat
  obtain ⟨E,hEC,_,hu,hi⟩ := SaturatedMatching.saturated_partner_of_mem
    (k := 28) ground_size (by decide) hC hxy hsat s.left_mem
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have hE : E = s.Y ∪ {x,y} := by
    rw [other_block_eq_complement hu hi,
      saturated_residual_complement s.union_eq s.inter_eq]
    rfl
  have hxp : x ≠ p := by intro he; subst x; exact (mem_sdiff.mp hx).2 (by simp)
  have hxq : x ≠ q := by intro he; subst x; exact (mem_sdiff.mp hx).2 (by simp)
  have hyp : y ≠ p := by intro he; subst y; exact (mem_sdiff.mp hy).2 (by simp)
  have hyq : y ≠ q := by intro he; subst y; exact (mem_sdiff.mp hy).2 (by simp)
  have hEN : E ∈ s.N := by
    apply mem_neitherBlocks.mpr
    refine ⟨hEC,?_,?_⟩
    · rw [hE]; simp [Split.Y,hxp.symm,hyp.symm]
    · rw [hE]; simp [Split.Y,hxq.symm,hyq.symm]
  have hleft : s.X ∩ E = {x,y} := by
    rw [hE,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp s.geometry.1]
    simp only [empty_union]
    exact inter_eq_right.mpr (by simp [insert_subset_iff,hx,hy])
  have hright : s.Y ∩ E = s.Y := by
    rw [hE]
    exact inter_eq_left.mpr subset_union_left
  have hw : s.weight E = 52 := by
    rw [Split.weight,hleft,hright,card_pair hxy,s.geometry.2.2.1]
  have hl := s.loss_at hC hEC
  rw [s.cap_N hEN,hw] at hl
  norm_num [capacity] at hl
  have hh := refined_loss s hC hb
  omega

/-- Every other saturated pair crosses the actual residual partition. -/
private theorem separates (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q)
    (hxy : x ≠ y) (hsat : degree (star C x) y = 2) :
    (x ∈ s.X ∧ y ∈ s.Y) ∨ (x ∈ s.Y ∧ y ∈ s.X) := by
  have hxU : x ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hx]
  have hyU : y ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hy]
  rcases mem_union.mp hxU with hxX | hxY <;> rcases mem_union.mp hyU with hyX | hyY
  · exact (no_internal_left s hC hb hxX hyX hxy hsat).elim
  · exact Or.inl ⟨hxX,hyY⟩
  · exact Or.inr ⟨hxY,hyX⟩
  · exact (no_internal_left (reverseSides s) hC hb hxY hyY hxy hsat).elim

/-- Two distinct saturated pairs cannot share any supporting block.
The hypotheses retain all four endpoint identities. -/
private theorem no_shared_support (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q)
    (hxy : x ≠ y) (hsat : degree (star C x) y = 2)
    {A : Finset Point} (hA : A ∈ C) (hpA : p ∈ A) (hqA : q ∈ A) :
    ¬ (x ∈ A ∧ y ∈ A) := by
  have ha : A ∈ star (star C p) q := by simp [CoveringDesigns.star,hA,hpA,hqA]
  rw [s.star_eq] at ha
  intro hboth
  rcases separates s hC hb hx hy hxy hsat with ⟨hxX,hyY⟩ | ⟨hxY,hyX⟩
  · rcases mem_insert.mp ha with he | he
    · subst A
      exact residual_not_mem_other (B := s.right) (D := s.left)
        (by simpa [inter_comm] using s.inter_eq) hyY hboth.2
    · have he := mem_singleton.mp he
      subst A
      exact residual_not_mem_other s.inter_eq hxX hboth.1
  · rcases mem_insert.mp ha with he | he
    · subst A
      exact residual_not_mem_other (B := s.right) (D := s.left)
        (by simpa [inter_comm] using s.inter_eq) hxY hboth.1
    · have he := mem_singleton.mp he
      subst A
      exact residual_not_mem_other s.inter_eq hyX hboth.2

/-- Different saturated cross-pairs have four distinct endpoints.
This uses global matching, not injectivity of a block assignment. -/
private theorem cross_disjoint (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) {z w : Point × Point}
    (hz : z ∈ s.crosses) (hw : w ∈ s.crosses) (hzw : z ≠ w) :
    (w.1 ≠ z.1 ∧ w.1 ≠ z.2) ∧ (w.2 ≠ z.1 ∧ w.2 ≠ z.2) := by
  obtain ⟨hzP,hzs⟩ := mem_filter.mp hz
  obtain ⟨hwP,hws⟩ := mem_filter.mp hw
  obtain ⟨hzX,hzY⟩ := mem_product.mp hzP
  obtain ⟨hwX,hwY⟩ := mem_product.mp hwP
  have hsep (x y : Point) (hx : x ∈ s.X) (hy : y ∈ s.Y) : x ≠ y := by
    intro he; exact disjoint_left.mp s.geometry.1 hx (he.symm ▸ hy)
  have hzneq := hsep z.1 z.2 hzX hzY
  have hwneq := hsep w.1 w.2 hwX hwY
  refine ⟨⟨?_,hsep _ _ hwX hzY⟩,⟨(hsep _ _ hzX hwY).symm,?_⟩⟩
  · intro he
    have hzrev : degree (star C z.2) z.1 = 2 := by rwa [pair_degree_comm]
    have hwrev : degree (star C z.1) w.2 = 2 := by simpa only [he] using hws
    have hh := saturated_matching hC hb hzneq.symm hzrev w.2
      (by simpa only [he] using hwneq.symm) hwrev
    exact hzw (Prod.ext he.symm hh.symm)
  · intro he
    have hwrev : degree (star C z.2) w.1 = 2 := by
      rw [pair_degree_comm]
      simpa only [he] using hws
    have hh := saturated_matching hC hb hzneq hzs w.1
      (by simpa only [he] using hwneq) hwrev
    exact hzw (Prod.ext hh.symm he.symm)

/-- Only after global separation is established does the first coordinate
of the actual block assignment become injective. -/
private theorem cross_card_le_first (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) : s.crosses.card ≤ s.P.card := by
  obtain ⟨f,hf,_⟩ := s.assignment ground_size (by decide) hC
  have hinj : Set.InjOn (fun z => (f z).1) s.crosses := by
    intro z hz w hw he
    change (f z).1 = (f w).1 at he
    by_contra hzw
    obtain ⟨hx,hy⟩ := cross_disjoint s hC hb hz hw hzw
    have hzP := mem_product.mp (mem_filter.mp hz).1
    have hwP := mem_product.mp (mem_filter.mp hw).1
    have hzneq : z.1 ≠ z.2 := by
      intro he
      exact disjoint_left.mp s.geometry.1 hzP.1 (he.symm ▸ hzP.2)
    have hwneq : w.1 ≠ w.2 := by
      intro he
      exact disjoint_left.mp s.geometry.1 hwP.1 (he.symm ▸ hwP.2)
    obtain ⟨sz⟩ := Split.exists_of_saturated (k := 28) ground_size
      (by decide) hC hzneq (mem_filter.mp hz).2
    have hzA : z.1 ∈ (f z).1 ∧ z.2 ∈ (f z).1 := by
      constructor <;> apply inter_subset_left <;> rw [(hf z hz).2.2] <;> simp
    have hwA : w.1 ∈ (f z).1 ∧ w.2 ∈ (f z).1 := by
      rw [he]
      constructor <;> apply inter_subset_left <;> rw [(hf w hw).2.2] <;> simp
    exact no_shared_support sz hC hb hx hy hwneq (mem_filter.mp hw).2
      (mem_onlyBlocks.mp (hf z hz).1).1 hzA.1 hzA.2 hwA
  exact card_le_card_of_injOn (fun z => (f z).1) (fun z hz => (hf z hz).1) hinj

private theorem separated_arithmetic (u w n c d e : ℕ)
    (hu : 4 ≤ u) (hw : 4 ≤ w) (hb : u + w + n + 2 ≤ 13)
    (hc₁ : c ≤ u) (hc₂ : c ≤ w)
    (hcount : d+e+2028 = 182*(u+w)+196*n+c) :
    c ≤ 4 ∧
      ((u = 4 ∧ w = 4 ∧ n = 3 ∧ d ≤ 20) ∨
        (u = 4 ∧ w = 5 ∧ n = 2 ∧ d ≤ 6) ∨
        (u = 5 ∧ w = 4 ∧ n = 2 ∧ d ≤ 6)) := by
  have hu' : u ≤ 7 := by omega
  have hw' : w ≤ 7 := by omega
  interval_cases u <;> interval_cases w <;> norm_num at * <;> omega

private theorem separated_loss (s : Split C p q 28)
    (hC : IsCover C 28 3) (hb : C.card ≤ 13) :
    s.crosses.card ≤ 4 ∧
      ((s.P.card = 4 ∧ s.Q.card = 4 ∧ s.N.card = 3 ∧ s.loss ≤ 20) ∨
        (s.P.card = 4 ∧ s.Q.card = 5 ∧ s.N.card = 2 ∧ s.loss ≤ 6) ∨
        (s.P.card = 5 ∧ s.Q.card = 4 ∧ s.N.card = 2 ∧ s.loss ≤ 6)) := by
  obtain ⟨hp, hq⟩ := endpoint_bounds s hC
  have h₁ := cross_card_le_first s hC hb
  have h₂ := cross_card_le_first s.swap hC hb
  simp only [Split.swap_crosses, Split.swap_P] at h₂
  have he := s.exact_budget ground_size (by decide) hC
  have hs := s.parts
  norm_num [capacity] at he
  exact separated_arithmetic _ _ _ _ _ _ hp hq (hs ▸ hb) h₁ h₂ he

private def endpointOnly (s : Split C p q 28) : Family Point := s.P ∪ s.Q

private def residual (s : Split C p q 28) : Family Point := endpointOnly s ∪ s.N

private def through (s : Split C p q 28) (z : Point) : Family Point :=
  star (residual s) z

private theorem mem_residual (s : Split C p q 28) (A : Block) :
    A ∈ residual s ↔ A ∈ C ∧ ¬ (p ∈ A ∧ q ∈ A) := by
  simp only [residual,endpointOnly,mem_union,Split.P,Split.Q,Split.N,
    mem_onlyBlocks,mem_neitherBlocks]
  tauto

private theorem mem_common (s : Split C p q 28) (A : Block) :
    A ∈ ({s.left,s.right} : Family Point) ↔ A ∈ C ∧ p ∈ A ∧ q ∈ A := by
  rw [← s.star_eq]
  simp [CoveringDesigns.star,and_assoc]

private theorem residual_eq (s : Split C p q 28) :
    residual s = C \ {s.left,s.right} := by
  ext A
  rw [mem_sdiff,mem_common,mem_residual]
  tauto

private theorem ep_disjoint_ne (s : Split C p q 28) :
    Disjoint (endpointOnly s) s.N := by
  rw [disjoint_left]
  intro A hA hN
  have hn := mem_neitherBlocks.mp hN
  rcases mem_union.mp hA with hp | hq
  · exact hn.2.1 (mem_onlyBlocks.mp hp).2.1
  · exact hn.2.2 (mem_onlyBlocks.mp hq).2.1

private theorem ep_card (s : Split C p q 28) (hp : s.P.card = 4) (hq : s.Q.card = 4) :
    (endpointOnly s).card = 8 := by
  have hd : Disjoint s.P s.Q := by
    rw [disjoint_left]
    exact fun A ha hb => (mem_onlyBlocks.mp ha).2.2 (mem_onlyBlocks.mp hb).2.1
  rw [endpointOnly,card_union_of_disjoint hd,hp,hq]

private theorem reverse_through (s : Split C p q 28) (z : Point) :
    through (reverseSides s) z = through s z := rfl

private theorem reverse_loss (s : Split C p q 28) : (reverseSides s).loss = s.loss := by
  simp [reverseSides,Split.loss,Split.weight,Split.cap,Split.X,Split.Y,Nat.mul_comm]

private theorem through_left (s : Split C p q 28) {z : Point} (hz : z ∈ s.X) :
    through s z = (star C z).erase s.left := by
  have hr : z ∉ s.right := residual_not_mem_other s.inter_eq hz
  unfold through
  rw [residual_eq]
  ext A
  simp only [CoveringDesigns.star,mem_filter,mem_sdiff,mem_insert,mem_singleton,mem_erase]
  constructor
  · rintro ⟨⟨hC,hn⟩,hzA⟩
    exact ⟨fun hl => hn (Or.inl hl),hC,hzA⟩
  · rintro ⟨hl,hC,hzA⟩
    exact ⟨⟨hC,fun he => he.elim hl (fun h => hr (h ▸ hzA))⟩,hzA⟩

private theorem through_card (s : Split C p q 28) {z : Point} (hz : z ∈ s.X)
    (hdeg : degree C z = 6) : (through s z).card = 5 := by
  have hl : s.left ∈ star C z := mem_filter.mpr ⟨s.left_mem,(mem_sdiff.mp hz).1⟩
  rw [through_left s hz,card_erase_of_mem hl]
  change degree C z - 1 = 5
  rw [hdeg]

private theorem trace_card (s : Split C p q 28) (A : Block) :
    (s.X ∩ A).card + (s.Y ∩ A).card + (A ∩ {p,q}).card = A.card :=
  trace_sum s.geometry.1 s.geometry.2.2.2 A

private theorem only_trace (s : Split C p q 28) (hC : IsCover C 28 3) {A : Block}
    (hA : A ∈ endpointOnly s) :
    A ∈ C ∧ (s.X ∩ A).card + (s.Y ∩ A).card = 27 ∧ s.cap A = 182 := by
  have ht := trace_card s A
  rcases mem_union.mp hA with hP | hQ
  · have h := mem_onlyBlocks.mp hP
    have hI : A ∩ {p,q} = {p} := by ext x; simp [h.2.1,h.2.2]
    rw [hI, card_singleton, hC.1 A h.1] at ht
    exact ⟨h.1,by omega,by simpa [capacity] using s.cap_P hP⟩
  · have h := mem_onlyBlocks.mp hQ
    have hI : A ∩ {p,q} = {q} := by ext x; simp [h.2.1,h.2.2]
    rw [hI, card_singleton, hC.1 A h.1] at ht
    exact ⟨h.1,by omega,by simpa [capacity] using s.cap_Q hQ⟩

private theorem neither_trace (s : Split C p q 28) (hC : IsCover C 28 3) {A : Block}
    (hA : A ∈ s.N) :
    A ∈ C ∧ (s.X ∩ A).card + (s.Y ∩ A).card = 28 ∧ s.cap A = 196 := by
  have h := mem_neitherBlocks.mp hA
  have ht := trace_card s A
  have hI : A ∩ {p,q} = ∅ := by ext x; simp [h.2.1,h.2.2]
  rw [hI,card_empty,Nat.add_zero,hC.1 A h.1] at ht
  exact ⟨h.1,ht,by simpa [capacity] using s.cap_N hA⟩

private theorem trace_left_of_sum (a b n : ℕ) (h : a+b=n) : a=n-b := by omega

private theorem ep_loss (s : Split C p q 28) (hC : IsCover C 28 3) {A : Block}
    (hA : A ∈ endpointOnly s) :
    s.cap A - s.weight A = 182 - (27-(s.Y ∩ A).card)*(s.Y ∩ A).card := by
  obtain ⟨_,ht,hcap⟩ := only_trace s hC hA
  rw [hcap,Split.weight,trace_left_of_sum _ _ _ ht]

private theorem ne_loss (s : Split C p q 28) (hC : IsCover C 28 3) {A : Block}
    (hA : A ∈ s.N) :
    s.cap A - s.weight A = 196 - (28-(s.Y ∩ A).card)*(s.Y ∩ A).card := by
  obtain ⟨_,ht,hcap⟩ := neither_trace s hC hA
  rw [hcap,Split.weight,trace_left_of_sum _ _ _ ht]

private theorem opposite_sum (C : Family Point) (z : Point) (Y : Block) :
    (∑ y ∈ Y, degree (star C z) y) = ∑ A ∈ star C z, (Y ∩ A).card := by
  simp only [degree, CoveringDesigns.star, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  split_ifs with hz
  · simp [← sum_filter, filter_mem_eq_inter]
  · simp

private theorem pair_floor_at (hC : IsCover C 28 3) {z y : Point} (hzy : z ≠ y)
    (hno : degree (star C z) y ≠ 2) : 3 ≤ degree (star C z) y := by
  have := pair_ge_two ground_size (by decide) hC hzy
  omega

private theorem opposite_requirement (s : Split C p q 28) (hC : IsCover C 28 3) {z : Point}
    (hz : z ∈ s.X) (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) :
    78 ≤ ∑ A ∈ through s z, (s.Y ∩ A).card := by
  have hcross : 78 ≤ ∑ y ∈ s.Y, degree (star C z) y := calc
    78 = ∑ _y ∈ s.Y, (3 : ℕ) := by simp [s.geometry.2.2.1]
    _ ≤ _ := sum_le_sum fun y hy =>
      have hzy : z ≠ y := fun e => disjoint_left.mp s.geometry.1 hz (e.symm ▸ hy)
      pair_floor_at hC hzy (hno y hzy)
  have hzero : (s.Y ∩ s.left).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro y hy
    exact residual_not_mem_other (B := s.right) (D := s.left)
      (by simpa [inter_comm] using s.inter_eq) (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hleft : s.left ∈ star C z := mem_filter.mpr ⟨s.left_mem,(mem_sdiff.mp hz).1⟩
  have he := sum_erase_add (star C z) (fun A => (s.Y ∩ A).card) hleft
  dsimp only at he
  rw [hzero,add_zero] at he
  rwa [opposite_sum,← he,← through_left s hz] at hcross

private theorem available_lows (s : Split C p q 28) (hC : IsCover C 28 3) (hb : C.card ≤ 13) :
    ∃ T : Finset Point, T.card = 4 ∧ ∀ z ∈ T, z ∈ s.X ∪ s.Y ∧ degree C z = 6 ∧
      ∀ y, z ≠ y → degree (star C z) y ≠ 2 := by
  classical
  have hdeg := degree_ge_six ground_size (by decide : 9 ≤ 28) hC
  have hlow := minimum_points_bound hC.1 hdeg
  change 54 * (6 + 1) ≤ 28 * C.card + (minimumPoints C 6).card at hlow
  let W := ({p,q} : Finset Point) ∪ (s.crosses.image Prod.fst ∪ s.crosses.image Prod.snd)
  have hW : W.card ≤ 10 := by
    have h₁ := card_union_le ({p,q} : Finset Point)
      (s.crosses.image Prod.fst ∪ s.crosses.image Prod.snd)
    have h₂ := card_union_le (s.crosses.image Prod.fst) (s.crosses.image Prod.snd)
    have h₃ := card_image_le (s := s.crosses) (f := Prod.fst)
    have h₄ := card_image_le (s := s.crosses) (f := Prod.snd)
    have hc := (separated_loss s hC hb).1
    rw [card_pair s.endpoints] at h₁
    dsimp only [W]
    omega
  have hdiff : 4 ≤ ((minimumPoints C 6) \ W).card := by
    have he := card_sdiff_add_card_inter (minimumPoints C 6) W
    have hi : (minimumPoints C 6 ∩ W).card ≤ W.card := card_le_card inter_subset_right
    omega
  obtain ⟨T,hsub,hT⟩ := exists_subset_card_eq hdiff
  refine ⟨T,hT,?_⟩
  intro z hz
  obtain ⟨hzlow,hzW⟩ := mem_sdiff.mp (hsub hz)
  have hznot : z ∉ ({p,q} : Finset Point) := fun h => hzW (mem_union.mpr (Or.inl h))
  have hzneq : z ≠ p ∧ z ≠ q := by simpa using hznot
  have hdz := (mem_filter.mp hzlow).2
  have hzxy : z ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; exact mem_sdiff.mpr ⟨mem_univ _,hznot⟩
  refine ⟨hzxy,hdz,?_⟩
  intro y hzy hy
  by_cases hyp : y = p
  · subst y
    exact split_no_second s.swap hC hb z hzneq.2 hzneq.1 (by rwa [pair_degree_comm])
  by_cases hyq : y = q
  · subst y
    exact split_no_second s hC hb z hzneq.1 hzneq.2 (by rwa [pair_degree_comm])
  rcases separates s hC hb hzneq ⟨hyp,hyq⟩ hzy hy with ⟨hzX,hyY⟩ | ⟨hzY,hyX⟩
  · apply hzW
    exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image.mpr
      ⟨(z,y), mem_filter.mpr ⟨mem_product.mpr ⟨hzX,hyY⟩,hy⟩, rfl⟩))))
  · apply hzW
    exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(y,z), mem_filter.mpr ⟨mem_product.mpr ⟨hyX,hzY⟩, by rwa [pair_degree_comm]⟩, rfl⟩))))

private def epThrough (s : Split C p q 28) (z : Point) : Family Point :=
  (endpointOnly s).filter (fun A => z ∈ A)

private def neThrough (s : Split C p q 28) (z : Point) : Family Point :=
  s.N.filter (fun A => z ∈ A)

private theorem through_union (s : Split C p q 28) (z : Point) :
    through s z = epThrough s z ∪ neThrough s z := by
  ext A
  simp only [through,CoveringDesigns.star,residual,epThrough,neThrough,mem_filter,mem_union]
  tauto

private theorem through_disjoint (s : Split C p q 28) (z : Point) :
    Disjoint (epThrough s z) (neThrough s z) :=
  (ep_disjoint_ne s).mono (filter_subset _ _) (filter_subset _ _)

private theorem mem_through (s : Split C p q 28) (z : Point) (A : Block) :
    A ∈ through s z ↔ A ∈ C ∧ z ∈ A ∧ ¬ (p ∈ A ∧ q ∈ A) := by
  simp only [through,CoveringDesigns.star,mem_filter,mem_residual]
  tauto

private theorem mem_pair_star (C : Family Point) (x y : Point) (A : Block) :
    A ∈ star (star C x) y ↔ A ∈ C ∧ x ∈ A ∧ y ∈ A := by
  simp [CoveringDesigns.star,and_assoc]

private theorem same_side_degree (s : Split C p q 28) {x y : Point}
    (hx : x ∈ s.X) (hy : y ∈ s.X) :
    degree (star C x) y = (through s x ∩ through s y).card + 1 := by
  have hl := (mem_common s s.left).mp (by simp)
  have hxL := (mem_sdiff.mp hx).1
  have hyL := (mem_sdiff.mp hy).1
  have hxR := residual_not_mem_other s.inter_eq hx
  have hnot : s.left ∉ through s x ∩ through s y := fun he =>
    ((mem_through s x s.left).mp (mem_inter.mp he).1).2.2 hl.2
  have he : star (star C x) y = insert s.left (through s x ∩ through s y) := by
    ext A
    simp only [mem_pair_star,mem_insert,mem_inter,mem_through]
    constructor
    · intro h
      by_cases hboth : p ∈ A ∧ q ∈ A
      · rcases mem_insert.mp ((mem_common s A).mpr ⟨h.1,hboth⟩) with hA | hA
        · exact Or.inl hA
        · exact (hxR ((mem_singleton.mp hA) ▸ h.2.1)).elim
      · exact Or.inr ⟨⟨h.1,h.2.1,hboth⟩,h.1,h.2.2,hboth⟩
    · rintro (rfl | ⟨h₁,h₂⟩)
      · exact ⟨s.left_mem,hxL,hyL⟩
      · exact ⟨h₁.1,h₁.2.1,h₂.2.1⟩
  change (star (star C x) y).card = _
  rw [he,card_insert_of_not_mem hnot]

private theorem opposite_side_degree (s : Split C p q 28) {x y : Point}
    (hx : x ∈ s.X) (hy : y ∈ s.Y) :
    degree (star C x) y = (through s x ∩ through s y).card := by
  have hxR := residual_not_mem_other s.inter_eq hx
  have hyL := residual_not_mem_other (B := s.right) (D := s.left)
    (by simpa [inter_comm] using s.inter_eq) hy
  change (star (star C x) y).card = _
  congr 1
  ext A
  simp only [mem_pair_star,mem_inter,mem_through]
  constructor
  · intro h
    have hn : ¬ (p ∈ A ∧ q ∈ A) := by
      intro hboth
      rcases mem_insert.mp ((mem_common s A).mpr ⟨h.1,hboth⟩) with hA | hA
      · exact hyL (hA ▸ h.2.2)
      · exact hxR ((mem_singleton.mp hA) ▸ h.2.1)
    exact ⟨⟨h.1,h.2.1,hn⟩,h.1,h.2.2,hn⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.1,h₁.2.1,h₂.2.1⟩

private theorem local_trace_data (s : Split C p q 28) (hC : IsCover C 28 3) {z : Point}
    (hz : z ∈ s.X) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) :
    (epThrough s z).card + (neThrough s z).card = 5 ∧
      (∀ A ∈ epThrough s z ∪ neThrough s z, (s.Y ∩ A).card ≤ 26) ∧
      78 ≤ (∑ A ∈ epThrough s z, (s.Y ∩ A).card) + (∑ A ∈ neThrough s z, (s.Y ∩ A).card) ∧
      (∑ A ∈ epThrough s z, (182 - (27-(s.Y ∩ A).card)*(s.Y ∩ A).card)) +
        (∑ A ∈ neThrough s z, (196 - (28-(s.Y ∩ A).card)*(s.Y ∩ A).card)) ≤ s.loss := by
  have hd := through_disjoint s z
  refine ⟨?_,?_,?_,?_⟩
  · rw [← card_union_of_disjoint hd,← through_union]
    exact through_card s hz hdeg
  · intro A _
    exact (card_le_card inter_subset_left).trans_eq s.geometry.2.2.1
  · rw [← sum_union hd,← through_union]
    exact opposite_requirement s hC hz hno
  · have he : (∑ A ∈ epThrough s z, (182 - (27-(s.Y ∩ A).card)*(s.Y ∩ A).card)) =
        ∑ A ∈ epThrough s z, (s.cap A - s.weight A) :=
      by
        apply sum_congr rfl
        intro A hA
        change A ∈ (endpointOnly s).filter (fun E => z ∈ E) at hA
        exact (ep_loss s hC (mem_filter.mp hA).1).symm
    have hn : (∑ A ∈ neThrough s z, (196 - (28-(s.Y ∩ A).card)*(s.Y ∩ A).card)) =
        ∑ A ∈ neThrough s z, (s.cap A - s.weight A) :=
      by
        apply sum_congr rfl
        intro A hA
        change A ∈ s.N.filter (fun E => z ∈ E) at hA
        exact (ne_loss s hC (mem_filter.mp hA).1).symm
    rw [he,hn,← sum_union hd,← through_union]
    exact sum_le_sum_of_subset_of_nonneg (fun A hA => ((mem_through s z A).mp hA).1)
      (fun _ _ _ => Nat.zero_le _)

private theorem tight_profile (s : Split C p q 28) (hC : IsCover C 28 3) {z : Point}
    (hn : s.N.card ≤ 3) (hd : s.loss ≤ 20) (hz : z ∈ s.X) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) :
    (∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17) ∧
      ((neThrough s z).filter (fun A => (s.Y ∩ A).card = 14)).card ≤ 1 := by
  obtain ⟨hcard,hbound,hsum,hloss⟩ := local_trace_data s hC hz hdeg hno
  have htag : (neThrough s z).card ≤ 3 := (card_filter_le (s := s.N) (p := fun A => z ∈ A)).trans hn
  rw [through_union]
  exact local_trace_bounds (epThrough s z) (neThrough s z) (fun A => (s.Y ∩ A).card)
    hcard hbound hsum htag (hloss.trans hd)

private theorem loss_six_arithmetic (d n : ℕ) (hd : d ≤ 6) (hn : n ≤ 2) (h : 22 ≤ d+2*n) :
    False := by omega

private theorem local_impossible_six (s : Split C p q 28) (hC : IsCover C 28 3) {z : Point}
    (hn : s.N.card ≤ 2) (hd : s.loss ≤ 6) (hz : z ∈ s.X) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) : False := by
  obtain ⟨hcard,hbound,hsum,hloss⟩ := local_trace_data s hC hz hdeg hno
  have htag : (neThrough s z).card ≤ 2 := (card_filter_le (s := s.N) (p := fun A => z ∈ A)).trans hn
  have hfloor := local_loss_floor (epThrough s z) (neThrough s z) (fun A => (s.Y ∩ A).card)
    hcard hbound hsum
  exact loss_six_arithmetic _ _ (hloss.trans hd) htag hfloor

private theorem trace_partition_arithmetic (x y n : ℕ)
    (hx : 14 ≤ x) (hy : 14 ≤ y) (h : x+y=n) : n ≠ 27 ∧ (n=28 → y=14) := by
  omega

private theorem tight_opposites_impossible (s : Split C p q 28) (hC : IsCover C 28 3)
    (hn : s.N.card ≤ 3) (hd : s.loss ≤ 20) {x y : Point}
    (hx : x ∈ s.X) (hy : y ∈ s.Y) (hx₆ : degree C x = 6) (hy₆ : degree C y = 6)
    (hxno : ∀ z, x ≠ z → degree (star C x) z ≠ 2)
    (hyno : ∀ z, y ≠ z → degree (star C y) z ≠ 2) : False := by
  obtain ⟨hxt,hxone⟩ := tight_profile s hC hn hd hx hx₆ hxno
  have hyt := (tight_profile (reverseSides s) hC hn (by simpa only [reverse_loss] using hd) hy hy₆ hyno).1
  have hsub : through s x ∩ through s y ⊆
      (neThrough s x).filter (fun A => (s.Y ∩ A).card = 14) := by
    intro A hA
    obtain ⟨hAx,hAy⟩ := mem_inter.mp hA
    have hyA : A ∈ through (reverseSides s) y := (reverse_through s y).symm ▸ hAy
    have hxt' := (hxt A hAx).1
    have hyt' : 14 ≤ (s.X ∩ A).card := (hyt A hyA).1
    have hR : A ∈ residual s := (mem_filter.mp hAx).1
    rcases mem_union.mp hR with hE | hN
    · exact ((trace_partition_arithmetic _ _ _ hyt' hxt' (only_trace s hC hE).2.1).1 rfl).elim
    · have h14 := (trace_partition_arithmetic _ _ _ hyt' hxt' (neither_trace s hC hN).2.1).2 rfl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hN,(mem_filter.mp hAx).2⟩,h14⟩
  have hupper := (card_le_card hsub).trans hxone
  have hxy : x ≠ y := fun e => disjoint_left.mp s.geometry.1 hx (e.symm ▸ hy)
  have hlower := pair_floor_at hC hxy (hxno y hxy)
  rw [opposite_side_degree s hx hy] at hlower
  exact (by decide : ¬ (3 : ℕ) ≤ 1) (hlower.trans hupper)

private def occupancy (T : Finset Point) (A : Block) : ℕ :=
  (T.filter (fun z => z ∈ A)).card

private def displacement (s : Split C p q 28) (T : Finset Point) (A : Block) : ℕ :=
  if 0 < occupancy T A then (s.Y ∩ A).card-14 else 0

private theorem occupied_in (T : Finset Point) {A : Block} {z : Point}
    (hz : z ∈ T) (hA : z ∈ A) : 0 < occupancy T A :=
  card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hA⟩⟩

private theorem occupancy_upper {T : Finset Point} (hT : T.card = 4) (A : Block) :
    occupancy T A ≤ 4 :=
  (card_filter_le (s := T) (p := fun z => z ∈ A)).trans_eq hT

private theorem occupied_trace (s : Split C p q 28) (T : Finset Point)
    (hprof : ∀ z ∈ T, ∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17)
    {A : Block} (hA : A ∈ residual s) (hocc : 0 < occupancy T A) :
    14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17 := by
  obtain ⟨z,hz⟩ := card_pos.mp hocc
  obtain ⟨hzT,hzA⟩ := mem_filter.mp hz
  exact hprof z hzT A (mem_filter.mpr ⟨hA,hzA⟩)

private theorem displacement_upper (s : Split C p q 28) (T : Finset Point)
    (hprof : ∀ z ∈ T, ∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17)
    {A : Block} (hA : A ∈ residual s) : displacement s T A ≤ 3 := by
  unfold displacement
  split_ifs with h
  · exact Nat.sub_le_sub_right (occupied_trace s T hprof hA h).2 14
  · decide

private theorem shifted_ep_loss (a : ℕ) (h₁ : 14 ≤ a) (h₂ : a ≤ 17) :
    (a-14)^2 + (a-14) = 182 - (27-a)*a := by
  interval_cases a <;> decide

private theorem shifted_ne_loss (a : ℕ) (h₁ : 14 ≤ a) (h₂ : a ≤ 17) :
    (a-14)^2 = 196 - (28-a)*a := by
  interval_cases a <;> decide

private theorem board_loss (s : Split C p q 28) (hC : IsCover C 28 3) (T : Finset Point)
    (hprof : ∀ z ∈ T, ∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17) :
    (∑ A ∈ endpointOnly s, ((displacement s T A)^2 + displacement s T A)) +
      (∑ A ∈ s.N, (displacement s T A)^2) ≤ s.loss := by
  have hE (A : Block) (hA : A ∈ endpointOnly s) :
      (displacement s T A)^2 + displacement s T A ≤ s.cap A - s.weight A := by
    unfold displacement
    split_ifs with h
    · have hn := occupied_trace s T hprof (mem_union.mpr (Or.inl hA)) h
      rw [ep_loss s hC hA,shifted_ep_loss _ hn.1 hn.2]
    · simp
  have hN (A : Block) (hA : A ∈ s.N) :
      (displacement s T A)^2 ≤ s.cap A - s.weight A := by
    unfold displacement
    split_ifs with h
    · have hn := occupied_trace s T hprof (mem_union.mpr (Or.inr hA)) h
      rw [ne_loss s hC hA,shifted_ne_loss _ hn.1 hn.2]
    · simp
  calc
    _ ≤ (∑ A ∈ endpointOnly s, (s.cap A - s.weight A)) + (∑ A ∈ s.N, (s.cap A - s.weight A)) :=
      add_le_add (sum_le_sum hE) (sum_le_sum hN)
    _ = ∑ A ∈ residual s, (s.cap A - s.weight A) :=
      (sum_union (ep_disjoint_ne s)).symm
    _ ≤ s.loss := sum_le_sum_of_subset_of_nonneg
      (fun A hA => ((mem_residual s A).mp hA).1) (fun _ _ _ => Nat.zero_le _)

private theorem shift_enough (d : ℕ) (h : 78 ≤ d+70) : 8 ≤ d := by omega

private theorem point_displacement_sum (s : Split C p q 28) (hC : IsCover C 28 3)
    (T : Finset Point) {z : Point} (hzT : z ∈ T) (hz : z ∈ s.X) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2)
    (hprof : ∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17) :
    8 ≤ ∑ A ∈ through s z, displacement s T A := by
  have hu := through_card s hz hdeg
  have hsum := opposite_requirement s hC hz hno
  have hre :
      (∑ A ∈ through s z, (s.Y ∩ A).card) =
        ∑ A ∈ through s z, (displacement s T A + 14) := by
    apply sum_congr rfl
    intro A hA
    have ht := (hprof A hA).1
    have ho := occupied_in T hzT ((mem_through s z A).mp hA).2.1
    simp only [displacement,if_pos ho,Nat.sub_add_cancel ht]
  rw [hre,sum_add_distrib,sum_const,nsmul_eq_mul,hu] at hsum
  exact shift_enough _ hsum

private theorem pair_excess_arithmetic (s : ℕ) (h : s+53*3 = 162) : s = 3 := by omega

private theorem unpartnered_excess (hC : IsCover C 28 3) {z : Point} (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) :
    (∑ y ∈ univ.erase z, (degree (star C z) y - 3)) = 3 := by
  have hsum := pair_sum hC.1 z
  rw [hdeg] at hsum
  have hre :
      (∑ y ∈ univ.erase z, (degree (star C z) y - 3 + 3)) =
      ∑ y ∈ univ.erase z, degree (star C z) y := by
    apply sum_congr rfl
    intro y hy
    have hn := (mem_erase.mp hy).1.symm
    exact Nat.sub_add_cancel (pair_floor_at hC hn (hno y hn))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ z),
    card_univ, Fintype.card_fin, hsum] at hre
  exact pair_excess_arithmetic _ hre

private theorem overlap_excess_arithmetic (m j : ℕ) (h : m = j+1) (hm : 3 ≤ m) :
    j = m-3+2 := by omega

private theorem overlap_sum_bound (s : Split C p q 28) (hC : IsCover C 28 3)
    {T : Finset Point} (hT : T.card = 4) (hside : T ⊆ s.X)
    {z : Point} (hz : z ∈ T) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) :
    (∑ y ∈ T, (through s z ∩ through s y).card) ≤ 14 := by
  have hb :
      (∑ y ∈ T.erase z, (degree (star C z) y - 3)) ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ y⟩)
      (fun _ _ _ => Nat.zero_le _)).trans_eq (unpartnered_excess hC hdeg hno)
  have hp :
      (∑ y ∈ T.erase z, (through s z ∩ through s y).card) =
      ∑ y ∈ T.erase z, (degree (star C z) y - 3 + 2) := by
    apply sum_congr rfl
    intro y hy
    have hzy := (mem_erase.mp hy).1.symm
    exact overlap_excess_arithmetic _ _
      (same_side_degree s (hside hz) (hside (mem_erase.mp hy).2))
      (pair_floor_at hC hzy (hno y hzy))
  rw [← sum_erase_add T (fun y => (through s z ∩ through s y).card) hz,
    inter_self,through_card s (hside hz) hdeg,hp,sum_add_distrib,sum_const,
    nsmul_eq_mul,card_erase_of_mem hz,hT]
  exact add_le_add_right (add_le_add_right hb 6) 5

private theorem tight_side_impossible (s : Split C p q 28) (hC : IsCover C 28 3)
    (hp : s.P.card = 4) (hq : s.Q.card = 4) (hN : s.N.card = 3) (hD : s.loss ≤ 20)
    {T : Finset Point} (hT : T.card = 4) (hside : T ⊆ s.X)
    (hlow : ∀ z ∈ T, degree C z = 6 ∧ ∀ y, z ≠ y → degree (star C z) y ≠ 2) : False := by
  have hprof (z : Point) (hz : z ∈ T) :
      ∀ A ∈ through s z, 14 ≤ (s.Y ∩ A).card ∧ (s.Y ∩ A).card ≤ 17 :=
    (tight_profile s hC hN.le hD (hside hz) (hlow z hz).1 (hlow z hz).2).1
  have hlin : 32 ≤ ∑ A ∈ residual s, occupancy T A * displacement s T A := by
    unfold occupancy
    rw [weighted_degree_sum]
    change 32 ≤ ∑ z ∈ T, ∑ A ∈ through s z, displacement s T A
    calc
      32 = ∑ _z ∈ T, (8 : ℕ) := by simp [hT]
      _ ≤ _ := sum_le_sum (fun z hz =>
        point_displacement_sum s hC T hz (hside hz) (hlow z hz).1 (hlow z hz).2 (hprof z hz))
  have hsq : (∑ A ∈ residual s, (occupancy T A)^2) ≤ 56 := by
    unfold occupancy
    rw [square_degree_sum]
    change (∑ z ∈ T, ∑ y ∈ T, (through s z ∩ through s y).card) ≤ 56
    calc
      _ ≤ ∑ _z ∈ T, (14 : ℕ) := sum_le_sum (fun z hz =>
        overlap_sum_bound s hC hT hside hz (hlow z hz).1 (hlow z hz).2)
      _ = 56 := by simp [hT]
  exact board_impossible (endpointOnly s) s.N (displacement s T) (occupancy T)
    (ep_card s hp hq) hN (ep_disjoint_ne s) (fun _ hA => displacement_upper s T hprof hA)
    (fun A _ => occupancy_upper hT A) ((board_loss s hC T hprof).trans hD) hlin hsq

private theorem close_six (s : Split C p q 28) (hC : IsCover C 28 3) (hb : C.card ≤ 13)
    (hN : s.N.card = 2) (hD : s.loss ≤ 6) : False := by
  obtain ⟨T,hT,hprops⟩ := available_lows s hC hb
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by rw [hT]; decide)
  obtain ⟨hxy,hdeg,hno⟩ := hprops z hz
  rcases mem_union.mp hxy with hx | hy
  · exact local_impossible_six s hC hN.le hD hx hdeg hno
  · exact local_impossible_six (reverseSides s) hC hN.le (by simpa only [reverse_loss] using hD) hy hdeg hno

private theorem close_twenty (s : Split C p q 28) (hC : IsCover C 28 3) (hb : C.card ≤ 13)
    (hp : s.P.card = 4) (hq : s.Q.card = 4) (hN : s.N.card = 3) (hD : s.loss ≤ 20) :
    False := by
  obtain ⟨T,hT,hprops⟩ := available_lows s hC hb
  have hlow := fun z hz => (hprops z hz).2
  by_cases hx : ∃ z ∈ T, z ∈ s.X
  · obtain ⟨z,hz,hzx⟩ := hx
    have hside : T ⊆ s.X := by
      intro y hy
      rcases mem_union.mp (hprops y hy).1 with h | h
      · exact h
      · exact (tight_opposites_impossible s hC hN.le hD hzx h
          (hlow z hz).1 (hlow y hy).1 (hlow z hz).2 (hlow y hy).2).elim
    exact tight_side_impossible s hC hp hq hN hD hT hside hlow
  · have hy : T ⊆ s.Y := by
      intro z hz
      rcases mem_union.mp (hprops z hz).1 with h | h
      · exact (hx ⟨z,hz,h⟩).elim
      · exact h
    exact tight_side_impossible (reverseSides s) hC hp hq hN (by simpa only [reverse_loss] using hD) hT hy hlow

theorem no_saturation (hC : IsCover C 28 3) (hb : C.card ≤ 13) (hpq : p ≠ q) :
    degree (star C p) q ≠ 2 := by
  intro hs
  obtain ⟨s⟩ := Split.exists_of_saturated ground_size (by decide) hC hpq hs
  rcases (separated_loss s hC hb).2 with ⟨hp,hq,hN,hD⟩ | ⟨_,_,hN,hD⟩ | ⟨_,_,hN,hD⟩
  · exact close_twenty s hC hb hp hq hN hD
  · exact close_six s hC hb hN hD
  · exact close_six s hC hb hN hD

theorem covering_pair_floor (hC : IsCover C 28 3) (hb : C.card ≤ 13) (hpq : p ≠ q) :
    3 ≤ degree (star C p) q :=
  pair_floor_at hC hpq (no_saturation hC hb hpq)

end Cover54

