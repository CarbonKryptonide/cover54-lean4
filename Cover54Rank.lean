import Cover54Saturation
import CoveringDesigns.BoundaryRank.IndexedCounting
import CoveringDesigns.BoundaryRank.SupportDimension
import CoveringDesigns.AffineCapacity.Boundary
import Mathlib.Tactic

namespace Cover54

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank CoveringDesigns.SupportDimension

abbrev Pt := Fin 54
abbrev Blocks := Fin 13 → Finset Pt

def TripleCover (B : ι → Finset Pt) : Prop :=
  ∀ a b c : Pt, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i

theorem covers_finsets (B : ι → Finset Pt) (h : TripleCover B) :
    ∀ U : Finset Pt, U.card = 3 → ∃ i, U ⊆ B i := by
  intro U hu
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hu
  obtain ⟨i,hi⟩ := h a b c
  exact ⟨i, by simpa only [insert_subset_iff,singleton_subset_iff] using hi⟩

private theorem counts_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B)
    (p : Finset Pt → Prop) [DecidablePred p] :
    (univ.filter fun i => p (B i)).card = ((univ.image B).filter p).card := by
  classical
  rw [← card_image_of_injective _ hB]
  congr 1
  ext A
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩

theorem degree_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B) (x : Pt) :
    indexedDegree B x = degree (univ.image B) x :=
  counts_image B hB (x ∈ ·)

theorem pair_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B) (x y : Pt) :
    indexedSubsetDegree B {x,y} = degree (star (univ.image B) x) y := by
  unfold indexedSubsetDegree
  rw [counts_image B hB]
  simp only [degree, CoveringDesigns.star, filter_filter]
  congr 1
  ext A
  simp only [mem_filter,insert_subset_iff,singleton_subset_iff,and_comm]

theorem boundary_value : (6 : ℝ) * ((28 : ℕ) - 1) -
    3 * ((Fintype.card Pt : ℝ) - 1) = 6 - 3 := by norm_num

private theorem block_count_eq_twelve (b : ℕ)
    (hmin : 324 ≤ 28 * b) (hmax : b ≤ 12) : b = 12 := by omega

private theorem small_rank_contra (l e p r : ℕ) (hl : 336 + l = 378 + e)
    (hbudget : l + p ≤ 2 * r) (hr : r ≤ 12) : False := by omega

private theorem block_count_le_twelve (b : ℕ)
    (hle : b ≤ 13) (hne : b ≠ 13) : b ≤ 12 := by omega

private theorem fibre_size_bound (g : ℕ)
    (h : 162 + 7 * g ≤ 196 + 3 * g) : g ≤ 8 := by omega

theorem small_family_impossible (C : Family Pt) (hC : IsCover C 28 3) (hCcard : C.card ≤ 12) :
    False := by
  classical
  let B : ↥C → Finset Pt := Subtype.val
  have hfam : univ.image B = C := by
    ext A
    simp [B]
  have hb : Fintype.card ↥C = C.card := Fintype.card_coe C
  have hsz (i) : (B i).card = 28 := hC.1 _ i.property
  have hde (x : Pt) : 6 ≤ indexedDegree B x := by
    rw [degree_image B Subtype.val_injective, hfam]
    exact CoveringDesigns.TwoKMinusTwo.degree_ge_six (by decide) (by decide) hC x
  have hp (x y : Pt) (hxy : x ≠ y) : 3 ≤ indexedSubsetDegree B {x,y} := by
    rw [pair_image B Subtype.val_injective, hfam]
    exact covering_pair_floor hC (hCcard.trans (by decide)) hxy
  have hs := Finset.sum_le_sum (s := (univ : Finset Pt)) (fun x _ => hde x)
  rw [BoundaryIncidence.degree_sum B hsz] at hs
  norm_num at hs
  have hbc : Fintype.card ↥C ≤ 12 := by simpa only [hb] using hCcard
  have hs' : 324 ≤ 28 * Fintype.card ↥C := by simpa only [hb] using hs
  have he : Fintype.card ↥C = 12 := block_count_eq_twelve _ hs' hbc
  have hcenter : (6 : ℝ)^2 ≤ (Fintype.card ↥C : ℝ) * 3 := by rw [he]; norm_num
  have hpos : 0 < Fintype.card ↥C := by rw [he]; decide
  obtain ⟨_,_,_,hbudget⟩ := completion B hpos (by decide : 3 < 6) hsz hp boundary_value hcenter
  have hcount := degree_balance B hsz hde
  have hr := (incidence B 6).rank_le_card_width
  rw [he] at hcount hr
  norm_num at hcount
  exact small_rank_contra _ _ _ _ hcount hbudget hr

structure CoverData (B : Blocks) : Prop where
  size : ∀ i, (B i).card = 28
  covers : ∀ U : Finset Pt, U.card = 3 → ∃ i, U ⊆ B i
  inj : Function.Injective B
  degree : ∀ x, 6 ≤ indexedDegree B x
  pair : ∀ x y, x ≠ y → 3 ≤ indexedSubsetDegree B {x,y}

theorem cover_data (B : Blocks) (hsz : ∀ i, (B i).card = 28) (hc : TripleCover B) :
    CoverData B := by
  classical
  let C : Family Pt := univ.image B
  have hc' := covers_finsets B hc
  have hC : IsCover C 28 3 := by
    constructor
    · intro A hA
      obtain ⟨i,_,rfl⟩ := mem_image.mp hA
      exact hsz i
    · intro U hU
      obtain ⟨i,hi⟩ := hc' U hU
      exact ⟨B i, mem_image_of_mem _ (mem_univ _), hi⟩
  have hcard : C.card ≤ 13 := by simpa [C] using card_image_le (s := (univ : Finset (Fin 13))) (f := B)
  have h13 : C.card = 13 := by
    by_contra hne
    exact small_family_impossible C hC (block_count_le_twelve _ hcard hne)
  have hinj : Function.Injective B := by
    have he : (univ.image B).card = (univ : Finset (Fin 13)).card := by simpa [C] using h13
    have hi := (card_image_iff.mp he)
    exact fun x y hxy => hi (mem_univ x) (mem_univ y) hxy
  refine ⟨hsz,hc',hinj,?_,?_⟩
  · intro x
    rw [degree_image B hinj]
    exact CoveringDesigns.TwoKMinusTwo.degree_ge_six (by decide) (by decide) hC x
  · intro x y hxy
    rw [pair_image B hinj]
    exact covering_pair_floor hC hcard hxy

noncomputable def corank (B : Blocks) : ℕ := 13 - (incidence B 6).rank

abbrev regular (B : Blocks) := regularPoints B 6 3

theorem regular_mem_high (B : Blocks) : regular B ⊆ highPoints B 6 :=
  fun _ hy => (mem_filter.mp hy).1

theorem regular_fibre_le (B : Blocks) (h : CoverData B)
    (r : Fin 13 → ℝ) (hr : r ∈ (regular B).image (row B)) :
    ((regular B).filter (fun x => row B x = r)).card ≤ 8 := by
  classical
  have hc := indexed_clone_capacity B
    ((regular B).filter (fun x => row B x = r)) h.size
    (by
      obtain ⟨x,hx,he⟩ := mem_image.mp hr
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
    (fun x hx => regular_degree B 6 3 (mem_filter.mp hx).1)
    (by
      intro x hx y hy i
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [← row_eq_one_iff B x i, ← row_eq_one_iff B y i, he])
    h.pair
  norm_num at hc
  exact fibre_size_bound _ hc

theorem regular_bound_from_fibres (B : Blocks) (h : CoverData B) :
    (regular B).card ≤ ((regular B).image (row B)).card * 8 := by
  classical
  have hp := card_eq_sum_card_image (row B) (regular B)
  have hs := sum_le_sum (regular_fibre_le B h)
  simpa only [← hp, sum_const, Nat.nsmul_eq_mul] using hs

theorem regular_dimension (B : Blocks) (h : CoverData B) :
    dimension (row B '' (regular B : Set Pt)) ≤ corank B - 1 := by
  obtain ⟨ht,h1,_,_⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  have hd := family_dimension_le (centered (incidence B 6) 6)
    (by decide) h1 (regular B) (row B) _
    (7 : ℝ) (fun _ hy => regular_centered_image B 6 3 hy) (fun y hy => by
      rw [row_sum, regular_degree B 6 3 hy]
      norm_num)
  norm_num at ht
  simpa only [ht, Fintype.card_fin, corank] using hd

theorem regular_card_lt_high_of_pos (B : Blocks)
    (hp : 0 < positiveCount B 6 3) :
    (regular B).card < (highPoints B 6).card := by
  classical
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨regular_mem_high B, ?_⟩
  intro he
  unfold positiveCount at hp
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hd := (mem_filter.mp hx).2
  have hz : deficit B 6 3 x = 0 := by
    unfold deficit
    apply sum_eq_zero
    intro y hy
    have hyreg : y ∈ regular B := he.symm ▸ hy
    have hxy := (mem_filter.mp hyreg).2.2 x
    simp [excess, hxy]
  exact (Nat.ne_of_gt hd) hz

theorem regular_card_lt_high_of_eta (B : Blocks) (he : 0 < eta B 6) :
    (regular B).card < (highPoints B 6).card := by
  classical
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨regular_mem_high B, ?_⟩
  intro hEq
  have hz : eta B 6 = 0 := by
    unfold eta
    apply sum_eq_zero
    intro y hy
    have hyreg : y ∈ regular B := hEq.symm ▸ hy
    simp [regular_degree B 6 3 hyreg]
  exact (Nat.ne_of_gt he) hz

/-- Exact numerical alternatives at corank three. -/
def CorankThreeCases (e p f : ℕ) : Prop :=
  (e = 0 ∧ p = 4 ∧ f = 28) ∨
  (e = 0 ∧ p = 5 ∧ 25 ≤ f ∧ f ≤ 28) ∨
  (e = 0 ∧ p = 6 ∧ 22 ≤ f ∧ f ≤ 28) ∨
  (e = 1 ∧ p = 4 ∧ 26 ≤ f ∧ f ≤ 28) ∨
  (e = 1 ∧ p = 5 ∧ 23 ≤ f ∧ f ≤ 28) ∨
  (e = 2 ∧ p = 3 ∧ 27 ≤ f ∧ f ≤ 28) ∨
  (e = 2 ∧ p = 4 ∧ 24 ≤ f ∧ f ≤ 28) ∨
  (e = 3 ∧ p = 2 ∧ f = 28) ∨
  (e = 3 ∧ p = 3 ∧ 25 ≤ f ∧ f ≤ 28) ∨
  (e = 4 ∧ p = 2 ∧ 26 ≤ f ∧ f ≤ 28) ∨
  (e = 5 ∧ p = 1 ∧ 27 ≤ f ∧ f ≤ 28) ∨
  (e = 6 ∧ p = 0 ∧ f = 28)

/-- Exact numerical alternatives at corank four. -/
def CorankFourCases (e p f : ℕ) : Prop :=
  (e = 0 ∧ p = 3 ∧ 31 ≤ f ∧ f ≤ 32) ∨
  (e = 0 ∧ p = 4 ∧ 28 ≤ f ∧ f ≤ 32) ∨
  (e = 1 ∧ p = 2 ∧ f = 32) ∨
  (e = 1 ∧ p = 3 ∧ 29 ≤ f ∧ f ≤ 32) ∨
  (e = 2 ∧ p = 2 ∧ 30 ≤ f ∧ f ≤ 32) ∨
  (e = 3 ∧ p = 1 ∧ 31 ≤ f ∧ f ≤ 32) ∨
  (e = 4 ∧ p = 0 ∧ f = 32)

/-- Exact numerical alternatives at corank five, with nonempty exceptions charged. -/
def CorankFiveCases (e p f : ℕ) : Prop :=
  (e = 0 ∧ p = 0 ∧ f = 40) ∨
  (e = 0 ∧ p = 1 ∧ 37 ≤ f ∧ f ≤ 39) ∨
  (e = 0 ∧ p = 2 ∧ 34 ≤ f ∧ f ≤ 39) ∨
  (e = 1 ∧ p = 0 ∧ f = 38) ∨
  (e = 1 ∧ p = 1 ∧ 35 ≤ f ∧ f ≤ 38) ∨
  (e = 2 ∧ p = 0 ∧ 36 ≤ f ∧ f ≤ 37)

private theorem corank_three_numbers (e p f : ℕ) (hb : p + e ≤ 6)
    (hl : 40 ≤ f + 2*e + 3*p) (hf : f ≤ 28) : CorankThreeCases e p f := by
  have he : e ≤ 6 := by omega
  have hp : p ≤ 6 := by omega
  unfold CorankThreeCases
  interval_cases e <;> interval_cases p <;> norm_num at * <;> omega

private theorem corank_four_numbers (e p f : ℕ) (hb : p + e ≤ 4)
    (hl : 40 ≤ f + 2*e + 3*p) (hf : f ≤ 32) : CorankFourCases e p f := by
  have he : e ≤ 4 := by omega
  unfold CorankFourCases
  interval_cases e <;> omega

private theorem corank_five_numbers (e p f : ℕ) (hb : p + e ≤ 2)
    (hl : 40 ≤ f + 2*e + 3*p) (hf : f + e ≤ 40)
    (hm : 0 < e + p → f + e ≤ 39) : CorankFiveCases e p f := by
  have he : e ≤ 2 := by omega
  unfold CorankFiveCases
  by_cases hpos : 0 < e + p
  · have hc := hm hpos
    interval_cases e <;> omega
  · omega

private theorem split_rank_numbers (u e p f : ℕ)
    (hu : 1 ≤ u) (hb : p + 2*u + e ≤ 12) (hl : 40 ≤ f + 2*e + 3*p)
    (hf : f + e ≤ 40) (hm : 0 < e+p → f + e ≤ 39)
    (hf1 : u = 1 → f ≤ 8) (hf2 : u = 2 → f ≤ 16)
    (hf3 : u = 3 → f ≤ 28) (hf4 : u = 4 → f ≤ 32) :
    (u = 2 ∧ e = 0 ∧ p = 8 ∧ f = 16) ∨
    (u = 3 ∧ CorankThreeCases e p f) ∨
    (u = 4 ∧ CorankFourCases e p f) ∨
    (u = 5 ∧ CorankFiveCases e p f) ∨
    (u = 6 ∧ e = 0 ∧ p = 0 ∧ f = 40) := by
  rcases (show u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 by omega)
    with hu1 | hu2 | hu3 | hu4 | hu5 | hu6
  · have hsmall := hf1 hu1
    omega
  · have hsmall := hf2 hu2
    exact Or.inl ⟨hu2, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨hu3, corank_three_numbers e p f (by omega) hl (hf3 hu3)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hu4, corank_four_numbers e p f (by omega) hl (hf4 hu4)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu5, corank_five_numbers e p f (by omega) hl hf hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu6, by omega, by omega, by omega⟩)))

private theorem rank_budgets (r l h e p f : ℕ)
    (hl : 364 + l = 378 + e) (hh : h + l = 54) (hbudget : l + p ≤ 2*r)
    (hr : r ≤ 13) (hcharge : h ≤ f + e + 3*p) (hsub : f ≤ h) :
    (p + 2*(13-r) + e ≤ 12) ∧ (40 ≤ f + 2*e + 3*p) ∧ (f + e ≤ 40) := by omega

private theorem positive_summand (e p : ℕ) (he : 0 < e+p) : 0 < e ∨ 0 < p := by omega

private theorem missing_regular (l h e f : ℕ)
    (hl : 364 + l = 378 + e) (hh : h + l = 54) (hf : f < h) :
    f + e ≤ 39 := by omega

/-- Reduction to the exact rank budget and affine-capacity cases. -/
theorem regular_case_split (B : Blocks) (h : CoverData B) :
    let u := corank B
    let e := eta B 6
    let p := positiveCount B 6 3
    let f := (regular B).card
    (u = 2 ∧ e = 0 ∧ p = 8 ∧ f = 16) ∨
    (u = 3 ∧ CorankThreeCases e p f) ∨
    (u = 4 ∧ CorankFourCases e p f) ∨
    (u = 5 ∧ CorankFiveCases e p f) ∨
    (u = 6 ∧ e = 0 ∧ p = 0 ∧ f = 40) := by
  classical
  dsimp only
  obtain ⟨ht,h1,hu,hb⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  have hdeg := degree_balance B h.size h.degree
  have hr := (incidence B 6).rank_le_card_width
  have hreg := regular_count B (by decide : 3 < 6) h.size h.degree h.pair boundary_value
  have hhigh : (highPoints B 6).card + (lowPoints B 6).card = 54 := by
    rw [highPoints, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  have hsub := card_le_card (regular_mem_high B)
  have hd := regular_dimension B h
  have hsv := binary_support_card_le (centered (incidence B 6) 6) (by decide)
    h1 (regular B) (row B) (fun x _ i => row_binary B x i) _ (7 : ℝ)
    (fun _ hy => regular_centered_image B 6 3 hy) (fun y hy => by
      rw [row_sum, regular_degree B 6 3 hy]
      norm_num)
  norm_num at ht
  simp only [ht, Fintype.card_fin] at hsv
  change ((regular B).image (row B)).card ≤ 2 ^ (corank B - 1) at hsv
  have hf := regular_bound_from_fibres B h
  norm_num at hdeg hreg hr hu
  change (highPoints B 6).card ≤ (regular B).card + eta B 6 + 3 * positiveCount B 6 3 at hreg
  change 1 ≤ corank B at hu
  obtain ⟨hbudget, hlo, hhi⟩ := rank_budgets _ _ _ _ _ _ hdeg hhigh hb hr hreg hsub
  apply split_rank_numbers _ _ _ _ hu hbudget hlo hhi
  · intro hpos
    have hf' := (positive_summand _ _ hpos).elim (regular_card_lt_high_of_eta B)
      (regular_card_lt_high_of_pos B)
    exact missing_regular _ _ _ _ hdeg hhigh hf'
  · intro hu1
    have hc := hsv
    rw [hu1] at hc
    norm_num at hc
    exact hf.trans (Nat.mul_le_mul_right 8 hc)
  · intro hu2
    have hc := hsv
    rw [hu2] at hc
    norm_num at hc
    exact hf.trans (Nat.mul_le_mul_right 8 hc)
  · intro hu3
    have hd' : dimension (row B '' (regular B : Set Pt)) < 3 := by
      rw [hu3] at hd
      exact Nat.lt_succ_of_le hd
    exact card_le_of_dimension_lt B (regular B) (by decide : 1 ≤ 3) (by decide)
      h.covers (fun i => (h.size i).le) hd'
  · intro hu4
    rw [hu4] at hd
    have hle := card_le_max_of_fibres B (regular B) (by decide : 1 ≤ 3) (by decide)
      h.covers (fun i => (h.size i).le) hd (regular_fibre_le B h)
    norm_num at hle
    exact hle

end Cover54
