import Cover54Rank
import Mathlib.Tactic

namespace Cover54

open Finset Matrix Module
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank

abbrev LowSix (B : Blocks) := Low B 6
abbrev lowRow (B : Blocks) (x : LowSix B) : Fin 13 → ℝ := row B x.val

private theorem low_card_arithmetic (l e : ℕ) (h : 364 + l = 378 + e) : l = 14 + e := by
  omega

theorem low_card (B : Blocks) (h : CoverData B) :
    (lowPoints B 6).card = 14 + eta B 6 := by
  have hd := degree_balance B h.size h.degree
  norm_num at hd
  exact low_card_arithmetic _ _ hd

private theorem high_card_arithmetic (a e : ℕ) (h : a + (14 + e) = 54) : a + e = 40 := by
  omega

theorem high_card_add_excess (B : Blocks) (h : CoverData B) :
    (highPoints B 6).card + eta B 6 = 40 := by
  have hpart : (highPoints B 6).card + (lowPoints B 6).card = 54 := by
    rw [highPoints, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  rw [low_card B h] at hpart
  exact high_card_arithmetic _ _ hpart

private theorem degree_of_sub_zero (d : ℕ) (h : 7 ≤ d) (hzero : d - 7 = 0) : d = 7 := by
  omega

private theorem pair_of_sub_zero (d : ℕ) (h : 3 ≤ d) (hzero : d - 3 = 0) : d = 3 := by
  omega

private theorem deficit_charge_arithmetic (a f e b d : ℕ)
    (ha : a + e = 40) (hb : f + b = a) (hd : b ≤ e + d) :
    40 ≤ f + 2 * e + d := by omega

theorem deficit_charge (B : Blocks) (h : CoverData B) :
    40 ≤ (regular B).card + 2 * eta B 6 + ∑ l, deficit B 6 3 l := by
  classical
  let H := highPoints B 6
  let good (y : Pt) := indexedDegree B y - 7 = 0 ∧
    ∀ l : LowSix B, excess B 3 l.val y = 0
  have hg : H.filter good = regular B := by
    ext y
    simp only [H, mem_filter, regularPoints]
    constructor <;> intro hy
    · have hdy := high_degree B 6 h.degree hy.1
      refine ⟨hy.1, degree_of_sub_zero _ hdy hy.2.1, ?_⟩
      intro l
      have hn := low_ne_high B 6 l hy.1
      have he := hy.2.2 l
      simp only [excess, if_neg hn] at he
      exact pair_of_sub_zero _ (h.pair _ _ hn) he
    · refine ⟨hy.1, ?_, ?_⟩
      · rw [hy.2.1]
      · intro l
        have hn := low_ne_high B 6 l hy.1
        simp [excess, hn, hy.2.2 l]
  have hbad := DeficitCharging.bad_card_le H (univ : Finset (LowSix B))
    (fun y => indexedDegree B y - 7) (fun l y => excess B 3 l.val y)
  simp only [mem_univ, true_implies] at hbad
  change (H.filter (fun y => ¬ good y)).card ≤ eta B 6 + ∑ l, deficit B 6 3 l at hbad
  have hpart := filter_card_add_filter_neg_card_eq_card (s := H) (p := good)
  rw [hg] at hpart
  exact deficit_charge_arithmetic _ _ _ _ _ (high_card_add_excess B h) hpart hbad

private theorem deficit_bound_arithmetic (d : ℕ) (h : d ≤ 3) :
    d ≤ (if 0 < d then 3 else 0) := by split_ifs <;> omega

private theorem deficit_strict_arithmetic (d : ℕ) (h : d ≤ 3) (hz : d ≠ 0) (ht : d ≠ 3) :
    d < (if 0 < d then 3 else 0) := by split_ifs <;> omega

private def deficitBudget (B : Blocks) (l : LowSix B) :=
  if 0 < deficit B 6 3 l then 3 else 0

private theorem deficitBudget_sum (B : Blocks) :
    (∑ l, deficitBudget B l) = 3 * positiveCount B 6 3 := by
  classical
  simp [deficitBudget, positiveCount, ← sum_filter, Nat.mul_comm]

theorem deficit_cap (B : Blocks) (h : CoverData B) (l : LowSix B) :
    deficit B 6 3 l ≤ 3 :=
  deficit_le B (by decide : 3 < 6) h.size h.pair boundary_value l

theorem deficit_sum_le (B : Blocks) (h : CoverData B) :
    (∑ l, deficit B 6 3 l) ≤ 3 * positiveCount B 6 3 := by
  rw [← deficitBudget_sum B]
  exact sum_le_sum fun l _ => deficit_bound_arithmetic _ (deficit_cap B h l)

private theorem deficit_tight_arithmetic (f e d p : ℕ) (hc : 40 ≤ f + 2*e + d)
    (hcharge : f + 2*e + 3*p = 40) (hs : d < 3*p) : False := by omega

theorem deficit_tight_of_charge (B : Blocks) (h : CoverData B)
    (hcharge : (regular B).card + 2 * eta B 6 + 3 * positiveCount B 6 3 = 40)
    (x : LowSix B) : deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3 := by
  classical
  by_contra hno
  have hsum : (∑ l, deficit B 6 3 l) < ∑ l, deficitBudget B l :=
    sum_lt_sum (fun l _ => deficit_bound_arithmetic _ (deficit_cap B h l))
      ⟨x, mem_univ x, deficit_strict_arithmetic _ (deficit_cap B h x)
        (fun he => hno (Or.inl he)) (fun he => hno (Or.inr he))⟩
  rw [deficitBudget_sum] at hsum
  exact deficit_tight_arithmetic _ _ _ _ (deficit_charge B h) hcharge hsum

private theorem low_eq_of_pair_eq_six (B : Blocks) (x y : LowSix B)
    (hxy : indexedSubsetDegree B {x.val,y.val} = 6) : lowRow B x = lowRow B y := by
  have hformula (i : Fin 13) :
      (lowRow B x i - lowRow B y i)^2 =
        lowRow B x i + lowRow B y i - 2 * (lowRow B x i * lowRow B y i) := by
    rcases row_binary B x.val i with hx | hx <;>
      rcases row_binary B y.val i with hy | hy <;> norm_num [lowRow,hx,hy]
  have hzero : (∑ i, (lowRow B x i - lowRow B y i)^2) = 0 := by
    simp_rw [hformula]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    change (∑ i, row B x.val i) + (∑ i, row B y.val i) -
      2 * (∑ i, row B x.val i * row B y.val i) = 0
    rw [row_sum,row_sum,row_dot,low_degree,low_degree,hxy]
    norm_num
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset (Fin 13))) =>
    sq_nonneg (lowRow B x j - lowRow B y j))).mp hzero i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private theorem low_pair_eq_six_of_row_eq (B : Blocks) (x y : LowSix B)
    (hxy : lowRow B x = lowRow B y) : indexedSubsetDegree B {x.val,y.val} = 6 := by
  have hd := row_dot B x.val y.val
  change (∑ i, lowRow B x i * lowRow B y i) = _ at hd
  rw [hxy] at hd
  have hsq (i : Fin 13) : lowRow B y i * lowRow B y i = lowRow B y i := by
    rcases row_binary B y.val i with hy | hy <;> simp [lowRow,hy]
  simp_rw [hsq] at hd
  change (∑ i, row B y.val i) = _ at hd
  rw [row_sum,low_degree] at hd
  exact Nat.cast_injective hd.symm

private theorem nullity_eq_arithmetic (r n l z p : ℕ)
    (hr : r + n = l) (hz : z + p = l) (ht : l + p = 2*r) : 2*n = z := by omega

private theorem pair_three_of_real_excess_zero (m : ℕ) (h : 3 ≤ m)
    (he : ((m - 3 : ℕ) : ℝ) = 0) : m = 3 := by
  have hn : m - 3 = 0 := by exact_mod_cast he
  omega

private theorem pair_six_of_real_excess_three (m : ℕ) (h : 3 ≤ m)
    (he : ((m - 3 : ℕ) : ℝ) = 3) : m = 6 := by
  have hn : m - 3 = 3 := by exact_mod_cast he
  omega

/-- The exact natural edge budget at a low point. -/
theorem low_weight_balance (B : Blocks) (h : CoverData B) (x : LowSix B) :
    (∑ y : LowSix B, excess B 3 x.val y.val) + deficit B 6 3 x = 3 := by
  have hr := balance B h.size h.pair boundary_value x
  have ht : (((∑ y : LowSix B, excess B 3 x.val y.val) + deficit B 6 3 x : ℕ) : ℝ) =
      ((3 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_sum, excessMatrix, Nat.cast_ofNat,
      show (6 : ℝ) - 3 = 3 by norm_num] using hr
  exact Nat.cast_injective ht

theorem low_nullity_add_rank (B : Blocks) (h : CoverData B) :
    (incidence B 6).rank +
      finrank ℝ (LinearMap.ker
        (Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + excessMatrix B 6 3).mulVecLin) =
      (lowPoints B 6).card := by
  classical
  let E := excessMatrix B 6 3
  let δ : LowSix B → ℝ := fun x => deficit B 6 3 x
  let A := Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + E
  let K := LinearMap.ker A.mulVecLin
  have hsym (x y : LowSix B) : E x y = E y x := by
    simp [E,excessMatrix,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hnn (x y : LowSix B) : 0 ≤ E x y := Nat.cast_nonneg _
  have hδ (x : LowSix B) : 0 ≤ δ x := Nat.cast_nonneg _
  have hbal (x : LowSix B) : (∑ y, E x y) + δ x = 3 := by
    have hb := balance B h.size h.pair boundary_value x
    norm_num at hb
    exact hb
  have hK : LinearMap.ker ((incidence B 6) * (incidence B 6)ᵀ).mulVecLin = K := by
    rw [gram B h.pair]
    norm_num only [Nat.cast_ofNat, show (6 : ℝ) - 3 = 3 by norm_num]
    change LinearMap.ker (A + Matrix.of (fun _ _ => (3 : ℝ))).mulVecLin = K
    exact ker_add_constant_eq 3 3 E δ (by norm_num) (by norm_num) hsym hnn hδ hbal
  have hr := LinearMap.finrank_range_add_finrank_ker ((incidence B 6) * (incidence B 6)ᵀ).mulVecLin
  rw [hK] at hr
  have ht : ((incidence B 6) * (incidence B 6)ᵀ).rank + finrank ℝ K =
      Fintype.card (LowSix B) := by simpa [Matrix.rank] using hr
  simpa only [Matrix.rank_self_mul_transpose, Fintype.card_coe] using ht

/-- A zero-deficit point has a unique twin at tight rank, and has pair
multiplicity three with every low point other than itself and its twin. -/
theorem tight_low_twins (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank) :
    ∀ x : LowSix B, deficit B 6 3 x = 0 →
      ∃ y : LowSix B, y ≠ x ∧ lowRow B y = lowRow B x ∧
        (∀ z : LowSix B, lowRow B z = lowRow B x → z = x ∨ z = y) ∧
        ∀ z : LowSix B, z ≠ x → z ≠ y → indexedSubsetDegree B {x.val,z.val} = 3 := by
  classical
  let E := excessMatrix B 6 3
  let δ : LowSix B → ℝ := fun x => deficit B 6 3 x
  let A := Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + E
  let K := LinearMap.ker A.mulVecLin
  have hsym (x y : LowSix B) : E x y = E y x := by
    simp [E,excessMatrix,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hnn (x y : LowSix B) : 0 ≤ E x y := Nat.cast_nonneg _
  have hdiag (x : LowSix B) : E x x = 0 := by simp [E,excessMatrix,excess]
  have hδ (x : LowSix B) : 0 ≤ δ x := Nat.cast_nonneg _
  have hbal (x : LowSix B) : (∑ y, E x y) + δ x = 3 := by
    have hb := balance B h.size h.pair boundary_value x
    norm_num at hb
    exact hb
  have hdim : (incidence B 6).rank + finrank ℝ K = (lowPoints B 6).card :=
    low_nullity_add_rank B h
  have hzeroCard : (univ.filter fun x : LowSix B => δ x = 0).card +
      positiveCount B 6 3 = (lowPoints B 6).card := by
    have he := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (LowSix B)))
      (p := fun x => δ x = 0)
    simpa [δ,positiveCount,Nat.pos_iff_ne_zero] using he
  have hnull := nullity_with_equality 3 E δ (by norm_num) hsym hnn hdiag hδ hbal
  have heq : 2 * finrank ℝ K = (univ.filter fun x : LowSix B => δ x = 0).card :=
    nullity_eq_arithmetic _ _ _ _ _ hdim hzeroCard hrank
  have htop := hnull.2 heq
  have hpairEq (x y : LowSix B) (hne : x ≠ y) (he : E x y = 0) :
      indexedSubsetDegree B {x.val,y.val} = 3 := by
    have hne' : x.val ≠ y.val := fun he' => hne (Subtype.ext he')
    have hl := h.pair _ _ hne'
    exact pair_three_of_real_excess_zero _ hl (by simpa [E,excessMatrix,excess,hne'] using he)
  have hEpos (x y : LowSix B) (hne : x ≠ y) (he : E x y = 3) :
      lowRow B x = lowRow B y := by
    have hne' : x.val ≠ y.val := fun he' => hne (Subtype.ext he')
    have hl := h.pair _ _ hne'
    have he' : ((indexedSubsetDegree B {x.val,y.val} - 3 : ℕ) : ℝ) = 3 := by
      simpa [E,excessMatrix,excess,hne'] using he
    exact low_eq_of_pair_eq_six B x y (pair_six_of_real_excess_three _ hl he')
  have hzero (x : LowSix B) (hx : δ x = 0) :
      ∃ y : LowSix B, y ≠ x ∧ E x y = 3 ∧ ∀ z : LowSix B, z ≠ y → E x z = 0 := by
    obtain ⟨y,hy,hu⟩ := htop x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    change 0 < E x y at hy
    have hone (z : LowSix B) (hz : z ≠ y) : E x z = 0 :=
      le_antisymm (le_of_not_gt fun hpos => hz (hu z hpos)) (hnn _ _)
    have hs : (∑ z, E x z) = E x y := by
      apply sum_eq_single y
      · intro z _ hz
        exact hone z hz
      · simp
    refine ⟨y,?_,?_,hone⟩
    · intro he
      subst y
      rw [hdiag] at hy
      exact (lt_irrefl _) hy
    · have hsum := hbal x
      rw [hs,hx,add_zero] at hsum
      exact hsum
  intro x h0
  obtain ⟨y,hy,hE,hother⟩ := hzero x (by simp [δ,h0])
  refine ⟨y,hy,(hEpos x y hy.symm hE).symm,?_,?_⟩
  · intro z hz
    by_cases he : z = x
    · exact Or.inl he
    apply Or.inr
    by_contra hzy
    have hm := hpairEq x z (fun e => he e.symm) (hother z hzy)
    have hn := low_pair_eq_six_of_row_eq B x z hz.symm
    exact (by decide : (3 : ℕ) ≠ 6) (hm.symm.trans hn)
  · intro z hzx hzy
    exact hpairEq x z hzx.symm (hother z hzy)

noncomputable def lowSupports (B : Blocks) : Finset (Fin 13 → ℝ) :=
  univ.image (lowRow B)

theorem low_supports_rank (B : Blocks) : (incidence B 6).rank ≤ (lowSupports B).card := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  have he : Set.range (incidence B 6) = (lowSupports B : Set (Fin 13 → ℝ)) := by
    ext r
    simp [incidence,lowSupports,lowRow]
  change finrank ℝ (Submodule.span ℝ (Set.range (incidence B 6))) ≤ (lowSupports B).card
  rw [he]
  exact finrank_span_finset_le_card (R := ℝ) (lowSupports B)

private theorem tight_rank_arithmetic (r u e p : ℕ) (hr : r ≤ 13) (hu : 13-r = u)
    (hn : 14 + e + p = 2*(13-u)) : 14 + e + p = 2*r := by omega

theorem tight_rank_eq (B : Blocks) (h : CoverData B) {u : ℕ}
    (hu : corank B = u)
    (hn : 14 + eta B 6 + positiveCount B 6 3 = 2 * (13 - u)) :
    (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank := by
  rw [low_card B h]
  exact tight_rank_arithmetic _ _ _ _ (incidence B 6).rank_le_card_width hu hn

theorem low_fibre_card (B : Blocks) (x : LowSix B)
    (ht :
      ∀ x : LowSix B, deficit B 6 3 x = 0 →
        ∃ y : LowSix B, y ≠ x ∧ lowRow B y = lowRow B x ∧
          ∀ z : LowSix B, lowRow B z = lowRow B x → z = x ∨ z = y)
    (h : CoverData B) :
    ((univ : Finset (LowSix B)).filter (fun z => lowRow B z = lowRow B x)).card =
      if deficit B 6 3 x = 0 then 2 else 1 := by
  classical
  by_cases h0 : deficit B 6 3 x = 0
  · rw [if_pos h0]
    obtain ⟨y,hy,hyrow,honly⟩ := ht x h0
    have hfib : ((univ : Finset (LowSix B)).filter fun z => lowRow B z = lowRow B x) = {x,y} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · exact honly z
      · rintro (rfl | rfl)
        · rfl
        · exact hyrow
    rw [hfib, card_pair hy.symm]
  · rw [if_neg h0]
    have hfib : ((univ : Finset (LowSix B)).filter fun z => lowRow B z = lowRow B x) = {x} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      refine ⟨fun he => ?_, fun e => congrArg (lowRow B) e⟩
      by_contra hne
      have hxz : x.val ≠ z.val := fun e => hne (Subtype.ext e.symm)
      have hz := low_pair_eq_six_of_row_eq B x z he.symm
      have hb := balance B h.size h.pair boundary_value x
      have hs : excessMatrix B 6 3 x z ≤ ∑ y, excessMatrix B 6 3 x y :=
        single_le_sum (f := fun y => excessMatrix B 6 3 x y)
          (fun y _ => Nat.cast_nonneg (excess B 3 x.val y.val)) (mem_univ z)
      have he : excessMatrix B 6 3 x z = (3 : ℝ) := by
        norm_num [excessMatrix, excess, hxz, hz]
      rw [he] at hs
      have hsum : (∑ y : LowSix B, excessMatrix B 6 3 x y) + (deficit B 6 3 x : ℝ) = 3 := by
        norm_num at hb
        exact hb
      have hpos : 0 < (deficit B 6 3 x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      linarith only [hs, hsum, hpos]
    rw [hfib, card_singleton]


private theorem weighted_sum_twice {α : Type*} [LinearOrder α]
    (S : Finset α) (w : α → α → ℕ)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0) :
    (∑ i ∈ S, ∑ j ∈ S, w i j) =
      2 * (∑ i ∈ S, ∑ j ∈ S, if i < j then w i j else 0) := by
  have hsplit (i j : α) :
      w i j = (if i < j then w i j else 0) + (if j < i then w j i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [hdiag]
    · simp [h, not_lt_of_ge h.le, hsym i j]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ((if i < j then w i j else 0) +
        (if j < i then w j i else 0)) :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hsplit i j))
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [two_mul]
      congr 1
      exact sum_comm

private theorem slack_one_arithmetic (r k l z p : ℕ)
    (hr : r+k=l) (hz : z+p=l) (hs : l+p+1=2*r) :
    z = 2*k+1 := by omega

private theorem odd_weight_total_impossible (z k t : ℕ)
    (hz : z = 2*k+1) (ht : 3*z=2*t) : False := by omega

private theorem erase_two_impossible (z k : ℕ) (hz : z = 2*k+1)
    (hp : 1 < z) (h : 2*k ≤ (z-1)-1) : False := by omega

private theorem edge_sum_pos (e t : ℕ) (ht : t+e=3) (he : e=0) : 0<t := by omega

private theorem deficit_budget_slack (w d : ℕ)
    (h : w+d ≤ 3) (hz : d=0 → w=0) :
    w+d ≤ (if 0<d then 3 else 0) := by
  split_ifs with hp
  · exact h
  · simp [hz (by omega), show d=0 by omega]

/-- At a one-unit rank slack, one zero-deficit row sends its entire
weight to positive-deficit rows, using three units of their capacity. -/
theorem deficit_sum_le_of_slack_one (B : Blocks) (h : CoverData B)
    (hslack : (lowPoints B 6).card + positiveCount B 6 3 + 1 =
      2 * (incidence B 6).rank) :
    3 + ∑ x : LowSix B, deficit B 6 3 x ≤ 3 * positiveCount B 6 3 := by
  classical
  let d (x : LowSix B) := deficit B 6 3 x
  let w (x y : LowSix B) := excess B 3 x.val y.val
  let E := excessMatrix B 6 3
  let Z := (univ : Finset (LowSix B)).filter (fun x => d x = 0)
  let A := Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + E
  let K := LinearMap.ker A.mulVecLin
  have hbal (x : LowSix B) : (∑ y, w x y) + d x = 3 := low_weight_balance B h x
  have hrow (x : LowSix B) : (∑ y, E x y) + (d x : ℝ) = 3 := by
    have hb := balance B h.size h.pair boundary_value x
    norm_num at hb
    exact hb
  have hw_sym (x y : LowSix B) : w x y = w y x := by
    simp [w, excess, eq_comm, BoundaryIncidence.pair_comm B]
  have hw_diag (x : LowSix B) : w x x = 0 := by simp [w, excess]
  have hsym (x y : LowSix B) : E x y = E y x :=
    congrArg (fun n : ℕ => (n : ℝ)) (hw_sym x y)
  have hn (x y : LowSix B) : 0 ≤ E x y := Nat.cast_nonneg _
  have hδ (x : LowSix B) : 0 ≤ (d x : ℝ) := Nat.cast_nonneg _
  have hdiag (x : LowSix B) : E x x = 0 :=
    Nat.cast_eq_zero.mpr (hw_diag x)
  let G := supportGraph E hsym hdiag
  have hadj (x y : LowSix B) : G.Adj x y ↔ 0 < w x y :=
    Nat.cast_pos
  have hmem (x : LowSix B) : x ∈ Z ↔ d x = 0 := by simp [Z]
  have hcard : Z.card + positiveCount B 6 3 = (lowPoints B 6).card := by
    simpa [Z, d, positiveCount, Nat.pos_iff_ne_zero] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (LowSix B)))
        (p := fun x => d x = 0))
  have hzcard : Z.card = 2 * finrank ℝ K + 1 :=
    slack_one_arithmetic _ _ _ _ _ (low_nullity_add_rank B h) hcard hslack
  have hout : ∃ z ∈ Z, ∃ a ∉ Z, G.Adj z a := by
    by_contra hnone
    have hclosed (x : LowSix B) (hx : x ∈ Z) : ∑ y ∈ Z, w x y = 3 := by
      calc
        _ = ∑ y, w x y := by
          apply sum_subset (subset_univ _)
          intro y _ hy
          exact Nat.eq_zero_of_not_pos (fun hp => hnone ⟨x,hx,y,hy,(hadj x y).mpr hp⟩)
        _ = 3 := by simpa only [(hmem x).mp hx, add_zero] using hbal x
    have ht : (∑ i ∈ Z, ∑ j ∈ Z, w i j) = 3*Z.card := by
      rw [sum_congr rfl hclosed]
      simp [Nat.mul_comm]
    exact odd_weight_total_impossible _ _ _ hzcard (ht.symm.trans
      (weighted_sum_twice Z w hw_sym hw_diag))
  obtain ⟨z,hz,a,ha,hza⟩ := hout
  have hkernel (v : LowSix B → ℝ) (hv : v ∈ K) :=
    kernel_restrictions (fun _ => 3) (fun x => (d x : ℝ)) E hsym hn hδ hrow hv
  have hvanish (v : LowSix B → ℝ) (hv : v ∈ K) (x : LowSix B) (hx : x ∉ Z) :
      v x = 0 :=
    (hkernel v hv).1 x (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun he => hx ((hmem x).mpr he))))
  have hzvanish (v : LowSix B → ℝ) (hv : v ∈ K) : v z = 0 := by
    have he := (hkernel v hv).2 z a hza
    rw [hvanish v hv a ha, add_zero] at he
    exact he
  have hneigh (x : LowSix B) (hx : x ∈ Z) : ∃ y, G.Adj x y := by
    have hp := edge_sum_pos _ _ (hbal x) ((hmem x).mp hx)
    apply Classical.byContradiction
    intro hnone
    have hs : (∑ y, w x y) = 0 := sum_eq_zero fun y _ =>
      Nat.eq_zero_of_not_pos (fun hy => hnone ⟨y,(hadj x y).mpr hy⟩)
    rw [hs] at hp
    exact (Nat.lt_irrefl 0) hp
  have hzin (y : LowSix B) (hy : y ∈ Z) : w z y = 0 := by
    by_cases hneg : w z y = 0
    · exact hneg
    exfalso
    have hedge : G.Adj z y := (hadj z y).mpr (Nat.pos_of_ne_zero hneg)
    let Q := (Z.erase z).erase y
    have hsub : Q ⊆ Z := (erase_subset _ _).trans (erase_subset _ _)
    have hV (v : LowSix B → ℝ) (hv : v ∈ K) (x : LowSix B) (hx : x ∉ Q) :
        v x = 0 := by
      by_cases hxz : x = z
      · simpa only [hxz] using hzvanish v hv
      by_cases hxy : x = y
      · have he := (hkernel v hv).2 z y hedge
        rw [hzvanish v hv, zero_add] at he
        exact hxy.symm ▸ he
      exact hvanish v hv x (fun hm => hx (mem_erase.mpr ⟨hxy,mem_erase.mpr ⟨hxz,hm⟩⟩))
    have hbound := two_mul_finrank_le_card_of_component_constraints G Q K
      (fun x hx => hneigh x (hsub hx)) hV (fun v hv _ _ he => (hkernel v hv).2 _ _ he)
    have hym : y ∈ Z.erase z := mem_erase.mpr ⟨hedge.ne.symm,hy⟩
    have hQ : Q.card = (Z.card-1)-1 := by
      change ((Z.erase z).erase y).card = _
      exact (card_erase_of_mem hym).trans
        (congrArg (fun k : ℕ => k - 1) (card_erase_of_mem hz))
    rw [hQ] at hbound
    exact erase_two_impossible _ _ hzcard (one_lt_card.mpr ⟨z,hz,y,hy,hedge.ne⟩) hbound
  have htotal : ∑ y, w z y = 3 := by simpa only [(hmem z).mp hz, add_zero] using hbal z
  have hcap (y : LowSix B) : w z y + d y ≤ deficitBudget B y := by
    have hle : w z y ≤ ∑ x, w y x := by
      rw [hw_sym z y]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z)
    have hh := (Nat.add_le_add_right hle (d y)).trans_eq (hbal y)
    exact deficit_budget_slack _ _ hh (fun hzero => hzin y ((hmem y).mpr hzero))
  have hc := sum_le_sum (s := (univ : Finset (LowSix B))) (fun y _ => hcap y)
  rw [sum_add_distrib, htotal, deficitBudget_sum] at hc
  exact hc

/-- Distinct low representatives can spend their pair excess only at
positive deficits. Count each unordered pair once. -/
theorem low_representative_weight_bound (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank)
    {m : ℕ} (L : Fin m → LowSix B) (hL : Function.Injective (lowRow B ∘ L)) :
    2 * (∑ i, ∑ j, if i < j then excess B 3 (L i).val (L j).val else 0) +
      ∑ x : LowSix B, deficit B 6 3 x ≤ 3 * positiveCount B 6 3 := by
  classical
  let T := univ.image L
  let w (x y : LowSix B) := excess B 3 x.val y.val
  have hinj : Function.Injective L := fun _ _ e => hL (congrArg (lowRow B) e)
  have hsym (x y : LowSix B) : w x y = w y x := by
    simp [w, excess, eq_comm, BoundaryIncidence.pair_comm B]
  have hdiag (x : LowSix B) : w x x = 0 := by simp [w, excess]
  have htwins := tight_low_twins B h hrank
  have hz (x y : LowSix B) (hx : x ∈ T) (hy : y ∈ T) (hd : deficit B 6 3 x = 0) :
      w x y = 0 := by
    by_cases hxy : x = y
    · exact hxy ▸ hdiag x
    obtain ⟨z,hzx,hzr,_,hrest⟩ := htwins x hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hyz : L j ≠ z := by
      intro e
      have hr : (lowRow B ∘ L) j = (lowRow B ∘ L) i := (congrArg (lowRow B) e).trans hzr
      exact hxy (congrArg L (hL hr).symm)
    have hp := hrest (L j) (fun e => hxy e.symm) hyz
    simp [w, excess, hp]
  have hcap (x : LowSix B) :
      (if x ∈ T then ∑ y ∈ T, w x y else 0) + deficit B 6 3 x ≤ deficitBudget B x := by
    by_cases hx : x ∈ T
    · rw [if_pos hx]
      have hsum : (∑ y ∈ T, w x y) ≤ ∑ y, w x y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)
      exact deficit_budget_slack _ _ ((Nat.add_le_add_right hsum _).trans_eq
        (low_weight_balance B h x))
        (fun hd => sum_eq_zero (fun y hy => hz x y hx hy hd))
    · rw [if_neg hx, zero_add]
      exact deficit_bound_arithmetic _ (deficit_cap B h x)
  have hc := sum_le_sum (s := (univ : Finset (LowSix B))) (fun x _ => hcap x)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, deficitBudget_sum] at hc
  have ht : (∑ x ∈ T, ∑ y ∈ T, w x y) = ∑ i, ∑ j, w (L i) (L j) := by
    unfold T
    rw [sum_image hinj.injOn]
    exact sum_congr rfl (fun i _ => sum_image hinj.injOn)
  rw [ht, weighted_sum_twice (univ : Finset (Fin m)) (fun i j => w (L i) (L j))
    (fun i j => hsym (L i) (L j)) (fun i => hdiag (L i))] at hc
  exact hc



section SlackTwoComponents

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def componentVertices (G : SimpleGraph ι)
    (c : G.ConnectedComponent) : Finset ι := by
  classical
  exact univ.filter fun i => i ∈ c.supp

omit [DecidableEq ι] in
private theorem mem_componentVertices (G : SimpleGraph ι)
    (c : G.ConnectedComponent) (i : ι) :
    i ∈ componentVertices G c ↔ G.connectedComponentMk i = c := by
  classical
  simp [componentVertices, SimpleGraph.ConnectedComponent.mem_supp_iff]

private theorem component_vertices_sum (G : SimpleGraph ι)
    [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, (componentVertices G c).card) = Fintype.card ι := by
  classical
  let f : (Σ c : G.ConnectedComponent, ↥(componentVertices G c)) → ι :=
    fun x => x.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c, x⟩ ⟨d, y⟩ h
      change x.val = y.val at h
      have hc := (mem_componentVertices G c x.val).mp x.property
      have hd := (mem_componentVertices G d y.val).mp y.property
      have hcd : c = d := hc.symm.trans ((congrArg G.connectedComponentMk h).trans hd)
      subst d
      exact congrArg (Sigma.mk c) (Subtype.ext h)
    · intro x
      let c := G.connectedComponentMk x
      exact ⟨⟨c, ⟨x, (mem_componentVertices G c x).mpr rfl⟩⟩, rfl⟩
  simpa only [Fintype.card_sigma, Fintype.card_coe] using
    Fintype.card_congr (Equiv.ofBijective f hf)

omit [Fintype ι] [DecidableEq ι] in
private theorem slack_reachable_zero (G : SimpleGraph ι) (x : ι → ℝ)
    (he : ∀ i j, G.Adj i j → x i + x j = 0) {i j : ι}
    (h : G.Reachable i j) (hi : x i = 0) : x j = 0 := by
  obtain ⟨w⟩ := h
  revert hi
  induction w with
  | nil => exact id
  | @cons a b c hab w ih =>
    intro ha
    apply ih
    linarith [he a b hab]

private theorem slack_dimension_le_components (G : SimpleGraph ι)
    [Fintype G.ConnectedComponent] (K : Submodule ℝ (ι → ℝ))
    (S : Finset G.ConnectedComponent)
    (hzero : ∀ x ∈ K, ∀ i, G.connectedComponentMk i ∉ S → x i = 0)
    (hedge : ∀ x ∈ K, ∀ i j, G.Adj i j → x i + x j = 0) :
    finrank ℝ K ≤ S.card := by
  classical
  let rep : ↥S → ι := fun c => c.val.nonempty_supp.choose
  have hrep (c : ↥S) : G.connectedComponentMk (rep c) = c.val :=
    c.val.nonempty_supp.choose_spec
  let L : K →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun c => (LinearMap.proj (rep c)).comp K.subtype
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm
    · intro x hx
      have hx0 : L x = 0 := hx
      have hxval : (x : ι → ℝ) = 0 := by
        funext i
        by_cases hi : G.connectedComponentMk i ∈ S
        · let c : ↥S := ⟨G.connectedComponentMk i, hi⟩
          have hxr : x.val (rep c) = 0 := congr_fun hx0 c
          have hreach : G.Reachable (rep c) i := SimpleGraph.ConnectedComponent.exact (hrep c)
          exact slack_reachable_zero G x (hedge x x.property) hreach hxr
        · exact hzero x x.property i hi
      exact Subtype.ext hxval
    · exact bot_le
  simpa using LinearMap.finrank_le_finrank_of_injective hL

private theorem slack_component_row (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hrow : ∀ i, ∑ j, w i j = 3)
    {c : G.ConnectedComponent} {i : ι} (hi : i ∈ componentVertices G c) :
    ∑ j ∈ componentVertices G c, w i j = 3 := by
  classical
  rw [← hrow i]
  apply Finset.sum_subset (subset_univ _)
  intro j _ hj
  by_contra hn
  have hij := (hadj i j).mpr (Nat.pos_of_ne_zero hn)
  have hi' : i ∈ c.supp := (mem_componentVertices G c i).mp hi
  have hj' : j ∈ c.supp := (c.mem_supp_congr_adj hij).mp hi'
  exact hj ((mem_componentVertices G c j).mpr hj')

private theorem slack_component_two_le (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hrow : ∀ i, ∑ j, w i j = 3) (c : G.ConnectedComponent) :
    2 ≤ (componentVertices G c).card := by
  classical
  obtain ⟨i, hi⟩ := c.nonempty_supp
  have hn : ∃ j, 0 < w i j := by
    by_contra hnone
    push_neg at hnone
    have hz : ∀ j, w i j = 0 := fun j => Nat.eq_zero_of_le_zero (hnone j)
    simpa [hz] using hrow i
  obtain ⟨j, hj⟩ := hn
  have hij := (hadj i j).mpr hj
  have hjc := (c.mem_supp_congr_adj hij).mp hi
  have hi' := (mem_componentVertices G c i).mpr hi
  have hj' := (mem_componentVertices G c j).mpr hjc
  have hsub : ({i,j} : Finset ι) ⊆ componentVertices G c := by
    simp [insert_subset_iff,hi',hj']
  simpa [Finset.card_pair hij.ne] using card_le_card hsub

private theorem no_three_edge_weights (a b c : ℕ)
    (h₁ : a + b = 3) (h₂ : a + c = 3) (h₃ : b + c = 3) : False := by
  omega

private theorem slack_component_ne_three (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hrow : ∀ i, ∑ j, w i j = 3) (c : G.ConnectedComponent) :
    (componentVertices G c).card ≠ 3 := by
  classical
  intro hc
  obtain ⟨a, b, d, hab, had, hbd, hs⟩ := card_eq_three.mp hc
  have ha := slack_component_row G w hadj hrow (c := c) (i := a) (by simp [hs])
  have hb := slack_component_row G w hadj hrow (c := c) (i := b) (by simp [hs])
  have hd := slack_component_row G w hadj hrow (c := c) (i := d) (by simp [hs])
  have haout : a ∉ ({b,d} : Finset ι) := by simp [hab,had]
  simp only [hs, sum_insert haout, sum_pair hbd] at ha hb hd
  rw [hdiag a, zero_add] at ha
  rw [hdiag b, zero_add, hsym b a] at hb
  rw [hdiag d, add_zero, hsym d a, hsym d b] at hd
  exact no_three_edge_weights _ _ _ ha hb hd

private theorem slack_component_budget_size (c s : ℕ)
    (h₁ : 6 ≤ c) (h₂ : s + 2 * c = 14) : (c = 6 ∧ s = 2) ∨ (c = 7 ∧ s = 0) := by
  omega

private theorem slack_extra_ne_one {n : ℕ} (h₂ : 2 ≤ n) (h₃ : n ≠ 3) :
    n - 2 ≠ 1 := by omega

private theorem slack_extra_two {n : ℕ} (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≤ 2) :
    n = 2 := by omega

private theorem slack_component_sizes (G : SimpleGraph ι)
    [Fintype G.ConnectedComponent]
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hrow : ∀ i, ∑ j, w i j = 3)
    (hcard : Fintype.card ι = 14) (hdim : 6 ≤ Fintype.card G.ConnectedComponent) :
    (Fintype.card G.ConnectedComponent = 7 ∧
      ∀ c, (componentVertices G c).card = 2) ∨
    (Fintype.card G.ConnectedComponent = 6 ∧
      ∃ c, (componentVertices G c).card = 4 ∧
        ∀ d, d ≠ c → (componentVertices G d).card = 2) := by
  classical
  let extra : G.ConnectedComponent → ℕ := fun c => (componentVertices G c).card - 2
  have hbase (c : G.ConnectedComponent) :
      extra c + 2 = (componentVertices G c).card :=
    Nat.sub_add_cancel (slack_component_two_le G w hadj hrow c)
  have hnotone (c : G.ConnectedComponent) : extra c ≠ 1 :=
    slack_extra_ne_one (slack_component_two_le G w hadj hrow c)
      (slack_component_ne_three G w hadj hsym hdiag hrow c)
  have hsum : (∑ c, extra c) + 2 * Fintype.card G.ConnectedComponent = 14 := by
    calc
      _ = ∑ c, (extra c + 2) := by
        simp [sum_add_distrib, Nat.mul_comm, nsmul_eq_mul]
      _ = ∑ c, (componentVertices G c).card := sum_congr rfl (fun c _ => hbase c)
      _ = 14 := (component_vertices_sum G).trans hcard
  rcases slack_component_budget_size _ _ hdim hsum with ⟨hc, hsum⟩ | ⟨hc, hsum⟩
  · right
    refine ⟨hc, ?_⟩
    have hn : ∃ c, extra c ≠ 0 := by
      by_cases hnone : ∃ c, extra c ≠ 0
      · exact hnone
      · have hz (c : G.ConnectedComponent) : extra c = 0 := by
          by_contra h
          exact hnone ⟨c,h⟩
        simp [hz] at hsum
    obtain ⟨c, hcn⟩ := hn
    have hce : extra c = 2 :=
      slack_extra_two hcn (hnotone c)
        ((single_le_sum (fun i _ => Nat.zero_le (extra i)) (mem_univ c)).trans_eq hsum)
    have hz : (∑ d ∈ (univ : Finset G.ConnectedComponent).erase c, extra d) = 0 := by
      have hs := sum_erase_add (univ : Finset G.ConnectedComponent) extra (mem_univ c)
      rw [hce, hsum] at hs
      exact Nat.add_right_cancel (show _ + 2 = 0 + 2 from hs)
    refine ⟨c, ?_, ?_⟩
    · simpa [hce] using (hbase c).symm
    · intro d hd
      have hdmem : d ∈ (univ : Finset G.ConnectedComponent).erase c := by simp [hd]
      have hde : extra d = 0 := Nat.eq_zero_of_le_zero
        ((single_le_sum (fun i _ => Nat.zero_le (extra i)) hdmem).trans_eq hz)
      simpa [hde] using (hbase d).symm
  · left
    refine ⟨hc, ?_⟩
    intro c
    have hce : extra c = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (fun i _ => Nat.zero_le (extra i)) (mem_univ c)).trans_eq hsum)
    simpa [hce] using (hbase c).symm

omit [Fintype ι] in
private theorem slack_card_four {s : Finset ι} (h : s.card = 4) :
    ∃ a b c d, a ∉ ({b,c,d} : Finset ι) ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      s = {a,b,c,d} := by
  have hpos : 0 < s.card := by rw [h]; decide
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  have he := card_erase_of_mem ha
  rw [h] at he
  obtain ⟨b,c,d,hbc,hbd,hcd,hs⟩ := card_eq_three.mp he
  refine ⟨a,b,c,d,?_,hbc,hbd,hcd,?_⟩
  · rw [← hs]
    exact not_mem_erase a s
  · rw [← hs, insert_erase ha]

end SlackTwoComponents


section SlackTwoSquare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem slack_four_edge_weights (A B C D E F : ℕ)
    (h₁ : A + (B + C) = 3) (h₂ : A + (D + E) = 3)
    (h₃ : B + (D + F) = 3) (h₄ : C + (E + F) = 3) :
    A = F ∧ B = E ∧ C = D := by
  omega

private theorem slack_four_balance (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hrow : ∀ i, ∑ j, w i j = 3)
    {s : G.ConnectedComponent} {a b c d : ι}
    (ha : a ∉ ({b,c,d} : Finset ι)) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hs : componentVertices G s = {a,b,c,d}) :
    (w a b + (w a c + w a d) = 3) ∧
      w a b = w c d ∧ w a c = w b d ∧ w a d = w b c := by
  classical
  have hb : b ∉ ({c,d} : Finset ι) := by simp [hbc,hbd]
  have hA := slack_component_row G w hadj hrow (c := s) (i := a) (by simp [hs])
  have hB := slack_component_row G w hadj hrow (c := s) (i := b) (by simp [hs])
  have hC := slack_component_row G w hadj hrow (c := s) (i := c) (by simp [hs])
  have hD := slack_component_row G w hadj hrow (c := s) (i := d) (by simp [hs])
  simp only [hs, sum_insert ha, sum_insert hb, sum_pair hcd, hdiag a,hdiag b,hdiag c,hdiag d,
    zero_add,add_zero] at hA hB hC hD
  rw [hsym b a] at hB
  rw [hsym c a,hsym c b] at hC
  rw [hsym d a,hsym d b,hsym d c] at hD
  exact ⟨hA, slack_four_edge_weights _ _ _ _ _ _ hA hB hC hD⟩

private theorem slack_weight_full_no_other {m : ℕ} (hpos : 0 < m) (h : 3 + m ≤ 3) :
    False := by omega

private theorem slack_full_neighbor (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hrow : ∀ i, ∑ j, w i j = 3)
    {a b i : ι} (hfull : w a b = 3) (hai : G.Adj a i) : i = b := by
  classical
  by_contra hib
  have hle : ∑ j ∈ ({b,i} : Finset ι), w a j ≤ ∑ j, w a j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hbi : b ≠ i := fun h => hib h.symm
  rw [sum_pair hbi, hrow a, hfull] at hle
  exact slack_weight_full_no_other ((hadj a i).mp hai) hle

omit [Fintype ι] [DecidableEq ι] in
private theorem slack_pair_reachable (G : SimpleGraph ι) {a b i : ι}
    (ha : ∀ j, G.Adj a j → j = b) (hb : ∀ j, G.Adj b j → j = a)
    (h : G.Reachable a i) : i = a ∨ i = b := by
  obtain ⟨w⟩ := h
  have walk_pair : ∀ {u v : ι}, G.Walk u v → u = a ∨ u = b → v = a ∨ v = b := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u j v huj p ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (ha _ huj))
      · exact ih (Or.inl (hb _ huj))
  exact walk_pair w (Or.inl rfl)

private theorem slack_full_excluded (G : SimpleGraph ι)
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hsym : ∀ i j, w i j = w j i) (hrow : ∀ i, ∑ j, w i j = 3)
    {s : G.ConnectedComponent} {a b c : ι}
    (ha : a ∈ componentVertices G s) (hc : c ∈ componentVertices G s)
    (hca : c ≠ a) (hcb : c ≠ b) : w a b ≠ 3 := by
  intro hab
  have hba := (hsym b a).trans hab
  have hreach := SimpleGraph.ConnectedComponent.exact
    (((mem_componentVertices G s a).mp ha).trans ((mem_componentVertices G s c).mp hc).symm)
  rcases slack_pair_reachable G (fun _ h => slack_full_neighbor G w hadj hrow hab h)
      (fun _ h => slack_full_neighbor G w hadj hrow hba h) hreach with h | h
  · exact hca h
  · exact hcb h

private theorem slack_triangle_coordinate (a b c : ℝ)
    (h₁ : a + b = 0) (h₂ : a + c = 0) (h₃ : b + c = 0) : a = 0 := by
  linarith

private theorem slack_triangle_excluded (G : SimpleGraph ι)
    [Fintype G.ConnectedComponent] (K : Submodule ℝ (ι → ℝ))
    (hedge : ∀ x ∈ K, ∀ i j, G.Adj i j → x i + x j = 0)
    (hcomp : Fintype.card G.ConnectedComponent = 6) (hdim : finrank ℝ K = 6)
    {s : G.ConnectedComponent} {a b c : ι}
    (ha : a ∈ componentVertices G s) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) : False := by
  classical
  let S : Finset G.ConnectedComponent := univ.erase s
  have hzero : ∀ x ∈ K, ∀ i, G.connectedComponentMk i ∉ S → x i = 0 := by
    intro x hx i hi
    have hs : G.connectedComponentMk i = s := by simpa [S] using hi
    have hreach : G.Reachable a i :=
      SimpleGraph.ConnectedComponent.exact (((mem_componentVertices G s a).mp ha).trans hs.symm)
    have hxa := slack_triangle_coordinate (x a) (x b) (x c)
      (hedge x hx a b hab) (hedge x hx a c hac) (hedge x hx b c hbc)
    exact slack_reachable_zero G x (hedge x hx) hreach hxa
  have hd := slack_dimension_le_components G K S hzero hedge
  have hS : S.card = 5 := by
    dsimp only [S]
    rw [card_erase_of_mem (mem_univ s),card_univ,hcomp]
  rw [hdim,hS] at hd
  exact (by decide : ¬ (6 : ℕ) ≤ 5) hd

private theorem slack_weight_order (A B C : ℕ)
    (h : A + (B + C) = 3) (hA : A ≠ 3) (hB : B ≠ 3) (hC : C ≠ 3)
    (htri : ¬ (0 < A ∧ 0 < B ∧ 0 < C)) :
    (A = 0 ∧ B = 1 ∧ C = 2) ∨ (A = 0 ∧ C = 1 ∧ B = 2) ∨
    (B = 0 ∧ A = 1 ∧ C = 2) ∨ (B = 0 ∧ C = 1 ∧ A = 2) ∨
    (C = 0 ∧ A = 1 ∧ B = 2) ∨ (C = 0 ∧ B = 1 ∧ A = 2) := by
  have ha : A ≤ 2 := by omega
  have hb : B ≤ 2 := by omega
  have hc : C ≤ 2 := by omega
  interval_cases A <;> interval_cases B <;> interval_cases C <;> simp_all

private theorem slack_square (G : SimpleGraph ι) [Fintype G.ConnectedComponent]
    (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hsym : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hrow : ∀ i, ∑ j, w i j = 3) (K : Submodule ℝ (ι → ℝ))
    (hedge : ∀ x ∈ K, ∀ i j, G.Adj i j → x i + x j = 0)
    (hcomp : Fintype.card G.ConnectedComponent = 6) (hdim : finrank ℝ K = 6)
    {s : G.ConnectedComponent} (hsize : (componentVertices G s).card = 4) :
    ∃ a b c d, a ∉ ({b,c,d} : Finset ι) ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      componentVertices G s = {a,b,c,d} ∧
      w a b = 0 ∧ w c d = 0 ∧ w a c = 1 ∧ w b d = 1 ∧ w a d = 2 ∧ w b c = 2 := by
  classical
  obtain ⟨a,b,c,d,ha,hbc,hbd,hcd,hs⟩ := slack_card_four hsize
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have had : a ≠ d := fun h => ha (by simp [h])
  have ha' : a ∈ componentVertices G s := by simp [hs]
  have hb' : b ∈ componentVertices G s := by simp [hs]
  have hc' : c ∈ componentVertices G s := by simp [hs]
  obtain ⟨hbudget, _, _, hopp⟩ := slack_four_balance G w hadj hsym hdiag hrow ha hbc hbd hcd hs
  have htri : ¬ (0 < w a b ∧ 0 < w a c ∧ 0 < w a d) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact slack_triangle_excluded G K hedge hcomp hdim ha'
      ((hadj a b).mpr h₁) ((hadj a c).mpr h₂) ((hadj b c).mpr (hopp ▸ h₃))
  have hab₃ := slack_full_excluded G w hadj hsym hrow ha' hc' hac.symm hbc.symm
  have hac₃ := slack_full_excluded G w hadj hsym hrow ha' hb' hab.symm hbc
  have had₃ := slack_full_excluded G w hadj hsym hrow ha' hb' hab.symm hbd
  have hfinish (u v z : ι) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
      (hau : a ∉ ({u,v,z} : Finset ι)) (hs' : componentVertices G s = {a,u,v,z})
      (h₀ : w a u = 0) (h₁ : w a v = 1) (h₂ : w a z = 2) :
      ∃ a b c d, a ∉ ({b,c,d} : Finset ι) ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        componentVertices G s = {a,b,c,d} ∧
        w a b = 0 ∧ w c d = 0 ∧ w a c = 1 ∧ w b d = 1 ∧ w a d = 2 ∧ w b c = 2 := by
    obtain ⟨_, hym, hyn, hyp⟩ := slack_four_balance G w hadj hsym hdiag hrow hau huv huz hvz hs'
    exact ⟨a,u,v,z,hau,huv,huz,hvz,hs',h₀,hym.symm.trans h₀,h₁,hyn.symm.trans h₁,
      h₂,hyp.symm.trans h₂⟩
  rcases slack_weight_order _ _ _ hbudget hab₃ hac₃ had₃ htri with
    ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · exact hfinish b c d hbc hbd hcd ha hs h₀ h₁ h₂
  · exact hfinish b d c hbd hbc hcd.symm (by simp [hab,hac,had])
      (by rw [hs]; ext i; simp [or_comm,or_left_comm,or_assoc]) h₀ h₁ h₂
  · exact hfinish c b d hbc.symm hcd hbd (by simp [hab,hac,had])
      (by rw [hs]; ext i; simp [or_comm,or_left_comm,or_assoc]) h₀ h₁ h₂
  · exact hfinish c d b hcd hbc.symm hbd.symm (by simp [hab,hac,had])
      (by rw [hs]; ext i; simp [or_comm,or_left_comm,or_assoc]) h₀ h₁ h₂
  · exact hfinish d b c hbd.symm hcd.symm hbc (by simp [hab,hac,had])
      (by rw [hs]; ext i; simp [or_comm,or_left_comm,or_assoc]) h₀ h₁ h₂
  · exact hfinish d c b hcd.symm hbd.symm hbc.symm (by simp [hab,hac,had])
      (by rw [hs]; ext i; simp [or_comm,or_left_comm,or_assoc]) h₀ h₁ h₂

end SlackTwoSquare


section SlackTwoIncidence

structure SlackTwoLow (B : Blocks) where
  a : LowSix B
  b : LowSix B
  c : LowSix B
  d : LowSix B
  card : ({a,b,c,d} : Finset (LowSix B)).card = 4
  ab : excess B 3 a.val b.val = 0
  cd : excess B 3 c.val d.val = 0
  ac : excess B 3 a.val c.val = 1
  bd : excess B 3 b.val d.val = 1
  ad : excess B 3 a.val d.val = 2
  bc : excess B 3 b.val c.val = 2
  sum_eq : ∀ i, lowRow B a i + lowRow B b i = lowRow B c i + lowRow B d i
  pivot : ∃ i, lowRow B a i = 1 ∧ lowRow B b i = 0 ∧
    lowRow B c i = 1 ∧ lowRow B d i = 0
  separated : ∀ x ∈ ({a,b,c,d} : Finset (LowSix B)), ∀ y ∉ ({a,b,c,d} : Finset (LowSix B)),
    excess B 3 x.val y.val = 0
  twins : ∀ x ∉ ({a,b,c,d} : Finset (LowSix B)), ∃ y ∉ ({a,b,c,d} : Finset (LowSix B)),
    y ≠ x ∧ lowRow B y = lowRow B x ∧ excess B 3 x.val y.val = 3 ∧
      (∀ z, z ≠ y → excess B 3 x.val z.val = 0)

private theorem slack_two_component_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (w : ι → ι → ℕ) (hadj : ∀ i j, G.Adj i j ↔ 0 < w i j)
    (hdiag : ∀ i, w i i = 0) (hrow : ∀ i, ∑ j, w i j = 3)
    {s : G.ConnectedComponent} {x y : ι} (hs : (componentVertices G s).card = 2)
    (hx : x ∈ componentVertices G s) (hy : y ∈ componentVertices G s) (hne : x ≠ y) :
    w x y = 3 := by
  classical
  have hsub : ({x,y} : Finset ι) ⊆ componentVertices G s := by simp [insert_subset_iff,hx,hy]
  have hset : componentVertices G s = {x,y} := by
    symm
    apply eq_of_subset_of_card_le hsub
    rw [card_pair hne,hs]
  have h := slack_component_row G w hadj hrow hx
  simpa only [hset, sum_pair hne, hdiag x,zero_add] using h

private theorem slack_zero_deficit (B : Blocks) (hp : positiveCount B 6 3 = 0) (x : LowSix B) :
    deficit B 6 3 x = 0 := by
  classical
  have hs : (univ.filter (fun y : LowSix B => 0 < deficit B 6 3 y)) = ∅ := card_eq_zero.mp hp
  by_contra hn
  have hx : x ∈ univ.filter (fun y : LowSix B => 0 < deficit B 6 3 y) :=
    mem_filter.mpr ⟨mem_univ x, Nat.pos_of_ne_zero hn⟩
  rw [hs] at hx
  exact not_mem_empty x hx

private theorem slack_two_rank_number (r : ℕ) (h : 13 - r = 5) : r = 8 := by omega

private theorem slack_two_nullity_number (r k : ℕ) (hr : r = 8) (h : r + k = 14) :
    k = 6 := by omega

private theorem slack_pair_from_excess (B : Blocks) (h : CoverData B)
    {x y : LowSix B} (hne : x ≠ y) {k : ℕ}
    (hw : excess B 3 x.val y.val = k) :
    indexedSubsetDegree B {x.val,y.val} = k + 3 := by
  have hv : x.val ≠ y.val := fun he => hne (Subtype.ext he)
  have hsub := Nat.sub_add_cancel (h.pair x.val y.val hv)
  change (if x.val = y.val then 0 else indexedSubsetDegree B {x.val,y.val} - 3) = k at hw
  rw [if_neg hv] at hw
  rw [hw] at hsub
  exact hsub.symm

private theorem slack_binary_square (u : ℝ) (hu : u = 0 ∨ u = 1) : u ^ 2 = u := by
  rcases hu with hu | hu <;> rw [hu] <;> norm_num

private theorem slack_sum_square_step (a b c d : ℝ)
    (ha : a^2 = a) (hb : b^2 = b) (hc : c^2 = c) (hd : d^2 = d) :
    (a+b-c-d)^2 = a+b+c+d + 2*(a*b+c*d-a*c-a*d-b*c-b*d) := by
  linear_combination ha + hb + hc + hd

private theorem slack_four_row_identity {κ : Type*} [Fintype κ]
    (a b c d : κ → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hc : ∀ i, c i = 0 ∨ c i = 1) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (hsa : ∑ i, a i = 6) (hsb : ∑ i, b i = 6) (hsc : ∑ i, c i = 6) (hsd : ∑ i, d i = 6)
    (hab : ∑ i, a i * b i = 3) (hcd : ∑ i, c i * d i = 3) (hac : ∑ i, a i * c i = 4)
    (hbd : ∑ i, b i * d i = 4) (had : ∑ i, a i * d i = 5) (hbc : ∑ i, b i * c i = 5) :
    ∀ i, a i + b i = c i + d i := by
  classical
  have he (i : κ) := slack_sum_square_step (a i) (b i) (c i) (d i)
    (slack_binary_square _ (ha i)) (slack_binary_square _ (hb i))
    (slack_binary_square _ (hc i)) (slack_binary_square _ (hd i))
  have hz : (∑ i, (a i + b i - c i - d i)^2) = 0 := by
    simp_rw [he]
    simp only [sum_add_distrib]
    rw [← mul_sum]
    simp only [sum_sub_distrib, sum_add_distrib, hsa, hsb, hsc, hsd, hab, hcd, hac,hbd,had,hbc]
    norm_num
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset κ)) => sq_nonneg (a j+b j-c j-d j))).mp hz i (mem_univ i)
  have ht := sq_eq_zero_iff.mp hi
  have hta : (a i+b i) - (c i+d i) = 0 := by
    simpa only [sub_add_eq_sub_sub] using ht
  exact sub_eq_zero.mp hta

private theorem slack_low_sum_six (B : Blocks) (x : LowSix B) :
    ∑ i, lowRow B x i = 6 := by
  change (∑ i, row B x.val i) = 6
  rw [row_sum, low_degree]
  norm_num

private theorem slack_low_dot_of_degree (B : Blocks) (x y : LowSix B) {n : ℕ}
    (hxy : indexedSubsetDegree B {x.val,y.val} = n) :
    ∑ i, lowRow B x i * lowRow B y i = (n : ℝ) := by
  change (∑ i, row B x.val i * row B y.val i) = (n : ℝ)
  rw [row_dot, hxy]

private theorem slack_pivot_number (a b c d : ℝ)
    (ha : a = 1) (hb : b = 0) (hc : c = 1) (h : a+b=c+d) : d = 0 := by linarith

private theorem slack_pivot_column (B : Blocks) (a b c d : LowSix B)
    (hab : indexedSubsetDegree B {a.val,b.val} = 3)
    (hac : indexedSubsetDegree B {a.val,c.val} = 4)
    (hR : ∀ i, lowRow B a i + lowRow B b i = lowRow B c i + lowRow B d i) :
    ∃ i, lowRow B a i = 1 ∧ lowRow B b i = 0 ∧ lowRow B c i = 1 ∧ lowRow B d i = 0 := by
  classical
  let I := (univ : Finset (Fin 13)).filter fun i => ({a.val,b.val} : Finset Pt) ⊆ B i
  let J := (univ : Finset (Fin 13)).filter fun i => ({a.val,c.val} : Finset Pt) ⊆ B i
  have hn : ¬ J ⊆ I := by
    intro hsub
    have hc := card_le_card hsub
    change indexedSubsetDegree B {a.val,c.val} ≤ indexedSubsetDegree B {a.val,b.val} at hc
    rw [hab,hac] at hc
    exact (by decide : ¬ (4 : ℕ) ≤ 3) hc
  have hex : ∃ i, i ∈ J ∧ i ∉ I := by
    by_contra hnone
    push_neg at hnone
    exact hn hnone
  obtain ⟨i,hi,hni⟩ := hex
  have hJ : ({a.val,c.val} : Finset Pt) ⊆ B i := (mem_filter.mp hi).2
  have hA : a.val ∈ B i := hJ (by simp)
  have hC : c.val ∈ B i := hJ (by simp)
  have hB : b.val ∉ B i := by
    intro hb
    exact hni (mem_filter.mpr ⟨mem_univ _, by simp [insert_subset_iff,hA,hb]⟩)
  have ha : lowRow B a i = 1 := by simp [lowRow,AffineCapacity.row,hA]
  have hb : lowRow B b i = 0 := by simp [lowRow,AffineCapacity.row,hB]
  have hc : lowRow B c i = 1 := by simp [lowRow,AffineCapacity.row,hC]
  exact ⟨i,ha,hb,hc,slack_pivot_number _ _ _ _ ha hb hc (hR i)⟩

theorem low_slack_two (B : Blocks) (h : CoverData B) (hu : corank B = 5) (he : eta B 6 = 0)
    (hp : positiveCount B 6 3 = 0) : Nonempty (SlackTwoLow B) := by
  classical
  let w : LowSix B → LowSix B → ℕ := fun x y => excess B 3 x.val y.val
  let E := excessMatrix B 6 3
  have hsym (x y : LowSix B) : w x y = w y x := by
    simp [w,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hdiag (x : LowSix B) : w x x = 0 := by simp [w,excess]
  have hrow (x : LowSix B) : ∑ y, w x y = 3 := by
    simpa only [slack_zero_deficit B hp x,add_zero] using low_weight_balance B h x
  have hsymR (x y : LowSix B) : E x y = E y x := congrArg (fun n : ℕ => (n : ℝ)) (hsym x y)
  have hdiagR (x : LowSix B) : E x x = 0 := by
    change (w x x : ℝ) = 0
    rw [hdiag x,Nat.cast_zero]
  let G : SimpleGraph (LowSix B) := supportGraph E hsymR hdiagR
  letI : Fintype G.ConnectedComponent :=
    Fintype.ofSurjective G.connectedComponentMk (fun c => c.exists_rep)
  have hadj (x y : LowSix B) : G.Adj x y ↔ 0 < w x y := by
    change 0 < (w x y : ℝ) ↔ 0 < w x y
    exact Nat.cast_pos
  let K := LinearMap.ker (Matrix.diagonal (fun _ : LowSix B => (3:ℝ)) + E).mulVecLin
  have hedge (x : LowSix B → ℝ) (hx : x ∈ K) (i j : LowSix B) (hij : G.Adj i j) :
      x i + x j = 0 := by
    change (Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + E) *ᵥ x = 0 at hx
    have hbal (u : LowSix B) : (∑ v, E u v) + (deficit B 6 3 u : ℝ) = 3 := by
      simpa only [Nat.cast_ofNat, show (6 : ℝ) - 3 = 3 by norm_num] using balance B h.size h.pair boundary_value u
    exact (kernel_restrictions (fun _ => (3 : ℝ)) (fun u => (deficit B 6 3 u : ℝ)) E
      hsymR (fun _ _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hbal hx).2 i j
      (Nat.cast_pos.mpr ((hadj i j).mp hij))
  have hlow : (lowPoints B 6).card = 14 := by rw [low_card B h,he,add_zero]
  have hcard : Fintype.card (LowSix B) = 14 := by simpa only [Fintype.card_coe] using hlow
  have hr : (incidence B 6).rank = 8 := slack_two_rank_number _ hu
  have hker := low_nullity_add_rank B h
  rw [hlow] at hker
  have hdim : finrank ℝ K = 6 := slack_two_nullity_number _ _ hr hker
  have hDC : 6 ≤ Fintype.card G.ConnectedComponent := by
    simpa only [hdim,card_univ] using
      slack_dimension_le_components G K univ (by simp) hedge
  rcases slack_component_sizes G w hadj hsym hdiag hrow hcard hDC with
    ⟨hcomp,h2⟩ | ⟨hcomp,s,hsize,h2⟩
  · exfalso
    let rep : G.ConnectedComponent → LowSix B := fun c => c.nonempty_supp.choose
    let S : Finset (Fin 13 → ℝ) := univ.image (fun c => lowRow B (rep c))
    have hsub : lowSupports B ⊆ S := by
      intro f hf
      obtain ⟨x,_,rfl⟩ := mem_image.mp hf
      let s := G.connectedComponentMk x
      have hx : x ∈ componentVertices G s := (mem_componentVertices G s x).mpr rfl
      have hy : rep s ∈ componentVertices G s :=
        (mem_componentVertices G s (rep s)).mpr s.nonempty_supp.choose_spec
      refine mem_image.mpr ⟨s,mem_univ _,?_⟩
      by_cases hxy : rep s = x
      · rw [hxy]
      · have hw := slack_two_component_weight G w hadj hdiag hrow (h2 s) hy hx hxy
        exact low_eq_of_pair_eq_six B (rep s) x (slack_pair_from_excess B h hxy hw)
    have hS : S.card ≤ 7 :=
      (card_image_le (f := fun c => lowRow B (rep c)) (s := (univ : Finset G.ConnectedComponent))).trans_eq (card_univ.trans hcomp)
    have hr7 := (low_supports_rank B).trans ((card_le_card hsub).trans hS)
    rw [hr] at hr7
    exact (by decide : ¬ (8 : ℕ) ≤ 7) hr7
  · obtain ⟨a,b,c,d,ha,hbc,hbd,hcd,hs,hwab,hwcd,hwac,hwbd,hwad,hwbc⟩ :=
      slack_square G w hadj hsym hdiag hrow K hedge hcomp hdim hsize
    have hab : a ≠ b := fun hh => ha (by simp [hh])
    have hac : a ≠ c := fun hh => ha (by simp [hh])
    have had : a ≠ d := fun hh => ha (by simp [hh])
    have hpab := slack_pair_from_excess B h hab hwab
    have hpcd := slack_pair_from_excess B h hcd hwcd
    have hpac := slack_pair_from_excess B h hac hwac
    have hpbd := slack_pair_from_excess B h hbd hwbd
    have hpad := slack_pair_from_excess B h had hwad
    have hpbc := slack_pair_from_excess B h hbc hwbc
    have hR : ∀ i, lowRow B a i + lowRow B b i = lowRow B c i + lowRow B d i := by
      apply slack_four_row_identity (lowRow B a) (lowRow B b) (lowRow B c) (lowRow B d)
        (row_binary B a.val) (row_binary B b.val) (row_binary B c.val) (row_binary B d.val)
        (slack_low_sum_six B a) (slack_low_sum_six B b) (slack_low_sum_six B c) (slack_low_sum_six B d)
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B a b hpab
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B c d hpcd
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B a c hpac
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B b d hpbd
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B a d hpad
      · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using slack_low_dot_of_degree B b c hpbc
    refine ⟨⟨a,b,c,d,hs ▸ hsize,hwab,hwcd,hwac,hwbd,hwad,hwbc,hR,
      slack_pivot_column B a b c d hpab hpac hR,?_,?_⟩⟩
    · intro x hx y hy
      by_contra hne
      have hx' : x ∈ s.supp := (mem_componentVertices G s x).mp (hs.symm ▸ hx)
      have hy' := (s.mem_supp_congr_adj ((hadj x y).mpr (Nat.pos_of_ne_zero hne))).mp hx'
      exact hy (hs ▸ (mem_componentVertices G s y).mpr hy')
    · intro x hx
      let t := G.connectedComponentMk x
      have hts : t ≠ s := by
        intro heq
        exact hx (hs ▸ (mem_componentVertices G s x).mpr heq)
      have ht := h2 t hts
      have hxc : x ∈ componentVertices G t := (mem_componentVertices G t x).mpr rfl
      have hex : ∃ y, y ∈ componentVertices G t ∧ x ≠ y := by
        by_contra hnone
        push_neg at hnone
        have hsubset : componentVertices G t ⊆ {x} := by
          intro y hy
          simpa using (hnone y hy).symm
        have hh := card_le_card hsubset
        rw [ht,card_singleton] at hh
        exact (by decide : ¬ (2 : ℕ) ≤ 1) hh
      obtain ⟨y,hy,hxy⟩ := hex
      have hy' : y ∉ ({a,b,c,d} : Finset (LowSix B)) := by
        intro heq
        have hyt := (mem_componentVertices G t y).mp hy
        have hys := (mem_componentVertices G s y).mp (hs.symm ▸ heq)
        exact hts (hyt.symm.trans hys)
      have hw := slack_two_component_weight G w hadj hdiag hrow ht hxc hy hxy
      have hyx := (hsym y x).trans hw
      refine ⟨y,hy',hxy.symm,low_eq_of_pair_eq_six B y x (slack_pair_from_excess B h hxy.symm hyx),
        hw,?_⟩
      intro z hz
      by_contra hne
      exact hz (slack_full_neighbor G w hadj hrow hw ((hadj x z).mpr (Nat.pos_of_ne_zero hne)))

end SlackTwoIncidence

end Cover54
