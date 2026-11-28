import Cover54Corank5TightSetup

namespace Cover54.TightFiveM0

open Finset Matrix
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open TightFiveData

variable {B : Blocks}

private theorem profile_zero (d : TightFiveData B) (hm : d.m = 0) : d.profile = 0 :=
  Fin.ext hm

private theorem inverse_ll_checked : ∀ j k : Fin 8,
    TightFiveGram.inverseNumerator 0 j.castSucc k.castSucc =
      (if k = j then 21 else 0) - 1 := by decide

private theorem inverse_lone_checked : ∀ j : Fin 8,
    TightFiveGram.inverseNumerator 0 j.castSucc (Fin.last 8) = -6 := by decide

private theorem inverse_onel_checked : ∀ j : Fin 8,
    TightFiveGram.inverseNumerator 0 (Fin.last 8) j.castSucc = -6 := by decide

private theorem inverse_ll (j k : Fin 8) :
    TightFiveGram.inverse 0 j.castSucc k.castSucc =
      ((if k = j then 21 else 0) - 1) / 63 := by
  change ((TightFiveGram.inverseNumerator 0 j.castSucc k.castSucc : ℤ) : ℝ) /
    (TightFiveGram.scale 0 : ℝ) = _
  rw [inverse_ll_checked]
  split_ifs <;> norm_num [TightFiveGram.scale]

private theorem inverse_lone (j : Fin 8) :
    TightFiveGram.inverse 0 j.castSucc (Fin.last 8) = -6 / 63 := by
  change ((TightFiveGram.inverseNumerator 0 j.castSucc (Fin.last 8) : ℤ) : ℝ) /
    (TightFiveGram.scale 0 : ℝ) = _
  rw [inverse_lone_checked]
  norm_num [TightFiveGram.scale]

private theorem inverse_onel (j : Fin 8) :
    TightFiveGram.inverse 0 (Fin.last 8) j.castSucc = -6 / 63 := by
  change ((TightFiveGram.inverseNumerator 0 (Fin.last 8) j.castSucc : ℤ) : ℝ) /
    (TightFiveGram.scale 0 : ℝ) = _
  rw [inverse_onel_checked]
  norm_num [TightFiveGram.scale]

private theorem inverse_oneone_checked :
    TightFiveGram.inverseNumerator 0 (Fin.last 8) (Fin.last 8) = 27 := by decide

private theorem inverse_oneone : TightFiveGram.inverse 0 (Fin.last 8) (Fin.last 8) = 27 / 63 := by
  change ((TightFiveGram.inverseNumerator 0 (Fin.last 8) (Fin.last 8) : ℤ) : ℝ) /
    (TightFiveGram.scale 0 : ℝ) = _
  rw [inverse_oneone_checked]
  norm_num [TightFiveGram.scale]

private theorem inverse_low_apply (w : Fin 9 → ℝ) (j : Fin 8) :
    (TightFiveGram.inverse 0 *ᵥ w) j.castSucc =
      (21 * w j.castSucc - (∑ k : Fin 8, w k.castSucc) - 6 * w (Fin.last 8)) / 63 := by
  change (∑ k, TightFiveGram.inverse 0 j.castSucc k * w k) = _
  rw [Fin.sum_univ_castSucc]
  have he (k : Fin 8) : TightFiveGram.inverse 0 j.castSucc k.castSucc * w k.castSucc =
      ((if k = j then 21 * w k.castSucc else 0) - w k.castSucc)/63 := by
    rw [inverse_ll]
    split_ifs <;> ring
  simp_rw [he]
  rw [← sum_div,sum_sub_distrib,sum_ite_eq',if_pos (mem_univ j),inverse_lone]
  ring

private theorem inverse_last_apply (w : Fin 9 → ℝ) :
    (TightFiveGram.inverse 0 *ᵥ w) (Fin.last 8) =
      (-6 * (∑ j : Fin 8, w j.castSucc) + 27 * w (Fin.last 8)) / 63 := by
  change (∑ j, TightFiveGram.inverse 0 (Fin.last 8) j * w j) = _
  rw [Fin.sum_univ_castSucc,inverse_oneone]
  simp_rw [inverse_onel]
  rw [← mul_sum]
  ring

private theorem expand_low_entry (v w s r : ℝ) :
    v * ((21*w-s-6*r)/63) = (21*(v*w)-s*v-(6*r)*v)/63 := by ring

private theorem inverse_bilinear (v w : Fin 9 → ℝ) :
    v ⬝ᵥ (TightFiveGram.inverse 0 *ᵥ w) =
      (21 * (∑ j : Fin 8, v j.castSucc * w j.castSucc)
        - (∑ j : Fin 8, v j.castSucc) * (∑ j : Fin 8, w j.castSucc)
        - 6 * ((∑ j : Fin 8, v j.castSucc) * w (Fin.last 8)
          + v (Fin.last 8) * (∑ j : Fin 8, w j.castSucc))
        + 27 * v (Fin.last 8) * w (Fin.last 8))/63 := by
  rw [dotProduct,Fin.sum_univ_castSucc,inverse_last_apply]
  simp_rw [inverse_low_apply,expand_low_entry]
  rw [← sum_div,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
  ring

private theorem column_low_sum (d : TightFiveData B) (i : Fin 13) :
    (∑ j : Fin 8, d.augmented j.castSucc i) = (d.t i : ℝ) := by
  simp only [d.augmented_low]
  exact (d.t_cast i).symm

private theorem column_last (d : TightFiveData B) (i : Fin 13) :
    d.augmented (Fin.last 8) i = 1 := by
  rw [d.augmented_last]
  rfl

private theorem column_square_sum (d : TightFiveData B) (i : Fin 13) :
    (∑ j : Fin 8, d.augmented j.castSucc i * d.augmented j.castSucc i) = (d.t i : ℝ) := by
  rw [← column_low_sum d i]
  apply sum_congr rfl
  intro j _
  rw [d.augmented_low]
  rcases row_binary B (d.L j).val i with h | h <;> simp [lowRow,h]

private theorem projection_scalar (t : ℝ) :
    1-(21*t-t*t-6*(t*1+1*t)+27*1*1)/63=(t^2-9*t+36)/63 := by ring

/-- The diagonal of the orthogonal projector for the unperturbed low Gram matrix. -/
theorem projection_formula (d : TightFiveData B) (hm : d.m = 0) (i : Fin 13) :
    d.projection i i = ((d.t i : ℝ)^2 - 9*(d.t i : ℝ) + 36)/63 := by
  rw [projection,profile_zero d hm,fixedProjector_diag,inverse_bilinear]
  simp only [column_low_sum,column_last,column_square_sum]
  exact projection_scalar _

private theorem rhs_low_checked : ∀ j : Fin 8, TightFiveGram.rhsInt j.castSucc = 3 := by decide
private theorem rhs_last_checked : TightFiveGram.rhsInt (Fin.last 8) = 7 := by decide

private theorem rhs_low (j : Fin 8) : TightFiveGram.rhs j.castSucc = 3 := by
  change (TightFiveGram.rhsInt j.castSucc : ℝ) = _
  rw [rhs_low_checked,Int.cast_ofNat]

private theorem rhs_last : TightFiveGram.rhs (Fin.last 8) = 7 := by
  change (TightFiveGram.rhsInt (Fin.last 8) : ℝ) = _
  rw [rhs_last_checked,Int.cast_ofNat]

private theorem rhs_low_sum : (∑ j : Fin 8, TightFiveGram.rhs j.castSucc) = 24 := by
  simp only [rhs_low,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

private theorem center_scalar (t : ℝ) :
    (21*(t*3)-t*24-6*(t*7+1*24)+27*1*7)/63=(15-t)/21 := by ring

/-- The regular-row center depends only on the low column count. -/
theorem center_formula (d : TightFiveData B) (hm : d.m = 0) (i : Fin 13) :
    d.center i = (15 - (d.t i : ℝ))/21 := by
  rw [center,profile_zero d hm,fixedCenter_apply,inverse_bilinear,rhs_low_sum,rhs_last]
  simp_rw [rhs_low]
  simp only [← sum_mul,column_low_sum,column_last]
  exact center_scalar _

private theorem unit_exception_scalar (t x : ℝ) :
    (21*(t*3+x)-t*25-6*(t*7+1*25)+27*1*7)/63 =
      (15-t)/21 + (21*x-t-6)/63 := by ring

/-- One unit of singleton excess shifts the center by a single column of the inverse. -/
theorem unit_exception_center_formula (d : TightFiveData B) (h : CoverData B) (_hm : d.m = 0)
    (y : Pt) (hy : y ∈ highPoints B 6) (hd : TightFiveData.degreeExcess B y = 0)
    (k : Fin 8) (hcharge : ∀ j : Fin 8, excess B 3 (d.L j).val y = if j = k then 1 else 0)
    (i : Fin 13) :
    fixedCenter d.augmented (TightFiveGram.inverse 0) (d.highImage y) i =
      (15 - (d.t i : ℝ))/21 +
        (21 * (TightFiveData.entry B (d.L k).val i : ℝ) - (d.t i : ℝ) - 6)/63 := by
  have hlow (j : Fin 8) : d.highImage y j.castSucc = 3 + if j = k then (1 : ℝ) else 0 := by
    rw [d.high_image_low h j hy,hcharge,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hlast : d.highImage y (Fin.last 8) = 7 := by
    rw [d.high_image_last h hy,hd,Nat.cast_zero,add_zero]
  have hsum : (∑ j : Fin 8, d.highImage y j.castSucc) = 25 := by
    simp only [hlow,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hdot : (∑ j : Fin 8, d.augmented j.castSucc i * d.highImage y j.castSucc) =
      (d.t i : ℝ)*3 + (TightFiveData.entry B (d.L k).val i : ℝ) := by
    simp_rw [hlow,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib,← sum_mul,column_low_sum,sum_ite_eq',if_pos (mem_univ k),
      d.augmented_low]
    rw [TightFiveData.entry_cast]
  rw [fixedCenter_apply,inverse_bilinear,hdot,column_low_sum,column_last,hsum,hlast]
  exact unit_exception_scalar _ _

private theorem residual_scalar (t a b : ℝ)
    (ht : t = 4 ∨ t = 5) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (361/3969 : ℝ) ≤ (a - ((15-t)/21+(21*b-t-6)/63))^2 := by
  rcases ht with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- At low column count four or five, a unit-excess exception spends definite variance. -/
theorem unit_exception_sq_lower (d : TightFiveData B) (h : CoverData B) (hm : d.m = 0)
    (y : Pt) (hy : y ∈ highPoints B 6) (hd : TightFiveData.degreeExcess B y = 0)
    (k : Fin 8) (hcharge : ∀ j : Fin 8, excess B 3 (d.L j).val y = if j = k then 1 else 0)
    (i : Fin 13) (ht : d.t i = 4 ∨ d.t i = 5) :
    (361/3969 : ℝ) ≤ ((d.projection *ᵥ row B y) i)^2 := by
  have ht' : (d.t i : ℝ) = 4 ∨ (d.t i : ℝ) = 5 := by
    rcases ht with h4 | h5
    · exact Or.inl (by rw [h4,Nat.cast_ofNat])
    · exact Or.inr (by rw [h5,Nat.cast_ofNat])
  have hb : (TightFiveData.entry B (d.L k).val i : ℝ) = 0 ∨
      (TightFiveData.entry B (d.L k).val i : ℝ) = 1 := by
    rw [TightFiveData.entry_cast]
    exact row_binary B (d.L k).val i
  rw [projection,profile_zero d hm,fixedProjector_mulVec,Pi.sub_apply]
  change (361/3969 : ℝ) ≤
    (row B y i - fixedCenter d.augmented (TightFiveGram.inverse 0) (d.highImage y) i)^2
  rw [unit_exception_center_formula d h hm y hy hd k hcharge i]
  exact residual_scalar _ _ _ ht' (row_binary B y i) hb

end Cover54.TightFiveM0

namespace Cover54.TightFiveM0

open Finset Matrix
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open TightFiveData

variable {B : Blocks}

private theorem middle_population_arithmetic (e p r n : ℕ)
    (ht : e+p=2) (hc : r+n+e=40) (hr : r≤e+3*p) : 34≤n ∧ r≤6 := by omega

private theorem middle_population_total (h : CoverData B) :
    (exceptions B).card+(regular B).card+eta B 6=40 := by
  rw [show (exceptions B).card+(regular B).card=(highPoints B 6).card from
    card_sdiff_add_card_eq_card (regular_mem_high B)]
  exact high_card_add_excess B h

theorem middle_population (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6+positiveCount B 6 3=2) (hm : d.m=0) :
    (exceptions B).card+(regular B).card+eta B 6=40 ∧
      34≤(regular B).card ∧ (exceptions B).card≤6 := by
  have hh := middle_population_total h
  have hb := (d.exception_card_bounds h ht).2
  rw [hm,Nat.sub_zero,mul_comm _ 3] at hb
  exact ⟨hh,middle_population_arithmetic _ _ _ _ ht hh hb⟩

private theorem middle_column_split (d : TightFiveData B) (h : CoverData B) (i : Fin 13) :
    (∑ y ∈ regular B, row B y i)+(∑ y ∈ exceptions B, row B y i)=
      28-2*(d.t i : ℝ)+(d.s i : ℝ) := by
  rw [add_comm]
  exact (sum_sdiff (f := fun y : Pt => row B y i) (regular_mem_high B)).trans (d.high_column_sum h i)

theorem middle_s_le (d : TightFiveData B) (i : Fin 13) :
    d.s i≤positiveCount B 6 3 := by
  unfold TightFiveData.s
  calc
    _ ≤ ∑ _j ∈ singletonIndices B, (1 : ℕ) := sum_le_sum fun j _ => by
      unfold TightFiveData.entry
      split_ifs <;> decide
    _ = _ := by simp [d.singleton_card]

private theorem middle_bit_nonneg (x : ℝ) (h : x=0 ∨ x=1) : 0≤x := by
  rcases h with rfl|rfl <;> norm_num

private theorem middle_bit_le_one (x : ℝ) (h : x=0 ∨ x=1) : x≤1 := by
  rcases h with rfl|rfl <;> norm_num

private theorem middle_column_arithmetic (a c t s p r : ℝ)
    (ht : a+c=28-2*t+s) (hc₁ : 0≤c) (hc₂ : c≤r) (hs₁ : 0≤s) (hs₂ : s≤p) :
    28-2*t-r≤a ∧ a≤28-2*t+p := by constructor <;> linarith only [ht,hc₁,hc₂,hs₁,hs₂]

theorem middle_regular_count_bounds (d : TightFiveData B) (h : CoverData B) (i : Fin 13) :
    28-2*(d.t i : ℝ)-((exceptions B).card : ℝ) ≤ (∑ y ∈ regular B, row B y i) ∧
      (∑ y ∈ regular B, row B y i) ≤ 28-2*(d.t i : ℝ)+(positiveCount B 6 3 : ℝ) := by
  have hc₁ : (0 : ℝ)≤∑ y ∈ exceptions B, row B y i :=
    sum_nonneg fun y _ => middle_bit_nonneg _ (row_binary B y i)
  have hc₂ : (∑ y ∈ exceptions B, row B y i)≤((exceptions B).card : ℝ) := calc
    _ ≤ ∑ _y ∈ exceptions B, (1 : ℝ) := sum_le_sum fun y _ =>
      middle_bit_le_one _ (row_binary B y i)
    _ = _ := by simp
  exact middle_column_arithmetic _ _ _ _ _ _ (middle_column_split d h i)
    hc₁ hc₂ (Nat.cast_nonneg _) (Nat.cast_le.mpr (middle_s_le d i))

private def middleSingletonCharge (d : TightFiveData B) (y : Pt) : ℕ :=
  ∑ j ∈ singletonIndices B, excess B 3 (d.L j).val y

private def middleUnitExceptions (d : TightFiveData B) : Finset Pt :=
  (exceptions B).filter fun y => degreeExcess B y=0 ∧ middleSingletonCharge d y=1

private theorem middle_point_charge (a b : ℕ) (h : 1≤a+b) :
    2≤(a+b)+a+(if a=0 ∧ b=1 then 1 else 0) := by split_ifs <;> omega

private theorem middle_unit_count (d : TightFiveData B) (h : CoverData B) (hm : d.m=0) :
    2*(exceptions B).card≤2*eta B 6+3*positiveCount B 6 3+(middleUnitExceptions d).card := by
  have hs := sum_le_sum (s := exceptions B) (f := fun _ => (2 : ℕ))
    (g := fun y => (degreeExcess B y+middleSingletonCharge d y)+degreeExcess B y+
      (if degreeExcess B y=0 ∧ middleSingletonCharge d y=1 then 1 else 0))
    (fun y hy => middle_point_charge _ _ (d.exception_nonzero h hy))
  rw [sum_add_distrib,sum_add_distrib,show
    (∑ y ∈ exceptions B, (degreeExcess B y+middleSingletonCharge d y))=
      eta B 6+positiveCount B 6 3*(3-d.m) from d.exception_charge_sum,
    exception_degree_sum,hm,Nat.sub_zero,← sum_filter] at hs
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,Nat.mul_comm _ 2,middleUnitExceptions,
    mul_comm (positiveCount B 6 3) 3, two_mul, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs

private theorem middle_small_population (e p r n u : ℕ)
    (ht : e+p=2) (hc : r+n+e=40) (hr : r≤e+3*p) (hn : n<36)
    (hu : 2*r≤2*e+3*p+u) :
    (n=35 ∧ r≤5 ∧ 3≤u) ∨ (n=34 ∧ r≤6 ∧ 6≤u) := by omega

private theorem middle_large_population (r n e : ℕ) (hc : r+n+e=40) (hn : 36≤n) :
    r≤4 := by omega

private theorem middle_unit_witness (d : TightFiveData B) {y : Pt}
    (hy : y ∈ middleUnitExceptions d) :
    ∃ k : Fin 8, ∀ j : Fin 8, excess B 3 (d.L j).val y = if j=k then 1 else 0 := by
  classical
  let T := singletonIndices B
  let f := fun j : Fin 8 => excess B 3 (d.L j).val y
  have hs : (∑ j ∈ T, f j)=1 := (mem_filter.mp hy).2.2
  have hex : ∃ k ∈ T, f k≠0 := by
    by_contra hn
    push_neg at hn
    rw [sum_eq_zero hn] at hs
    exact (by decide : (0 : ℕ)≠1) hs
  obtain ⟨k,hk,hkpos⟩ := hex
  have hle : f k≤∑ j ∈ T, f j := single_le_sum (fun _ _ => Nat.zero_le _) hk
  have hfk : f k=1 := le_antisymm (hle.trans_eq hs) (Nat.pos_of_ne_zero hkpos)
  have hErase := sum_erase_add T f hk
  rw [hs,hfk] at hErase
  have hzero : (∑ j ∈ T.erase k, f j)=0 := Nat.add_right_cancel (show (∑ j ∈ T.erase k, f j)+1=0+1 from hErase)
  refine ⟨k,?_⟩
  intro j
  change f j = _
  by_cases hj : j=k
  · rwa [if_pos hj,hj]
  rw [if_neg hj]
  by_cases hm : j∈T
  · have hle' : f j≤∑ l ∈ T.erase k, f l :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj,hm⟩)
    exact Nat.eq_zero_of_le_zero (hle'.trans_eq hzero)
  · have htwin : positiveCount B 6 3≤j.val :=
      Nat.le_of_not_gt fun he => hm (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact d.twin_excess_zero htwin (mem_sdiff.mp (mem_filter.mp hy).1).1

private theorem middle_variance_column (d : TightFiveData B) (i : Fin 13) :
    fixedVariance (pointRows B (regular B)) d.center i =
      (∑ y ∈ regular B, row B y i)*(1-2*d.center i)+((regular B).card : ℝ)*(d.center i)^2 := by
  rw [fixedVariance_eq_column_total _ _ _ (fun y => row_binary B y.val i), Fintype.card_coe]
  change (∑ y : ↥(regular B), row B y.val i)*_+_ = _
  rw [sum_coe_sort (regular B) (fun y => row B y i)]

private theorem middle_regular_image (d : TightFiveData B) (h : CoverData B) {y : Pt}
    (hy : y ∈ regular B) : d.highImage y = TightFiveGram.rhs := by
  have hyh := regular_mem_high B hy
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hz : degreeExcess B y=0 := by simp [degreeExcess,regular_degree B 6 3 hy]
    rw [d.high_image_last h hyh,hz]
    change (7 : ℝ)+(↑(0 : ℕ) : ℝ) = (↑(TightFiveGram.rhsInt (Fin.last 8)) : ℝ)
    have he : TightFiveGram.rhsInt (Fin.last 8)=7 := by decide
    rw [he]
    norm_num
  · have hz : excess B 3 (d.L k).val y=0 :=
      by simp [excess,(mem_filter.mp hy).2.2 (d.L k)]
    rw [d.high_image_low h k hyh,hz]
    change (3 : ℝ)+(↑(0 : ℕ) : ℝ) = (↑(TightFiveGram.rhsInt k.castSucc) : ℝ)
    have he : ∀ k : Fin 8, TightFiveGram.rhsInt k.castSucc=3 := by decide
    rw [he]
    norm_num

private theorem middle_uniform_upper (d : TightFiveData B) (h : CoverData B) (i : Fin 13)
    (hUnit : ∀ y ∈ middleUnitExceptions d,
      (361/3969 : ℝ) ≤ ((d.projection *ᵥ row B y) i)^2) :
    fixedVariance (pointRows B (regular B)) d.center i+
        ((middleUnitExceptions d).card : ℝ)*(361/3969) ≤ 34*d.projection i i := by
  let w (y : Pt) := ((d.projection *ᵥ row B y) i)^2
  have he (y : Pt) (hy : y ∈ middleUnitExceptions d) :
      y ∈ highPoints B 6 ∧ y ∉ regular B ∧ degreeExcess B y=0 := by
    obtain ⟨hex,hz,_⟩ := mem_filter.mp hy
    exact ⟨(mem_sdiff.mp hex).1,(mem_sdiff.mp hex).2,hz⟩
  have hreg : regular B ⊆ degreeSeven B :=
    fun y hy => mem_filter.mpr ⟨regular_mem_high B hy,regular_degree B 6 3 hy⟩
  have he1 : middleUnitExceptions d ⊆ degreeSeven B := by
    intro y hy
    obtain ⟨hyh,_,hz⟩ := he y hy
    exact mem_filter.mpr ⟨hyh,by rw [high_degree_eq h hyh,hz,add_zero]⟩
  have hdis : Disjoint (regular B) (middleUnitExceptions d) :=
    disjoint_left.mpr fun y hy₁ hy₂ => (he y hy₂).2.1 hy₁
  have hFsum : (∑ y ∈ regular B, w y)=fixedVariance (pointRows B (regular B)) d.center i := by
    rw [← sum_coe_sort (regular B) w]
    unfold fixedVariance
    apply sum_congr rfl
    intro y _
    have hproj : d.projection *ᵥ row B y.val = row B y.val - d.center := by
      unfold TightFiveData.projection TightFiveData.center
      rw [fixedProjector_mulVec]
      change row B y.val - fixedCenter _ _ (d.highImage y.val) = _
      rw [middle_regular_image d h y.property]
    change ((d.projection *ᵥ row B y.val) i)^2=(row B y.val i-d.center i)^2
    rw [hproj]
    rfl
  have hEsum : ((middleUnitExceptions d).card : ℝ)*(361/3969) ≤
      ∑ y ∈ middleUnitExceptions d, w y := calc
    _ = ∑ _y ∈ middleUnitExceptions d, (361/3969 : ℝ) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hUnit
  have hu := ((d.uniform_bounds h).2.2 i).2
  change (∑ y : ↥(degreeSeven B), w y.val)≤_ at hu
  rw [sum_coe_sort (degreeSeven B) w] at hu
  calc
    _ ≤ (∑ y ∈ regular B, w y)+(∑ y ∈ middleUnitExceptions d, w y) := by
      rw [hFsum]
      exact add_le_add_left hEsum _
    _ = ∑ y ∈ regular B ∪ middleUnitExceptions d, w y := (sum_union hdis).symm
    _ ≤ ∑ y ∈ degreeSeven B, w y :=
      sum_le_sum_of_subset_of_nonneg (union_subset hreg he1) (fun y _ _ => sq_nonneg _)
    _ ≤ _ := hu

private theorem middle_variance_impossible
    (t n r a q g v b : ℝ) (ht : t=4 ∨ t=5)
    (hcounts : (36≤n ∧ r≤4 ∧ b=0) ∨ (n=35 ∧ r≤5 ∧ 3≤b) ∨ (n=34 ∧ r≤6 ∧ 6≤b))
    (ha₀ : 28-2*t-r≤a) (ha₁ : a≤28-2*t+2)
    (hv : v=a*(1-2*g)+n*g^2) (hg : g=(15-t)/21) (hq : q=(t^2-9*t+36)/63)
    (hu : v+b*(361/3969)≤34*q) : False := by
  rcases ht with rfl|rfl
  all_goals
    rw [hg] at hv
    rw [hq] at hu
    norm_num at hv hu ha₀ ha₁
    rcases hcounts with ⟨hn,hr,hb⟩|⟨hn,hr,hb⟩|⟨hn,hr,hb⟩
    all_goals linarith only [ha₀,ha₁,hv,hu,hn,hr,hb]

/-- Column counts four and five exceed the variance budget. -/
theorem no_middle_column (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6+positiveCount B 6 3=2) (hm : d.m=0) (i : Fin 13) :
    ¬(d.t i=4 ∨ d.t i=5) := by
  intro hbad
  have hq := projection_formula d hm i
  have hg := center_formula d hm i
  have ht' : (d.t i : ℝ)=4 ∨ (d.t i : ℝ)=5 :=
    hbad.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  obtain ⟨ha₀,ha₁⟩ := middle_regular_count_bounds d h i
  have ha₂ := ha₁.trans (add_le_add_left (Nat.cast_le.mpr d.p_le) _)
  have hv := middle_variance_column d i
  have hc := middle_population_total h
  by_cases hn : 36≤(regular B).card
  · have hr := middle_large_population _ _ _ hc hn
    have hh : (36 : ℝ)≤((regular B).card : ℝ) ∧ ((exceptions B).card : ℝ)≤4 ∧
        (0 : ℝ)=0 := ⟨Nat.cast_le.mpr hn,Nat.cast_le.mpr hr,rfl⟩
    apply middle_variance_impossible _ _ _ _ _ _ _ 0 ht' (Or.inl hh) ha₀ ha₂ hv hg hq
    simpa only [zero_mul,add_zero] using (d.normal_bounds h i).2
  · have hb := (d.exception_card_bounds h ht).2
    rw [hm,Nat.sub_zero,mul_comm _ 3] at hb
    have hs := middle_small_population _ _ _ _ _ ht hc hb (not_le.mp hn) (middle_unit_count d h hm)
    have hs' := hs.imp (fun ⟨hn',hr,he⟩ =>
        show ((regular B).card : ℝ)=35 ∧ ((exceptions B).card : ℝ)≤5 ∧
            (3 : ℝ)≤((middleUnitExceptions d).card : ℝ) from
          ⟨by rw [hn']; rfl,Nat.cast_le.mpr hr,Nat.cast_le.mpr he⟩)
      (fun ⟨hn',hr,he⟩ =>
        show ((regular B).card : ℝ)=34 ∧ ((exceptions B).card : ℝ)≤6 ∧
            (6 : ℝ)≤((middleUnitExceptions d).card : ℝ) from
          ⟨by rw [hn']; rfl,Nat.cast_le.mpr hr,Nat.cast_le.mpr he⟩)
    have hUnit (y : Pt) (hy : y ∈ middleUnitExceptions d) :
        (361/3969 : ℝ) ≤ ((d.projection *ᵥ row B y) i)^2 := by
      obtain ⟨k,hk⟩ := middle_unit_witness d hy
      exact unit_exception_sq_lower d h hm y (mem_sdiff.mp (mem_filter.mp hy).1).1
        (mem_filter.mp hy).2.1 k hk i hbad
    exact middle_variance_impossible _ _ _ _ _ _ _ _ ht' (Or.inr hs') ha₀ ha₂ hv hg hq
      (middle_uniform_upper d h i hUnit)

end Cover54.TightFiveM0

namespace Cover54.TightFiveM0

open Finset
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open TightFiveData

theorem entry_sum_degree (B : Blocks) (x : Pt) :
    (∑ i, entry B x i) = indexedDegree B x := by
  simp only [entry,indexedDegree,card_eq_sum_ones,sum_filter]

theorem weighted_entry_sum {B : Blocks} (d : TightFiveData B) (x : Pt) :
    (∑ i, d.t i * entry B x i) = ∑ j, indexedSubsetDegree B {(d.L j).val,x} := by
  simp only [t,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [entry,indexedSubsetDegree,card_eq_sum_ones,sum_filter,
    insert_subset_iff,singleton_subset_iff]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hlo : (d.L j).val ∈ B i <;> by_cases hx : x ∈ B i <;> simp [hlo,hx]

private def omissionColumns (B : Blocks) (x : Pt) : Finset (Fin 13) :=
  univ.filter fun i => x ∈ B i

private def omissionColumnsAt {B : Blocks} (d : TightFiveData B)
    (x : Pt) (v : ℕ) : Finset (Fin 13) :=
  (univ.filter (fun i => d.t i=v)).filter fun i => x ∈ B i

private theorem omission_score_sum {B : Blocks} (d : TightFiveData B) (x : Pt) :
    (∑ i ∈ omissionColumns B x, d.t i) = ∑ j, indexedSubsetDegree B {(d.L j).val,x} := by
  rw [← weighted_entry_sum d x]
  simp only [omissionColumns,sum_filter,entry]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hx : x ∈ B i <;> simp [hx]

private theorem omission_column_counts {B : Blocks} (d : TightFiveData B) (x : Pt)
    (hsupp : ∀ i, d.t i=0 ∨ d.t i=3 ∨ d.t i=6) :
    (omissionColumnsAt d x 0).card + (omissionColumnsAt d x 3).card +
        (omissionColumnsAt d x 6).card = indexedDegree B x ∧
    3*(omissionColumnsAt d x 3).card+6*(omissionColumnsAt d x 6).card =
        ∑ j, indexedSubsetDegree B {(d.L j).val,x} := by
  let U := omissionColumns B x
  have hfilter (v : ℕ) :
      U.filter (fun i => d.t i=v) = omissionColumnsAt d x v := by
    ext i
    simp [U,omissionColumns,omissionColumnsAt,and_comm]
  have hcard : U.card=indexedDegree B x := rfl
  have hone (i : Fin 13) :
      (if d.t i=0 then (1 : ℕ) else 0) + (if d.t i=3 then 1 else 0) +
        (if d.t i=6 then 1 else 0)=1 := by
    rcases hsupp i with hi | hi | hi <;> simp [hi]
  have hweight (i : Fin 13) :
      (if d.t i=3 then (3 : ℕ) else 0)+(if d.t i=6 then 6 else 0)=d.t i := by
    rcases hsupp i with hi | hi | hi <;> simp [hi]
  constructor
  · have hh := sum_congr (show U = U from rfl) (fun i _ => hone i)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
      ← card_eq_sum_ones,← card_eq_sum_ones,← card_eq_sum_ones,← card_eq_sum_ones] at hh
    simpa only [hfilter,hcard] using hh
  · have hh := sum_congr (show U = U from rfl) (fun i _ => hweight i)
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul,hfilter,hfilter,omission_score_sum] at hh
    simpa only [Nat.mul_comm] using hh

private theorem omission_low_score {B : Blocks} (d : TightFiveData B) (hm : d.m=0)
    (j : Fin 8) : (∑ k, indexedSubsetDegree B {(d.L k).val,(d.L j).val})=27 := by
  have hp (k : Fin 8) :
      indexedSubsetDegree B {(d.L k).val,(d.L j).val} =
        3 + if k=j then (3 : ℕ) else 0 := by
    by_cases hkj : k=j
    · subst k
      simp [pair_self,low_degree]
    · simp [d.low_pair k j hkj,hm,hkj]
  simp_rw [hp,sum_add_distrib]
  simp

private theorem omission_zero_entry {B : Blocks} (d : TightFiveData B)
    {i : Fin 13} {j : Fin 8} (hi : d.t i=0) : (d.L j).val ∉ B i := by
  intro hm
  have hh : entry B (d.L j).val i≤d.t i :=
    single_le_sum (f := fun k => entry B (d.L k).val i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [hi] at hh
  simp [entry,hm] at hh

private theorem omission_low_scalar (k3 k6 : ℕ) (h₁ : 0+k3+k6=6)
    (h₂ : 3*k3+6*k6=27) : k6=3 := by omega

private theorem omission_low_count_six {B : Blocks} (d : TightFiveData B) (hm : d.m=0)
    (hsupp : ∀ i, d.t i=0 ∨ d.t i=3 ∨ d.t i=6) (j : Fin 8) :
    (omissionColumnsAt d (d.L j).val 6).card=3 := by
  have hz : omissionColumnsAt d (d.L j).val 0=∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro i hi
    have ht : d.t i=0 := (mem_filter.mp (mem_filter.mp hi).1).2
    exact omission_zero_entry d ht (mem_filter.mp hi).2
  obtain ⟨h₁,h₂⟩ := omission_column_counts d (d.L j).val hsupp
  rw [hz,card_empty,low_degree] at h₁
  rw [omission_low_score d hm j] at h₂
  exact omission_low_scalar _ _ h₁ h₂

private theorem omission_two_units (a b : ℕ) (ha : 1≤a) (hb : 1≤b) (h : a+b=2) :
    a=1 := by omega

private theorem omission_exception_degree_eight {B : Blocks} (d : TightFiveData B)
    (h : CoverData B) (he : eta B 6=2) (hp : positiveCount B 6 3=0)
    (hr : (exceptions B).card=2) :
    ∃ z ∈ exceptions B, indexedDegree B z=8 := by
  classical
  obtain ⟨z,w,hn,hE⟩ := card_eq_two.mp hr
  have hz : z∈exceptions B := hE.symm ▸ mem_insert_self z {w}
  have hw : w∈exceptions B := hE.symm ▸ mem_insert_of_mem (mem_singleton_self w)
  have hpos (y : Pt) (hy : y∈exceptions B) : 1≤degreeExcess B y := by
    have hs : singletonIndices B=∅ := by simp [singletonIndices,hp]
    simpa only [hs,sum_empty,add_zero] using d.exception_nonzero h hy
  have hs := exception_degree_sum B
  rw [he,hE,sum_insert (not_mem_singleton.mpr hn),sum_singleton] at hs
  have hed := omission_two_units _ _ (hpos z hz) (hpos w hw) hs
  refine ⟨z,hz,?_⟩
  rw [high_degree_eq h (mem_sdiff.mp hz).1,hed]

private theorem omission_high_scalar (k0 k3 k6 : ℕ) (h₀ : k0≤1)
    (h₁ : k0+k3+k6=8) (h₂ : 3*k3+6*k6=24) : k6≤1 := by omega

private theorem omission_high_count_six {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hp : positiveCount B 6 3=0)
    (hc0 : ((univ : Finset (Fin 13)).filter (fun i => d.t i=0)).card=1)
    (hsupp : ∀ i, d.t i=0 ∨ d.t i=3 ∨ d.t i=6)
    {z : Pt} (hz : z∈highPoints B 6) (hd : indexedDegree B z=8) :
    (omissionColumnsAt d z 6).card≤1 := by
  have h0 : (omissionColumnsAt d z 0).card≤1 :=
    (card_filter_le _ _).trans_eq hc0
  have hscore : (∑ k, indexedSubsetDegree B {(d.L k).val,z})=24 := by
    have hh (k : Fin 8) : indexedSubsetDegree B {(d.L k).val,z}=3 := by
      apply d.twin_high_pair h _ hz
      rw [hp]
      exact Nat.zero_le _
    simp [hh]
  obtain ⟨h₁,h₂⟩ := omission_column_counts d z hsupp
  rw [hd] at h₁
  rw [hscore] at h₂
  exact omission_high_scalar _ _ _ h0 h₁ h₂

private theorem omission_choose_column (S : Finset (Fin 13)) (hn : S.Nonempty) (P : Fin 13 → Prop)
    [DecidablePred P] (hle : (S.filter P).card≤1) :
    ∃ c∈S, ∀ i∈S.erase c, ¬ P i := by
  rcases (S.filter P).eq_empty_or_nonempty with hE | ⟨c,hc⟩
  · obtain ⟨c,hc⟩ := hn
    refine ⟨c,hc,fun i hi hpi => ?_⟩
    have hh := mem_filter.mpr ⟨(mem_erase.mp hi).2,hpi⟩
    rw [hE] at hh
    exact not_mem_empty i hh
  · refine ⟨c,(mem_filter.mp hc).1,fun i hi hpi => ?_⟩
    exact (mem_erase.mp hi).1 ((card_le_one.mp hle) i
      (mem_filter.mpr ⟨(mem_erase.mp hi).2,hpi⟩) c hc)

private theorem omission_two_of_eight (a : ℕ) (h : 6+a=8) : 1<a := by omega

private theorem omission_pair_of_column {B : Blocks} (d : TightFiveData B) (c : Fin 13)
    (hc : d.t c=6) :
    ∃ j k : Fin 8, j≠k ∧ (d.L j).val∉B c ∧ (d.L k).val∉B c := by
  let S := (univ : Finset (Fin 8)).filter (fun j => (d.L j).val ∉ B c)
  have ha : ((univ : Finset (Fin 8)).filter (fun j => (d.L j).val∈B c)).card = d.t c := by
    simp only [t,entry,card_eq_sum_ones,sum_filter]
  have hh := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Fin 8))) (p := fun j => (d.L j).val ∈ B c)
  rw [ha,hc,card_univ,Fintype.card_fin] at hh
  obtain ⟨j,hj,k,hk,hn⟩ := one_lt_card.mp (omission_two_of_eight S.card hh)
  exact ⟨j,k,hn,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩

private theorem omission_erase_exact {B : Blocks} (d : TightFiveData B)
    (C : Finset (Fin 13)) (hC : C = univ.filter (fun i => d.t i=6))
    (hcC : C.card=4) {c : Fin 13} (hc : c∈C)
    {x : Pt} (hx : x∉B c) (hcount : (omissionColumnsAt d x 6).card=3) :
    omissionColumnsAt d x 6=C.erase c := by
  apply eq_of_subset_of_card_le
  · intro i hi
    have hn : i≠c := fun he => hx (he ▸ (mem_filter.mp hi).2)
    exact mem_erase.mpr ⟨hn,hC.symm ▸ (mem_filter.mp hi).1⟩
  · rw [hcount,card_erase_of_mem hc,hcC]

/-- In the last histogram, the two low supports omitting the chosen column
meet only in the three other six-columns. Their exceptional companion meets none. -/
theorem block_omission_impossible {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hm : d.m=0) (he : eta B 6=2) (hp : positiveCount B 6 3=0)
    (hr : (exceptions B).card=2)
    (hc0 : ((univ : Finset (Fin 13)).filter (fun i => d.t i=0)).card=1)
    (hc6 : ((univ : Finset (Fin 13)).filter (fun i => d.t i=6)).card=4)
    (hsupp : ∀ i, d.t i=0 ∨ d.t i=3 ∨ d.t i=6) : False := by
  classical
  let C := (univ : Finset (Fin 13)).filter (fun i => d.t i=6)
  have hCc : C.card=4 := hc6
  have hCn : C.Nonempty := card_pos.mp (by rw [hCc]; decide)
  obtain ⟨z,hz,hdeg⟩ := omission_exception_degree_eight d h he hp hr
  have hzH : z∈highPoints B 6 := (mem_sdiff.mp hz).1
  have hz6 : (C.filter (fun i => z∈B i)).card≤1 :=
    omission_high_count_six d h hp hc0 hsupp hzH hdeg
  obtain ⟨c,hc,havoid⟩ := omission_choose_column C hCn (fun i => z∈B i) hz6
  have hct : d.t c=6 := (mem_filter.mp hc).2
  obtain ⟨j,k,hjk,hj,hk⟩ := omission_pair_of_column d c hct
  let x := (d.L j).val
  let y := (d.L k).val
  have hxy : x≠y := fun heq => hjk (d.distinct (congrArg (row B) heq))
  have hxz : x≠z := low_ne_high B 6 (d.L j) hzH
  have hyz : y≠z := low_ne_high B 6 (d.L k) hzH
  have hX : omissionColumnsAt d x 6=C.erase c :=
    omission_erase_exact d C rfl hCc hc hj (omission_low_count_six d hm hsupp j)
  have hY : omissionColumnsAt d y 6=C.erase c :=
    omission_erase_exact d C rfl hCc hc hk (omission_low_count_six d hm hsupp k)
  let M := univ.filter fun i : Fin 13 => ({x,y} : Finset Pt) ⊆ B i
  have hMc : M.card=3 := by
    change indexedSubsetDegree B {(d.L j).val,(d.L k).val}=3
    simpa [hm] using d.low_pair j k hjk
  have hM : C.erase c=M := by
    apply eq_of_subset_of_card_le
    · intro i hi
      have hxi : i∈omissionColumnsAt d x 6 := hX.symm ▸ hi
      have hyi : i∈omissionColumnsAt d y 6 := hY.symm ▸ hi
      exact mem_filter.mpr ⟨mem_univ _,insert_subset_iff.mpr
        ⟨(mem_filter.mp hxi).2,singleton_subset_iff.mpr (mem_filter.mp hyi).2⟩⟩
    · rw [hMc,card_erase_of_mem hc,hCc]
  have hcard : ({x,y,z} : Finset Pt).card=3 := by
    rw [card_insert_of_not_mem (by simp [hxy,hxz]),card_pair hyz]
  obtain ⟨i,hi⟩ := h.covers {x,y,z} hcard
  have hin : i∈M := by
    refine mem_filter.mpr ⟨mem_univ _,insert_subset_iff.mpr ⟨hi (by simp),?_⟩⟩
    exact singleton_subset_iff.mpr (hi (by simp))
  exact havoid i (hM.symm ▸ hin) (hi (by simp))

end Cover54.TightFiveM0

namespace Cover54.TightFiveM0

open Finset Matrix
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open TightFiveData


private def levels : Finset ℕ := {0,1,2,3,6,7,8}

private def columnFibre (t : Fin 13 → ℕ) (v : ℕ) : Finset (Fin 13) :=
  univ.filter (fun i => t i = v)

private def columnCount (t : Fin 13 → ℕ) (v : ℕ) : ℕ := (columnFibre t v).card

private theorem entry_le_one (B : Blocks) (x : Pt) (i : Fin 13) : entry B x i ≤ 1 := by
  unfold entry
  split_ifs <;> decide

private theorem column_type (t : ℕ) (h : t ≤ 8) (h4 : t ≠ 4) (h5 : t ≠ 5) :
    t ∈ levels := by
  have hv : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=6 ∨ t=7 ∨ t=8 := by omega
  simpa only [levels,mem_insert,mem_singleton] using hv

private theorem t_le_eight {B : Blocks} (d : TightFiveData B) (i : Fin 13) :
    d.t i ≤ 8 := calc
  _ ≤ ∑ _j : Fin 8, (1 : ℕ) := sum_le_sum (fun j _ => entry_le_one B (d.L j).val i)
  _ = 8 := by simp

private theorem grouped_column_sum (t : Fin 13 → ℕ) (ht : ∀ i, t i ∈ levels)
    (w : ℕ → ℕ) (f : Fin 13 → ℕ) :
    (∑ i, w (t i) * f i) = ∑ v ∈ levels, w v * ∑ i ∈ columnFibre t v, f i := by
  calc
    _ = ∑ v ∈ levels, ∑ i ∈ columnFibre t v, w (t i) * f i :=
      (sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 13))) (t := levels)
        (g := t) (fun i _ => ht i) (fun i => w (t i) * f i)).symm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

private theorem sum_levels (f : ℕ → ℕ) :
    (∑ v ∈ levels, f v) = f 0 + f 1 + f 2 + f 3 + f 6 + f 7 + f 8 := by
  unfold levels
  rw [sum_insert (by decide : (0 : ℕ) ∉ ({1,2,3,6,7,8} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2,3,6,7,8} : Finset ℕ)),
      sum_insert (by decide : (2 : ℕ) ∉ ({3,6,7,8} : Finset ℕ)),
      sum_insert (by decide : (3 : ℕ) ∉ ({6,7,8} : Finset ℕ)),
      sum_insert (by decide : (6 : ℕ) ∉ ({7,8} : Finset ℕ)),
      sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)),sum_singleton]
  ac_rfl

private theorem weighted_column_counts (t : Fin 13 → ℕ) (ht : ∀ i, t i ∈ levels)
    (w : ℕ → ℕ) :
    (∑ i, w (t i)) =
      w 0*columnCount t 0 + w 1*columnCount t 1 + w 2*columnCount t 2 +
      w 3*columnCount t 3 + w 6*columnCount t 6 + w 7*columnCount t 7 +
      w 8*columnCount t 8 := by
  have hh := grouped_column_sum t ht w (fun _ => 1)
  rw [sum_levels] at hh
  simpa only [mul_one,sum_const,Nat.nsmul_eq_mul,columnCount] using hh

private def histogramA (t : Fin 13 → ℕ) : Prop :=
  columnCount t 0=0 ∧ columnCount t 1=1 ∧ columnCount t 2=0 ∧ columnCount t 3=9 ∧
    columnCount t 6=1 ∧ columnCount t 7=2 ∧ columnCount t 8=0

private def histogramB (t : Fin 13 → ℕ) : Prop :=
  columnCount t 0=0 ∧ columnCount t 1=0 ∧ columnCount t 2=2 ∧ columnCount t 3=8 ∧
    columnCount t 6=2 ∧ columnCount t 7=0 ∧ columnCount t 8=1

private def histogramC (t : Fin 13 → ℕ) : Prop :=
  columnCount t 0=1 ∧ columnCount t 1=0 ∧ columnCount t 2=0 ∧ columnCount t 3=8 ∧
    columnCount t 6=4 ∧ columnCount t 7=0 ∧ columnCount t 8=0

private theorem histogram_arithmetic (a b c d e f g : ℕ)
    (h₀ : a+b+c+d+e+f+g=13) (h₁ : b+2*c+3*d+6*e+7*f+8*g=48)
    (h₂ : b+4*c+9*d+36*e+49*f+64*g=216) :
    (a=0 ∧ b=1 ∧ c=0 ∧ d=9 ∧ e=1 ∧ f=2 ∧ g=0) ∨
    (a=0 ∧ b=0 ∧ c=2 ∧ d=8 ∧ e=2 ∧ f=0 ∧ g=1) ∨
    (a=1 ∧ b=0 ∧ c=0 ∧ d=8 ∧ e=4 ∧ f=0 ∧ g=0) := by
  have ha : a≤5 := by omega
  have he : e≤4 := by omega
  have hf : f≤2 := by omega
  have hg : g≤1 := by omega
  interval_cases g <;> interval_cases f <;> interval_cases e <;> interval_cases a <;> omega

private theorem classify_histogram (t : Fin 13 → ℕ) (ht : ∀ i, t i ∈ levels)
    (h₁ : (∑ i, t i)=48) (h₂ : (∑ i, (t i)^2)=216) :
    histogramA t ∨ histogramB t ∨ histogramC t := by
  have hc := (weighted_column_counts t ht (fun _ => 1)).symm
  have hw := (weighted_column_counts t ht id).symm
  have hq := (weighted_column_counts t ht (fun v => v^2)).symm
  simp only [id_eq] at hw
  rw [h₁] at hw
  rw [h₂] at hq
  have hn : columnCount t 0 + columnCount t 1 + columnCount t 2 + columnCount t 3 +
      columnCount t 6 + columnCount t 7 + columnCount t 8 = 13 := by simpa using hc
  exact histogram_arithmetic _ _ _ _ _ _ _ hn (by simpa using hw) (by simpa using hq)

private def rowCount (B : Blocks) (x : Pt) (t : Fin 13 → ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ columnFibre t v, entry B x i

private theorem rowCount_le (B : Blocks) (x : Pt) (t : Fin 13 → ℕ) (v : ℕ) :
    rowCount B x t v ≤ columnCount t v := calc
  _ ≤ ∑ i ∈ columnFibre t v, (1 : ℕ) :=
    sum_le_sum (fun i _ => entry_le_one B x i)
  _ = _ := by simp [columnCount]

private theorem weighted_row_counts (B : Blocks) (x : Pt) (t : Fin 13 → ℕ)
    (ht : ∀ i, t i ∈ levels) (w : ℕ → ℕ) :
    (∑ i, w (t i) * entry B x i) =
      w 0*rowCount B x t 0 + w 1*rowCount B x t 1 + w 2*rowCount B x t 2 +
      w 3*rowCount B x t 3 + w 6*rowCount B x t 6 + w 7*rowCount B x t 7 +
      w 8*rowCount B x t 8 := by
  have hh := grouped_column_sum t ht w (entry B x)
  rwa [sum_levels] at hh

private theorem rowA_arithmetic (k1 k3 k6 k7 : ℕ)
    (h6 : k6≤1)
    (hn : k1+k3+k6+k7=7) (hs : k1+3*k3+6*k6+7*k7=24) : k6=1 := by omega

private theorem rowB_arithmetic (k2 k3 k6 k8 : ℕ)
    (h2 : k2≤2) (h8 : k8≤1)
    (hn : k2+k3+k6+k8=7) (hs : 2*k2+3*k3+6*k6+8*k8=24) : k2=2*k8 := by omega

private theorem columnA_forced (B : Blocks) (x : Pt) (t : Fin 13 → ℕ)
    (ht : ∀ i, t i ∈ levels) (hA : histogramA t)
    (hn : (∑ i, entry B x i)=7) (hs : (∑ i, t i*entry B x i)=24) :
    rowCount B x t 6=1 := by
  obtain ⟨h₀,_,h₂,_,h₆,_,h₈⟩ := hA
  have hle := rowCount_le B x t
  have z0 := Nat.eq_zero_of_le_zero ((hle 0).trans_eq h₀)
  have z2 := Nat.eq_zero_of_le_zero ((hle 2).trans_eq h₂)
  have z8 := Nat.eq_zero_of_le_zero ((hle 8).trans_eq h₈)
  have hc := (weighted_row_counts B x t ht (fun v => (1 : ℕ))).symm
  have hw := (weighted_row_counts B x t ht id).symm
  apply rowA_arithmetic _ _ _ _ ((hle 6).trans_eq h₆)
  · simpa [z0,z2,z8,hn] using hc
  · simpa [z0,z2,z8,hs] using hw

private theorem columnB_forced (B : Blocks) (x : Pt) (t : Fin 13 → ℕ)
    (ht : ∀ i, t i ∈ levels) (hB : histogramB t)
    (hn : (∑ i, entry B x i)=7) (hs : (∑ i, t i*entry B x i)=24) :
    rowCount B x t 2=2*rowCount B x t 8 := by
  obtain ⟨h₀,h₁,h₂,_,_,h₇,h₈⟩ := hB
  have hle := rowCount_le B x t
  have z0 := Nat.eq_zero_of_le_zero ((hle 0).trans_eq h₀)
  have z1 := Nat.eq_zero_of_le_zero ((hle 1).trans_eq h₁)
  have z7 := Nat.eq_zero_of_le_zero ((hle 7).trans_eq h₇)
  have hc := (weighted_row_counts B x t ht (fun v => (1 : ℕ))).symm
  have hw := (weighted_row_counts B x t ht id).symm
  apply rowB_arithmetic _ _ _ _ ((hle 2).trans_eq h₂) ((hle 8).trans_eq h₈)
  · simpa [z0,z1,z7,hn] using hc
  · simpa [z0,z1,z7,hs] using hw

/-- A regular column count is a sum over the actual points in the regular set. -/
private def regularColumn (B : Blocks) (i : Fin 13) : ℕ := ∑ x ∈ regular B, entry B x i

private theorem regularColumn_cast (B : Blocks) (i : Fin 13) :
    (regularColumn B i : ℝ) = ∑ x ∈ regular B, row B x i := by
  simp only [regularColumn,Nat.cast_sum,entry_cast]

private theorem unique_column {t : Fin 13 → ℕ} {v : ℕ} (h : columnCount t v=1) :
    ∃ i : Fin 13, columnFibre t v={i} ∧ t i=v := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have hm : i ∈ columnFibre t v := hi.symm ▸ mem_singleton_self i
  exact ⟨i,hi,(mem_filter.mp hm).2⟩

private theorem caseA_count_arithmetic (n a p : ℝ)
    (hn : 34≤n) (ha : a=n) (hp : p≤2) (hu : a≤28-2*6+p) : False := by linarith

private theorem caseA_impossible {B : Blocks} (d : TightFiveData B)
    (ht : ∀ i, d.t i ∈ levels) (hA : histogramA d.t)
    (hn : 34≤(regular B).card)
    (hupper : ∀ i, (regularColumn B i : ℝ)≤28-2*(d.t i : ℝ)+(positiveCount B 6 3 : ℝ))
    (hregular : ∀ x ∈ regular B, (∑ i, entry B x i)=7 ∧ (∑ i, d.t i*entry B x i)=24) : False := by
  obtain ⟨i,hi,hti⟩ := unique_column hA.2.2.2.2.1
  have hh (x : Pt) (hx : x ∈ regular B) : entry B x i=1 := by
    have hh := columnA_forced B x d.t ht hA (hregular x hx).1 (hregular x hx).2
    simpa only [rowCount,hi,sum_singleton] using hh
  have ha : regularColumn B i=(regular B).card := by
    unfold regularColumn
    rw [sum_congr rfl hh,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have hu := hupper i
  rw [hti,Nat.cast_ofNat] at hu
  exact caseA_count_arithmetic _ _ _ (Nat.cast_le.mpr hn)
    (congrArg (fun a : ℕ => (a : ℝ)) ha) (Nat.cast_le.mpr d.p_le) hu

private theorem caseB_upper (a p : ℝ) (hp : p≤2) (ha : a≤28-2*8+p) : a≤14 := by linarith
private theorem caseB_lower (a r : ℝ) (hr : r≤6) (ha : 28-2*2-r≤a) : 18≤a := by linarith
private theorem caseB_count_arithmetic (a b : ℕ) (ha : 36≤a) (hb : b≤14) (he : a=2*b) :
    False := by omega

private theorem caseB_impossible {B : Blocks} (d : TightFiveData B)
    (ht : ∀ i, d.t i ∈ levels) (hB : histogramB d.t)
    (hr : (exceptions B).card≤6)
    (hbound : ∀ i, 28-2*(d.t i : ℝ)-((exceptions B).card : ℝ)≤(regularColumn B i : ℝ) ∧
      (regularColumn B i : ℝ)≤28-2*(d.t i : ℝ)+(positiveCount B 6 3 : ℝ))
    (hregular : ∀ x ∈ regular B, (∑ i, entry B x i)=7 ∧ (∑ i, d.t i*entry B x i)=24) : False := by
  obtain ⟨i8,hi8,hti8⟩ := unique_column hB.2.2.2.2.2.2
  have hh (x : Pt) (hx : x ∈ regular B) :
      rowCount B x d.t 2 = 2*entry B x i8 := by
    have hx' := columnB_forced B x d.t ht hB (hregular x hx).1 (hregular x hx).2
    simpa only [rowCount,hi8,sum_singleton] using hx'
  have he : (∑ i ∈ columnFibre d.t 2, regularColumn B i)=2*regularColumn B i8 := by
    change (∑ i ∈ columnFibre d.t 2, ∑ x ∈ regular B, entry B x i) = _
    rw [sum_comm]
    change (∑ x ∈ regular B, rowCount B x d.t 2)=_
    rw [sum_congr rfl hh,← mul_sum]
    rfl
  have hu := (hbound i8).2
  rw [hti8,Nat.cast_ofNat] at hu
  have hu' : regularColumn B i8≤14 :=
    Nat.cast_le.mp (caseB_upper _ _ (Nat.cast_le.mpr d.p_le) hu)
  have hl (i : Fin 13) (hi : i ∈ columnFibre d.t 2) : 18≤regularColumn B i := by
    have hi' : d.t i=2 := (mem_filter.mp hi).2
    have hL := (hbound i).1
    rw [hi',Nat.cast_ofNat] at hL
    exact Nat.cast_le.mp (caseB_lower _ _ (Nat.cast_le.mpr hr) hL)
  have hsum := sum_le_sum hl
  rw [sum_const,Nat.nsmul_eq_mul,show (columnFibre d.t 2).card=2 from hB.2.2.1] at hsum
  exact caseB_count_arithmetic _ _ hsum hu' he

open Finset Matrix
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open TightFiveData

private theorem regular_degree_score {B : Blocks} (d : TightFiveData B) {x : Pt}
    (hx : x ∈ regular B) :
    (∑ i, entry B x i)=7 ∧ (∑ i, d.t i*entry B x i)=24 := by
  refine ⟨(entry_sum_degree B x).trans (regular_degree B 6 3 hx), ?_⟩
  rw [weighted_entry_sum]
  have hd (j : Fin 8) : indexedSubsetDegree B {(d.L j).val,x}=3 :=
    (mem_filter.mp hx).2.2 (d.L j)
  simp only [hd,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

private theorem high_weighted_score {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    {x : Pt} (hx : x ∈ highPoints B 6) :
    (∑ i, d.t i*entry B x i)=24+∑ j ∈ singletonIndices B, excess B 3 (d.L j).val x := by
  rw [weighted_entry_sum, sum_congr rfl (fun j _ => d.high_pair_eq h j hx), sum_add_distrib]
  have hsum : (∑ j ∈ singletonIndices B, excess B 3 (d.L j).val x) =
      ∑ j : Fin 8, excess B 3 (d.L j).val x := by
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    have hj' : ¬ j.val < positiveCount B 6 3 :=
      fun hj' => hj (mem_filter.mpr ⟨mem_univ _, hj'⟩)
    exact d.twin_excess_zero (Nat.le_of_not_gt hj') hx
  rw [hsum]
  rfl

private theorem caseC_values (t : Fin 13 → ℕ) (ht : ∀ i, t i ∈ levels)
    (hc : histogramC t) (i : Fin 13) : t i=0 ∨ t i=3 ∨ t i=6 := by
  have h0 (v : ℕ) (hv : columnCount t v=0) : t i ≠ v := by
    intro hi
    have hmem : i ∈ columnFibre t v := mem_filter.mpr ⟨mem_univ i,hi⟩
    exact (not_lt_of_ge hv.le) (card_pos.mpr ⟨i,hmem⟩)
  have hv : t i=0 ∨ t i=1 ∨ t i=2 ∨ t i=3 ∨ t i=6 ∨ t i=7 ∨ t i=8 := by
    simpa [levels] using ht i
  rcases hv with hf | hf | hf | hf | hf | hf | hf
  · exact Or.inl hf
  · exact (h0 1 hc.2.1 hf).elim
  · exact (h0 2 hc.2.2.1 hf).elim
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr hf)
  · exact (h0 7 hc.2.2.2.2.2.1 hf).elim
  · exact (h0 8 hc.2.2.2.2.2.2 hf).elim

private theorem caseC_point_arithmetic (e s : ℕ) (h : 1≤e+s) (hd : 3 ∣ 24+s) :
    3≤3*e+s := by
  obtain ⟨k,hk⟩ := hd
  omega

private theorem caseC_count_arithmetic (r e p : ℕ) (ht : e+p=2)
    (hr : 3*r≤3*e+p*3) : r≤2 := by omega

private theorem caseC_exception_count {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6+positiveCount B 6 3=2) (hm : d.m=0)
    (hvals : ∀ i, d.t i=0 ∨ d.t i=3 ∨ d.t i=6) : (exceptions B).card≤2 := by
  have hpoint (x : Pt) (hx : x ∈ exceptions B) :
      3≤3*degreeExcess B x+∑ j ∈ singletonIndices B, excess B 3 (d.L j).val x := by
    apply caseC_point_arithmetic _ _ (d.exception_nonzero h hx)
    rw [← high_weighted_score d h (mem_sdiff.mp hx).1]
    exact dvd_sum (fun i _ => dvd_mul_of_dvd_left (by rcases hvals i with hf | hf | hf <;>
      rw [hf] <;> decide : 3 ∣ d.t i) _)
  have hsum := sum_le_sum hpoint
  have hcharge := d.exception_charge_sum
  rw [hm,Nat.sub_zero,sum_add_distrib,exception_degree_sum] at hcharge
  have hex := Nat.add_left_cancel hcharge
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum,exception_degree_sum,hex] at hsum
  exact caseC_count_arithmetic _ _ _ ht (by simpa only [Nat.mul_comm] using hsum)

private theorem zero_column_constants :
    ((0:ℝ)^2-9*0+36)/63=4/7 ∧ (15-(0:ℝ))/21=5/7 ∧
      TightFiveGram.centerNorm 0=(27:ℝ)/7 := by
  norm_num [TightFiveGram.centerNorm,TightFiveGram.centerNormNumerator,TightFiveGram.centerNormDenominator,
    Matrix.cons_val_zero]

private theorem zero_column_arithmetic (n a r : ℝ) (hn : 37≤n) (hr : r≤2) (ha : 28-r≤a)
    (hv : (n*(7-27/7)-102)*(4/7)≤a*(1-2*(5/7))+n*(5/7)^2) : False := by
  linarith only [hn,hr,ha,hv]

private theorem zero_column_impossible {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hm : d.m=0) {i : Fin 13} (hi : d.t i=0)
    (hn : 37≤(regular B).card) (hr : (exceptions B).card≤2)
    (ha : 28-2*(d.t i : ℝ)-((exceptions B).card : ℝ)≤∑ x ∈ regular B, row B x i) : False := by
  have hp : d.profile=0 := Fin.ext hm
  have hv := (d.normal_bounds h i).1
  rw [hp,zero_column_constants.2.2,projection_formula d hm i,hi,Nat.cast_zero,
    zero_column_constants.1] at hv
  rw [middle_variance_column d i, center_formula d hm i,hi,Nat.cast_zero,zero_column_constants.2.1] at hv
  rw [hi,Nat.cast_zero,mul_zero,sub_zero] at ha
  exact zero_column_arithmetic _ _ _ (Nat.cast_le.mpr hn) (Nat.cast_le.mpr hr) ha hv

private theorem caseC_small_numbers (e p r n : ℕ) (ht : e+p=2) (hr : r≤2)
    (hb : r+n+e=40) (hn : ¬ 37≤n) : e=2 ∧ p=0 ∧ r=2 := by omega

private theorem caseC_impossible {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6+positiveCount B 6 3=2) (hm : d.m=0)
    (htype : ∀ i, d.t i ∈ levels) (hc : histogramC d.t) : False := by
  have hvals := caseC_values d.t htype hc
  have hex := caseC_exception_count d h ht hm hvals
  by_cases hn : 37≤(regular B).card
  · obtain ⟨i,_,hi⟩ := unique_column hc.1
    exact zero_column_impossible d h hm hi hn hex (middle_regular_count_bounds d h i).1
  · obtain ⟨he,hp,hr⟩ := caseC_small_numbers _ _ _ _ ht hex (middle_population d h ht hm).1 hn
    exact block_omission_impossible d h hm he hp hr hc.1 hc.2.2.2.2.1 hvals

end Cover54.TightFiveM0

namespace Cover54

open Finset TightFiveM0
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

/-- All tight corank-five cases with zero mutual singleton excess are impossible. -/
theorem no_corank_five_tight_m0 {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6 + positiveCount B 6 3 = 2) (hm : d.m = 0) : False := by
  have htype (i : Fin 13) : d.t i ∈ levels := by
    have hmid := no_middle_column d h ht hm i
    exact column_type _ (t_le_eight d i) (fun hi => hmid (Or.inl hi)) (fun hi => hmid (Or.inr hi))
  have hsq := d.second_moment
  rw [hm,mul_zero,add_zero] at hsq
  have hpop := middle_population d h ht hm
  have hbound (i : Fin 13) :=
    (show 28-2*(d.t i : ℝ)-((TightFiveData.exceptions B).card : ℝ)≤(regularColumn B i : ℝ) ∧
      (regularColumn B i : ℝ)≤28-2*(d.t i : ℝ)+(positiveCount B 6 3 : ℝ) by
      rw [regularColumn_cast]
      exact middle_regular_count_bounds d h i)
  rcases classify_histogram d.t htype d.first_moment hsq with ha | hb | hc
  · exact caseA_impossible d htype ha hpop.2.1 (fun i => (hbound i).2)
      (fun _ hx => regular_degree_score d hx)
  · exact caseB_impossible d htype hb hpop.2.2 hbound (fun _ hx => regular_degree_score d hx)
  · exact caseC_impossible d h ht hm htype hc

end Cover54
