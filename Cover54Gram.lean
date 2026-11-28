import CoveringDesigns.BoundaryRank.Signless
import CoveringDesigns.BoundaryRank.IndexedIncidence

set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

namespace Cover54

open Matrix Finset

/-- Canonical Gram matrices for thirteen selected supports. Extra pair
intersections have been moved to the indicated rows by a relabeling. -/
inductive GramProfile where
  | corankTwo
  | corankThree
  | corankThreeEdge
  | corankFour
  | corankFourEdge
  | corankFourDouble
  | corankFourAdjacent
  | corankFourDisjoint
  | corankFourHigh

namespace GramProfile

def lowCount : GramProfile → ℕ
  | .corankTwo => 11
  | .corankThree | .corankThreeEdge => 10
  | _ => 9

/-- A symmetric unit contribution on the two oriented copies of an edge. -/
def edgeAt (a b i j : Fin 13) : ℤ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

def excess (p : GramProfile) (i j : Fin 13) : ℤ :=
  match p with
  | .corankThreeEdge | .corankFourEdge => edgeAt 0 1 i j
  | .corankFourDouble => 2 * edgeAt 0 1 i j
  | .corankFourAdjacent => edgeAt 0 1 i j + edgeAt 0 2 i j
  | .corankFourDisjoint => edgeAt 0 1 i j + edgeAt 2 3 i j
  | .corankFourHigh => edgeAt 9 10 i j
  | _ => 0

private def degreeInt (p : GramProfile) (i : Fin 13) : ℤ :=
  if i.val < p.lowCount then 6 else 7

noncomputable def degree (p : GramProfile) (i : Fin 13) : ℝ := p.degreeInt i

theorem degree_apply (p : GramProfile) (i : Fin 13) :
    p.degree i = if i.val < p.lowCount then 6 else 7 := by
  unfold degree degreeInt
  split_ifs <;> norm_num

private def gramInt (p : GramProfile) (i j : Fin 13) : ℤ :=
  if i = j then p.degreeInt i else 3 + p.excess i j

noncomputable def gram (p : GramProfile) : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j => (p.gramInt i j : ℝ)

theorem gram_apply (p : GramProfile) (i j : Fin 13) :
    p.gram i j = if i = j then p.degree i else 3 + (p.excess i j : ℝ) := by
  by_cases h : i = j <;> simp [gram, gramInt, degree, h]

private def deficitInt (p : GramProfile) (i : Fin 13) : ℤ :=
  p.degreeInt i - 3 - ∑ j, p.excess i j

private theorem excess_symm (p : GramProfile) : ∀ i j, p.excess i j = p.excess j i := by
  cases p <;> decide

private theorem excess_zero (p : GramProfile) : ∀ i, p.excess i i = 0 := by
  cases p <;> decide

private theorem excess_nonneg (p : GramProfile) : ∀ i j, 0 ≤ p.excess i j := by
  cases p <;> decide

private theorem deficit_positive (p : GramProfile) : ∀ i, 0 < p.deficitInt i := by
  cases p <;> decide

private def scale : GramProfile → ℤ
  | .corankTwo => 9
  | .corankThree => 53
  | .corankThreeEdge => 204
  | .corankFour => 13
  | .corankFourEdge => 100
  | .corankFourDouble => 61
  | .corankFourAdjacent => 170
  | .corankFourDisjoint => 48
  | .corankFourHigh => 127

/-- Cleared-denominator solutions of the nine Gram systems. -/
private def weight (p : GramProfile) (i : Fin 13) : ℤ :=
  match p with
  | .corankTwo => if i.val < 11 then 1 else 3
  | .corankThree => if i.val < 10 then 5 else 17
  | .corankThreeEdge => if i.val < 2 then 15 else if i.val < 10 then 20 else 66
  | .corankFour => if i.val < 9 then 1 else 4
  | .corankFourEdge => if i.val < 2 then 6 else if i.val < 9 then 8 else 31
  | .corankFourDouble => if i.val < 2 then 3 else if i.val < 9 then 5 else 19
  | .corankFourAdjacent =>
      if i.val = 0 then 6 else if i.val < 3 then 12 else if i.val < 9 then 14 else 53
  | .corankFourDisjoint => if i.val < 4 then 3 else if i.val < 9 then 4 else 15
  | .corankFourHigh => if i.val < 9 then 11 else if i.val < 11 then 32 else 40

private theorem solution_checked (p : GramProfile) :
    ∀ i, (∑ j, p.gramInt i j * p.weight j) = p.scale * p.degreeInt i := by
  cases p <;> decide

/- In profile order the norms are 12, 657/53, 421/34, 166/13, 319/25,
   778/61, 1084/85, 51/4 and 1602/127. -/
private theorem norm_checked (p : GramProfile) :
    (∑ i, p.degreeInt i * p.weight i) ≠ 13 * p.scale := by
  cases p <;> decide

private noncomputable def excessMatrix (p : GramProfile) : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j => (p.excess i j : ℝ)

private noncomputable def constantMatrix : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun _ _ => 3

private theorem triple_product (x : ℝ) : x * (3 * x) = 3 * x^2 := by ring

private theorem constant_posSemidef : constantMatrix.PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [constantMatrix]
  · intro x
    have hsum : (∑ j, (3 : ℝ) * x j) = 3 * ∑ j, x j := by rw [Finset.mul_sum]
    simp only [star_trivial, mulVec, dotProduct, constantMatrix, Matrix.of_apply, hsum]
    rw [← Finset.sum_mul, triple_product]
    exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem strict_signless (ρ δ : Fin 13 → ℝ) (E : Matrix (Fin 13) (Fin 13) ℝ)
    (hs : ∀ i j, E i j = E j i) (hn : ∀ i j, 0 ≤ E i j)
    (hd : ∀ i, 0 < δ i) (hrow : ∀ i, (∑ j, E i j) + δ i = ρ i) :
    (diagonal ρ + E).PosDef := by
  refine ⟨?_, ?_⟩
  · apply (Matrix.isHermitian_diagonal ρ).add
    ext i j
    simpa [Matrix.conjTranspose_apply] using hs j i
  · intro x hx
    have hne : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hne
    rw [CoveringDesigns.BoundaryRank.signless_sum_squares ρ δ E hs hrow x]
    exact add_pos_of_pos_of_nonneg
      (sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
        ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩)
      (div_nonneg (sum_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (hn j k) (sq_nonneg _)) (by norm_num))

private theorem balance (a b : ℝ) : b + (a - b) = a := by ring

private theorem deficit_cast (p : GramProfile) (i : Fin 13) :
    (p.deficitInt i : ℝ) = p.degree i - 3 - ∑ j, p.excessMatrix i j := by
  simp [deficitInt, degree, excessMatrix, Int.cast_sum]

private theorem split_gram (p : GramProfile) :
    p.gram = (diagonal (fun i => p.degree i - 3) + p.excessMatrix) + constantMatrix := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [gram_apply, excessMatrix, constantMatrix, excess_zero]
  · simp [gram_apply, diagonal_apply, excessMatrix, constantMatrix, h, add_comm]

private theorem gram_posDef (p : GramProfile) : p.gram.PosDef := by
  rw [split_gram]
  apply Matrix.PosDef.add_posSemidef _ constant_posSemidef
  apply strict_signless _ (fun i => (p.deficitInt i : ℝ))
  · intro i j
    exact congrArg (fun z : ℤ => (z : ℝ)) (p.excess_symm i j)
  · intro i j
    exact Int.cast_nonneg.mpr (p.excess_nonneg i j)
  · intro i
    exact Int.cast_pos.mpr (p.deficit_positive i)
  · intro i
    rw [deficit_cast]
    exact balance _ _

private noncomputable def weightReal (p : GramProfile) (i : Fin 13) : ℝ := p.weight i

private theorem gram_solution (p : GramProfile) :
    p.gram *ᵥ p.weightReal = (p.scale : ℝ) • p.degree := by
  funext i
  change (∑ j, p.gram i j * p.weightReal j) = (p.scale : ℝ) * p.degree i
  have hs := congrArg (fun z : ℤ => (z : ℝ)) (p.solution_checked i)
  simpa only [Int.cast_sum, Int.cast_mul, gram, Matrix.of_apply, weightReal, degree] using hs

private theorem norm_ne (p : GramProfile) :
    p.degree ⬝ᵥ p.weightReal ≠ 13 * (p.scale : ℝ) := by
  intro h
  apply p.norm_checked
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, dotProduct, degree, weightReal] using h

/-- A square real matrix cannot simultaneously realize the prescribed row sizes
and the prescribed Gram matrix of any of the nine profiles. -/
theorem no_gram (p : GramProfile) (R : Matrix (Fin 13) (Fin 13) ℝ)
    (hdegree : R *ᵥ (1 : Fin 13 → ℝ) = p.degree)
    (hgram : R * Rᵀ = p.gram) : False := by
  have hpos : (R * Rᵀ).PosDef := hgram.symm ▸ p.gram_posDef
  have hgram_inj : Function.Injective (R * Rᵀ).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    change (R * Rᵀ) *ᵥ v = 0 at hv
    by_contra hne
    have h := hpos.2 v hne
    simp [hv] at h
  have hR_surj : Function.Surjective R.mulVecLin := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hgram_inj v
    refine ⟨Rᵀ *ᵥ w, ?_⟩
    change R *ᵥ (Rᵀ *ᵥ w) = v
    rw [mulVec_mulVec]
    exact hw
  have hR_inj := LinearMap.injective_iff_surjective.mpr hR_surj
  have htranspose : Rᵀ *ᵥ p.weightReal = (p.scale : ℝ) • (1 : Fin 13 → ℝ) := by
    apply hR_inj
    change R *ᵥ (Rᵀ *ᵥ p.weightReal) = R *ᵥ ((p.scale : ℝ) • (1 : Fin 13 → ℝ))
    rw [mulVec_mulVec, hgram, p.gram_solution, mulVec_smul, hdegree]
  apply p.norm_ne
  rw [← hdegree, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, htranspose]
  simp [dotProduct, nsmul_eq_mul]

/-- Apply the Gram obstruction to any selected rows and any numbering of the
thirteen columns. -/
theorem no_reindexed_gram {ι κ : Type*} [Fintype κ] (p : GramProfile)
    (R : Matrix ι κ ℝ) (rows : Fin 13 → ι) (cols : Fin 13 ≃ κ)
    (hdegree : ∀ i, (R *ᵥ (1 : κ → ℝ)) (rows i) = p.degree i)
    (hgram : ∀ i j, (R * Rᵀ) (rows i) (rows j) = p.gram i j) : False := by
  apply p.no_gram (R.submatrix rows cols)
  · rw [Matrix.submatrix_mulVec_equiv R (1 : Fin 13 → ℝ) rows cols]
    funext i
    exact hdegree i
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv R Rᵀ rows cols rows]
    ext i j
    exact hgram i j

open CoveringDesigns CoveringDesigns.BoundaryIncidence CoveringDesigns.AffineCapacity in
/-- Integer row degrees and pair multiplicities suffice to apply a profile. -/
theorem no_incidence_gram {α : Type*} [Fintype α] [DecidableEq α] (p : GramProfile)
    (B : Fin 13 → Finset α) (points : Fin 13 → α)
    (hdegree : ∀ i, indexedDegree B (points i) = if i.val < p.lowCount then 6 else 7)
    (hpair : ∀ i j, i ≠ j →
      (indexedSubsetDegree B {points i, points j} : ℤ) = 3 + p.excess i j) : False := by
  have hdeg_cast (i : Fin 13) : (indexedDegree B (points i) : ℝ) = p.degree i := by
    rw [hdegree, degree_apply]
    split_ifs <;> norm_num
  apply p.no_reindexed_gram (Matrix.of (row B)) points (Equiv.refl _)
  · intro i
    change (∑ j, row B (points i) j * (1 : ℝ)) = _
    simp only [mul_one]
    rw [row_sum]
    exact hdeg_cast i
  · intro i j
    change (∑ k, row B (points i) k * row B (points j) k) = p.gram i j
    rw [row_dot, gram_apply]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, pair_self]
      exact hdeg_cast i
    · rw [if_neg h]
      have hh := congrArg (fun z : ℤ => (z : ℝ)) (hpair i j h)
      simpa only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using hh

end GramProfile

end Cover54
