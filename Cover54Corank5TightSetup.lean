import Cover54Corank5NonTight

namespace Cover54

open Finset Matrix Module
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

namespace TightFiveGram

/-- The only possible perturbation is the shared excess of singleton rows 0 and 1. -/
def singletonEdge (i j : Fin 8) : Prop := (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)

instance (i j : Fin 8) : Decidable (singletonEdge i j) :=
  inferInstanceAs (Decidable ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)))

def gramInt (m : Fin 3) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if i=j then (if i.val=8 then 13 else 6)
    else if i.val=8 ∨ j.val=8 then 6
    else 3 + if (i.val=0 ∧ j.val=1) ∨ (i.val=1 ∧ j.val=0) then (m.val : ℤ) else 0

def scale (m : Fin 3) : ℤ := ![63,246,303] m

/-- Numerators of the exact inverse Gram matrices at the respective scales. -/
def inverseNumerator (m : Fin 3) : Matrix (Fin 9) (Fin 9) ℤ :=
  match m.val with
  | 0 => !![20, -1, -1, -1, -1, -1, -1, -1, -6;
      -1, 20, -1, -1, -1, -1, -1, -1, -6;
      -1, -1, 20, -1, -1, -1, -1, -1, -6;
      -1, -1, -1, 20, -1, -1, -1, -1, -6;
      -1, -1, -1, -1, 20, -1, -1, -1, -6;
      -1, -1, -1, -1, -1, 20, -1, -1, -6;
      -1, -1, -1, -1, -1, -1, 20, -1, -6;
      -1, -1, -1, -1, -1, -1, -1, 20, -6;
      -6, -6, -6, -6, -6, -6, -6, -6, 27]
  | 1 => !![90, -33, -3, -3, -3, -3, -3, -3, -18;
      -33, 90, -3, -3, -3, -3, -3, -3, -18;
      -3, -3, 78, -4, -4, -4, -4, -4, -24;
      -3, -3, -4, 78, -4, -4, -4, -4, -24;
      -3, -3, -4, -4, 78, -4, -4, -4, -24;
      -3, -3, -4, -4, -4, 78, -4, -4, -24;
      -3, -3, -4, -4, -4, -4, 78, -4, -24;
      -3, -3, -4, -4, -4, -4, -4, 78, -24;
      -18, -18, -24, -24, -24, -24, -24, -24, 102]
  | _ => !![180, -123, -3, -3, -3, -3, -3, -3, -18;
      -123, 180, -3, -3, -3, -3, -3, -3, -18;
      -3, -3, 96, -5, -5, -5, -5, -5, -30;
      -3, -3, -5, 96, -5, -5, -5, -5, -30;
      -3, -3, -5, -5, 96, -5, -5, -5, -30;
      -3, -3, -5, -5, -5, 96, -5, -5, -30;
      -3, -3, -5, -5, -5, -5, 96, -5, -30;
      -3, -3, -5, -5, -5, -5, -5, 96, -30;
      -18, -18, -30, -30, -30, -30, -30, -30, 123]

def rhsInt : Fin 9 → ℤ := ![3,3,3,3,3,3,3,3,7]

def centerNormNumerator (m : Fin 3) : ℤ := ![27,158,389] m

def centerNormDenominator (m : Fin 3) : ℤ := ![7,41,101] m

theorem scale_pos (p : Fin 3) : 0 < (scale p) := by
  fin_cases p <;> decide

theorem centerNormDenominator_pos (p : Fin 3) : 0 < (centerNormDenominator p) := by
  fin_cases p <;> decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem gram_inverse_numerator (p : Fin 3) :
    ∀ i j : Fin 9,
      (∑ k, (gramInt p i k) * (inverseNumerator p k j)) = if i = j then (scale p) else 0 := by
  fin_cases p <;> decide

theorem inverse_numerator_symm (p : Fin 3) :
    ∀ i j : Fin 9, (inverseNumerator p i j) = (inverseNumerator p j i) := by
  fin_cases p <;> decide

theorem center_norm_checked (p : Fin 3) :
    (rhsInt ⬝ᵥ (inverseNumerator p *ᵥ rhsInt)) * (centerNormDenominator p) =
      (centerNormNumerator p) * (scale p) := by
  fin_cases p <;> decide

theorem center_norm_lower_checked (p : Fin 3) :
    3 * (centerNormDenominator p) ≤ (centerNormNumerator p) := by
  fin_cases p <;> decide

noncomputable def gram (p : Fin 3) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => ((gramInt p i j) : ℝ)

noncomputable def inverse (p : Fin 3) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => ((inverseNumerator p i j) : ℝ) / (scale p : ℝ)

noncomputable def rhs (i : Fin 9) : ℝ := (rhsInt i)

noncomputable def centerNorm (p : Fin 3) : ℝ :=
  (centerNormNumerator p : ℝ) / (centerNormDenominator p : ℝ)

private theorem real_scale_ne_zero (p : Fin 3) : (scale p : ℝ) ≠ 0 :=
  (Int.cast_pos.mpr (scale_pos p) : (0 : ℝ) < (scale p)).ne'

theorem mul_inverse (p : Fin 3) : gram p * inverse p = 1 := by
  ext i j
  simp only [Matrix.mul_apply, gram, inverse, Matrix.of_apply, ← mul_div_assoc]
  rw [← sum_div]
  have h := congrArg (fun x : ℤ => (x : ℝ)) (gram_inverse_numerator p i j)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_zero] at h
  rw [h]
  by_cases hij : i = j
  · rw [if_pos hij, div_self (real_scale_ne_zero p)]
    simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply, hij]

theorem inverse_transpose (p : Fin 3) : (inverse p)ᵀ = inverse p := by
  ext i j
  simp only [Matrix.transpose_apply,inverse,Matrix.of_apply]
  rw [inverse_numerator_symm p j i]

theorem inverse_dot_cast (p : Fin 3) (v u : Fin 9 → ℤ) :
    (fun i => (v i : ℝ)) ⬝ᵥ (inverse p *ᵥ fun i => (u i : ℝ)) =
      ((v ⬝ᵥ (inverseNumerator p *ᵥ u) : ℤ) : ℝ) / (scale p : ℝ) := by
  simp only [dotProduct,Matrix.mulVec,inverse,Matrix.of_apply,div_mul_eq_mul_div,
    ← sum_div,← mul_div_assoc,Int.cast_sum,Int.cast_mul]

theorem center_norm_exact (p : Fin 3) :
    rhs ⬝ᵥ (inverse p *ᵥ rhs) = centerNorm p := by
  change (fun i => ((rhsInt i) : ℝ)) ⬝ᵥ
    (inverse p *ᵥ fun i => ((rhsInt i) : ℝ)) = _
  rw [inverse_dot_cast]
  unfold centerNorm
  have hd : (centerNormDenominator p : ℝ) ≠ 0 :=
    (Int.cast_pos.mpr (centerNormDenominator_pos p) : (0 : ℝ) < (centerNormDenominator p)).ne'
  apply (div_eq_div_iff (real_scale_ne_zero p) hd).2
  have h := congrArg (fun x : ℤ => (x : ℝ)) (center_norm_checked p)
  simpa only [Int.cast_mul] using h

theorem three_le_centerNorm (p : Fin 3) : 3 ≤ centerNorm p := by
  unfold centerNorm
  apply (le_div_iff₀ (Int.cast_pos.mpr (centerNormDenominator_pos p))).2
  simpa only [Int.cast_mul,Int.cast_ofNat] using
    (Int.cast_le.mpr (center_norm_lower_checked p) :
      ((3 * (centerNormDenominator p) : ℤ) : ℝ) ≤ (centerNormNumerator p : ℝ))


end TightFiveGram

/-- The augmented Gram inverse determines an orthogonal projection. -/
theorem fixedProjector_symm {κ : Type*} [Fintype κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hDs : Dᵀ = D) :
    (fixedProjector S D)ᵀ = fixedProjector S D := by
  simp only [fixedProjector,transpose_sub,transpose_one,transpose_mul,
    transpose_transpose,hDs,Matrix.mul_assoc]

private theorem fixedProjector_rows_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1) :
    S * fixedProjector S D = 0 := by
  have he : S * (Sᵀ * D) = 1 := by rwa [← Matrix.mul_assoc]
  rw [fixedProjector,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,he,
    Matrix.one_mul,sub_self]

theorem fixedProjector_idempotent {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1) :
    fixedProjector S D * fixedProjector S D = fixedProjector S D := by
  let P := fixedProjector S D
  change (1-Sᵀ*D*S)*P=P
  rw [sub_mul,one_mul,Matrix.mul_assoc,fixedProjector_rows_zero S D hinv,
    Matrix.mul_zero,sub_zero]

theorem fixedProjector_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1) :
    (fixedProjector S D).trace=13-Fintype.card κ := by
  have he : S * (Sᵀ * D) = 1 := by rwa [← Matrix.mul_assoc]
  rw [fixedProjector,Matrix.trace_sub,Matrix.trace_mul_comm (Sᵀ * D) S,he]
  simp [Matrix.trace_one]

theorem fixedProjector_mulVec {κ : Type*} [Fintype κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (x : Fin 13 → ℝ) :
    fixedProjector S D *ᵥ x = x - fixedCenter S D (S *ᵥ x) := by
  rw [fixedProjector,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  rfl

theorem fixedProjector_center_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1)
    (b : κ → ℝ) : fixedProjector S D *ᵥ fixedCenter S D b = 0 := by
  have hcenter : S *ᵥ fixedCenter S D b = b := by
    change S *ᵥ (Sᵀ *ᵥ (D *ᵥ b)) = b
    rw [mulVec_mulVec,mulVec_mulVec,hinv,one_mulVec]
  rw [fixedProjector_mulVec,hcenter,sub_self]

/-- Every augmented row is perpendicular to the residual projector. -/
theorem fixedProjector_row_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1)
    (hDs : Dᵀ = D) (k : κ) : fixedProjector S D *ᵥ S k = 0 := by
  let P := fixedProjector S D
  have hT : P * Sᵀ = 0 := by
    have he := congrArg Matrix.transpose (fixedProjector_rows_zero S D hinv)
    simpa only [Matrix.transpose_mul,fixedProjector_symm S D hDs,Matrix.transpose_zero] using he
  funext i
  change (P * Sᵀ) i k = 0
  rw [hT]
  rfl

/-- Squared residual norm after removing the augmented projection. -/
theorem fixedProjector_residual_norm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1)
    (hDs : Dᵀ = D) (x : Fin 13 → ℝ) :
    let z := fixedProjector S D *ᵥ x
    z ⬝ᵥ z = x ⬝ᵥ x - (S *ᵥ x) ⬝ᵥ (D *ᵥ (S *ᵥ x)) := by
  dsimp only
  rw [← gram_quadratic,fixedProjector_symm S D hDs,fixedProjector_idempotent S D hinv,
    fixedProjector_mulVec,dotProduct_sub]
  congr 1
  rw [fixedCenter,dotProduct_comm x,mulVec_left_dot,transpose_transpose,dotProduct_comm]

private theorem projection_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hs : Pᵀ=P) (hp : P*P=P) (i : n) :
    let e : n → ℝ := Pi.single i 1
    (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = P i i := by
  dsimp only
  rw [← gram_quadratic,hs,hp]
  exact coordinate_quad P i

private theorem single_dot {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℝ) (i : n) : (Pi.single i 1 : n → ℝ) ⬝ᵥ v = v i := by
  simp [dotProduct,Pi.single_apply]

theorem fixedProjector_residual_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ)
    (hinv : S * Sᵀ * D = 1) (hDs : Dᵀ = D)
    (x : Fin 13 → ℝ) (hbin : ∀ j, x j = 0 ∨ x j = 1) (i : Fin 13) :
    (x i - fixedCenter S D (S *ᵥ x) i)^2 ≤
      fixedProjector S D i i * ((∑ j, x j) - (S *ᵥ x) ⬝ᵥ (D *ᵥ (S *ᵥ x))) := by
  let P := fixedProjector S D
  let e : Fin 13 → ℝ := Pi.single i 1
  let z := P *ᵥ x
  have hs : Pᵀ = P := fixedProjector_symm S D hDs
  have hp : P * P = P := fixedProjector_idempotent S D hinv
  have hd : (P *ᵥ e) ⬝ᵥ z = z i := by
    change (P *ᵥ e) ⬝ᵥ (P *ᵥ x) = _
    rw [mulVec_left_dot,hs,mulVec_mulVec,hp]
    exact single_dot z i
  have hsq : ((P *ᵥ e) ⬝ᵥ z)^2 ≤ ((P *ᵥ e) ⬝ᵥ (P *ᵥ e)) * (z ⬝ᵥ z) := by
    simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ (P *ᵥ e) z
  have hz : z ⬝ᵥ z = (∑ j, x j) - (S *ᵥ x) ⬝ᵥ (D *ᵥ (S *ᵥ x)) := by
    have he := fixedProjector_residual_norm S D hinv hDs x
    simpa only [dot_self_binary hbin] using he
  have hi : z i = x i - fixedCenter S D (S *ᵥ x) i :=
    congrFun (fixedProjector_mulVec S D x) i
  rw [hd,projection_diagonal_sq P hs hp i,hz,hi] at hsq
  exact hsq

private theorem projection_contract {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (hs : Pᵀ=P) (hp : P*P=P) (x : n → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  let z := P *ᵥ x
  have hself : z ⬝ᵥ z = x ⬝ᵥ z := by
    change (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x)
    rw [← gram_quadratic,hs,hp]
  have hn := dot_self_nonneg (x-z)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm z x,← hself] at hn
  exact sub_nonneg.mp (by simpa only [sub_self,sub_zero] using hn)

theorem fixedProjector_diagonal_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (hinv : S * Sᵀ * D = 1)
    (hDs : Dᵀ = D) (i : Fin 13) :
    0 ≤ fixedProjector S D i i ∧ fixedProjector S D i i ≤ 1 := by
  let P := fixedProjector S D
  let e : Fin 13 → ℝ := Pi.single i 1
  have hs : Pᵀ=P := fixedProjector_symm S D hDs
  have hp : P*P=P := fixedProjector_idempotent S D hinv
  have hd : (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = P i i := projection_diagonal_sq P hs hp i
  have heu : e ⬝ᵥ e = 1 := by rw [single_dot e i]; simp [e,Pi.single_apply]
  refine ⟨?_,?_⟩
  · change 0 ≤ P i i
    rw [← hd]
    exact dot_self_nonneg _
  · change P i i ≤ 1
    rw [← hd,← heu]
    exact projection_contract P hs hp e

private theorem uniform_lower_coefficient (r t : ℝ) :
    34 - (34*(13-r)-t) = t - 34*(12-r) := by ring

/-- Removing a common degree-seven center controls the Gram operator of
the whole family. A second orthogonal projection can only decrease it. -/
theorem uniform_covariance_bounds_from_inverse {α κ : Type*}
    [Fintype α] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ)
    (H : Matrix α (Fin 13) ℝ) (g0 : Fin 13 → ℝ) (η0 : ℝ)
    (hinv : S * Sᵀ * D = 1) (hDs : Dᵀ = D)
    (hg0 : fixedProjector S D *ᵥ g0 = 0)
    (hNorm : g0 ⬝ᵥ g0 = η0) (hFloor : 3 ≤ η0)
    (hg : ∀ a, H a ⬝ᵥ g0 = η0)
    (hbin : ∀ a i, H a i = 0 ∨ H a i = 1)
    (hdeg : ∀ a, (∑ i, H a i) = 7)
    (hpair : ∀ a c, 3 ≤ H a ⬝ᵥ H c)
    (hbudget : ∀ a, (∑ c, ((H a ⬝ᵥ H c)-3)) ≤ 34) :
    let P := fixedProjector S D
    let Z : Matrix α (Fin 13) ℝ := Matrix.of fun a => P *ᵥ H a
    P.trace = 13-Fintype.card κ ∧
      (Zᵀ * Z).trace = (∑ a, (7-(S *ᵥ H a) ⬝ᵥ (D *ᵥ (S *ᵥ H a)))) ∧
      ((34 : ℝ) • P - Zᵀ * Z).PosSemidef ∧
      ∀ i, ((Zᵀ * Z).trace-34*(12-Fintype.card κ))*P i i ≤ (∑ a, (Z a i)^2) ∧
        (∑ a, (Z a i)^2) ≤ 34*P i i := by
  classical
  dsimp only
  let P := fixedProjector S D
  let Z : Matrix α (Fin 13) ℝ := Matrix.of fun a => P *ᵥ H a
  let Y := centeredRows H g0
  let A := Zᵀ * Z
  have hs : Pᵀ=P := fixedProjector_symm S D hDs
  have hp : P*P=P := fixedProjector_idempotent S D hinv
  have hyP : Z=Y*P := by
    ext a i
    change (P *ᵥ H a) i = (Y a ᵥ* P) i
    rw [← mulVec_transpose,hs]
    change (P *ᵥ H a) i = (P *ᵥ (H a-g0)) i
    rw [mulVec_sub,hg0,sub_zero]
  have hzP : Z*P=Z := by rw [hyP,Matrix.mul_assoc,hp]
  have hzT : Zᵀ = P * Yᵀ := by rw [hyP,transpose_mul,hs]
  have hY (a c : α) : (Y * Yᵀ) a c = (H a ⬝ᵥ H c)-η0 := by
    change (H a-g0) ⬝ᵥ (H c-g0) = _
    simp only [sub_dotProduct,dotProduct_sub,hg,dotProduct_comm g0 (H c),hNorm]
    ring
  let K : Matrix α α ℝ := Y * Yᵀ + Matrix.of (fun _ _ => η0-3)
  have hK (a c : α) : K a c=(H a ⬝ᵥ H c)-3 := by
    simp only [K,Matrix.add_apply,Matrix.of_apply,hY]
    ring
  have hKn (a c : α) : 0≤K a c := by rw [hK]; exact sub_nonneg.mpr (hpair _ _)
  have hKs (a c : α) : K a c=K c a := by rw [hK,hK,dotProduct_comm]
  have hKb (a : α) : (∑ c, K a c)≤34 := by simpa only [hK] using hbudget a
  have hy (v : α → ℝ) : v ⬝ᵥ ((Y * Yᵀ) *ᵥ v) ≤ 34*(v ⬝ᵥ v) := by
    have hb := row_sum_bound K 34 hKn hKs hKb v
    change v ⬝ᵥ ((Y * Yᵀ + Matrix.of (fun _ _ => η0-3)) *ᵥ v) ≤ _ at hb
    rw [add_mulVec,dotProduct_add] at hb
    exact (le_add_of_nonneg_right (dot_const_nonneg v _ (sub_nonneg.mpr hFloor))).trans hb
  have hz (v : α → ℝ) : v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) ≤ 34*(v ⬝ᵥ v) := by
    calc
      _ = (Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v) := by rw [← gram_quadratic,transpose_transpose]
      _ ≤ (Yᵀ *ᵥ v) ⬝ᵥ (Yᵀ *ᵥ v) := by
        rw [hzT,← mulVec_mulVec]
        exact projection_contract P hs hp (Yᵀ *ᵥ v)
      _ = v ⬝ᵥ ((Y * Yᵀ) *ᵥ v) := by rw [← gram_quadratic,transpose_transpose]
      _ ≤ _ := hy v
  have hPSD : ((34 : ℝ) • P-A).PosSemidef := gram_bound_on_projection Z P hs hp hzP hz
  have hPtrace : P.trace=13-Fintype.card κ := fixedProjector_trace S D hinv
  have hAtrace : A.trace = ∑ a, (7-(S *ᵥ H a) ⬝ᵥ (D *ᵥ (S *ᵥ H a))) := by
    change (Zᵀ*Z).trace = _
    rw [trace_gram]
    apply sum_congr rfl
    intro a _
    have hn := fixedProjector_residual_norm S D hinv hDs (H a)
    rw [dot_self_binary (hbin a),hdeg a] at hn
    simpa only [Z,Matrix.of_apply,dotProduct,pow_two] using hn
  have hA : A*P=A := by
    change (Zᵀ*Z)*P=Zᵀ*Z
    rw [Matrix.mul_assoc,hzP]
  let d : ℝ := 34*(13-Fintype.card κ)-A.trace
  have hd : ((34 : ℝ) • P-A).trace=d := by
    rw [Matrix.trace_sub,Matrix.trace_smul,hPtrace]
    rfl
  refine ⟨hPtrace,hAtrace,hPSD,?_⟩
  intro i
  have hb := projected_diagonal_bounds P A d hs hp hA hPSD hd i
  have hi : A i i = ∑ a, (Z a i)^2 := by
    simp only [A,Matrix.mul_apply,transpose_apply,pow_two]
  have hc : 34-d=A.trace-34*(12-Fintype.card κ) :=
    uniform_lower_coefficient _ _
  rw [hi,hc] at hb
  exact hb


private theorem common_dot_sum {κ : Type*} (T : Finset κ)
    (v : κ → Fin 13 → ℝ) (x : Fin 13 → ℝ) :
    x ⬝ᵥ (∑ k ∈ T, v k) = ∑ k ∈ T, x ⬝ᵥ v k := by
  simp only [dotProduct,Finset.sum_apply,mul_sum]
  exact sum_comm

private theorem common_dot_one (x : Fin 13 → ℝ) :
    x ⬝ᵥ (1 : Fin 13 → ℝ) = ∑ i, x i := by simp [dotProduct]

private theorem common_twin_gram_sum {κ : Type*} [DecidableEq κ]
    (T : Finset κ) (k : κ) (hk : k ∈ T) :
    (∑ l ∈ T, if k=l then (6:ℝ) else 3) = 3*(T.card : ℝ)+3 := by
  have h (l : κ) : (if k=l then (6:ℝ) else 3)=3+(if l=k then 3 else 0) := by
    by_cases he : l=k
    · subst l
      norm_num
    · simp [he,Ne.symm he]
  have hs : (∑ l ∈ T, if l=k then (3:ℝ) else 0)=3 := by
    calc
      _ = (if k=k then (3:ℝ) else 0) :=
        sum_eq_single_of_mem k hk (fun l _ hne => if_neg hne)
      _ = _ := if_pos rfl
  simp_rw [h]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hs]
  rw [mul_comm (T.card : ℝ)]

private theorem common_center_floor (t : ℝ) (ht : 0≤t) : 3≤(4*t+49)/(t+13) := by
  apply (le_div_iff₀ (by linarith : 0<t+13)).mpr
  linarith

private theorem common_center_one_scalar (t : ℝ) (ht : 0≤t) :
    (t+7)/(t+13)*13 + (-1/(t+13))*(6*t) = 7 := by
  have hn : t+13 ≠ 0 := by linarith
  field_simp [hn]
  ring

private theorem common_center_twin_scalar (t : ℝ) (ht : 0≤t) :
    (t+7)/(t+13)*6 + (-1/(t+13))*(3*t+3) = 3 := by
  have hn : t+13 ≠ 0 := by linarith
  field_simp [hn]
  ring

private theorem common_center_high_scalar (t : ℝ) (ht : 0≤t) :
    (t+7)/(t+13)*7 + (-1/(t+13))*(3*t) = (4*t+49)/(t+13) := by
  have hn : t+13 ≠ 0 := by linarith
  field_simp [hn]
  ring

/-- The twin rows and the all-ones row give a common center for every
degree-seven high row, including rows exceptional at the singleton loci. -/
theorem exists_uniform_center {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (H : Matrix α (Fin 13) ℝ)
    (T : Finset κ) (j : κ) (hinv : S*Sᵀ*D=1) (hDs : Dᵀ=D) (hj : S j=1)
    (hrow : ∀ k∈T, (∑ i, S k i)=6)
    (hgram : ∀ k∈T, ∀ l∈T, S k ⬝ᵥ S l = if k=l then 6 else 3)
    (hd : ∀ a, (∑ i, H a i)=7) (htwin : ∀ a k, k∈T → H a ⬝ᵥ S k = 3) :
    ∃ g0 : Fin 13 → ℝ, let η0 : ℝ := (4*(T.card:ℝ)+49)/((T.card:ℝ)+13)
      fixedProjector S D *ᵥ g0 = 0 ∧ g0 ⬝ᵥ g0 = η0 ∧ 3≤η0 ∧
        ∀ a, H a ⬝ᵥ g0 = η0 := by
  let P := fixedProjector S D
  let t : ℝ := T.card
  let η0 := (4*t+49)/(t+13)
  let U : Fin 13 → ℝ := ∑ k ∈ T, S k
  let a := (t+7)/(t+13)
  let b := -1/(t+13)
  let g : Fin 13 → ℝ := a • (1 : Fin 13 → ℝ) + b • U
  have ht : 0≤t := Nat.cast_nonneg _
  have hOne : P *ᵥ (1 : Fin 13 → ℝ) = 0 := hj ▸ fixedProjector_row_zero S D hinv hDs j
  have hU : P *ᵥ U=0 := by
    change P.mulVecLin (∑ k ∈ T, S k)=0
    rw [map_sum]
    exact sum_eq_zero (fun k _ => fixedProjector_row_zero S D hinv hDs k)
  have hp : P *ᵥ g=0 := by
    change P *ᵥ (a • (1 : Fin 13 → ℝ) + b • U) = 0
    simp only [mulVec_add,mulVec_smul,hOne,hU,smul_zero,add_zero]
  have formula (x : Fin 13 → ℝ) :
      x ⬝ᵥ g = a*(∑ i, x i) + b*(x ⬝ᵥ U) := by
    change x ⬝ᵥ (a • (1 : Fin 13 → ℝ) + b • U) = _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,common_dot_one]
    rfl
  have hOneU : (1 : Fin 13 → ℝ) ⬝ᵥ U = 6*t := by
    change (1 : Fin 13 → ℝ) ⬝ᵥ (∑ k ∈ T, S k) = _
    rw [common_dot_sum]
    calc
      _ = ∑ _k ∈ T, (6:ℝ) := sum_congr rfl (fun k hk => by
        rw [dotProduct_comm,common_dot_one,hrow k hk])
      _ = _ := by simp [t,nsmul_eq_mul,mul_comm]
  have hgOne : (1 : Fin 13 → ℝ) ⬝ᵥ g = 7 := by
    rw [formula,hOneU]
    have hOneSum : (∑ _i : Fin 13, (1:ℝ)) = 13 := by simp
    change a*(∑ _i : Fin 13, (1:ℝ))+b*(6*t)=7
    rw [hOneSum]
    exact common_center_one_scalar _ ht
  have hgTwin (k : κ) (hk : k∈T) : S k ⬝ᵥ g=3 := by
    rw [formula,hrow k hk]
    have h : S k ⬝ᵥ U = 3*t+3 := by
      change S k ⬝ᵥ (∑ l ∈ T, S l) = _
      rw [common_dot_sum]
      calc
        _ = ∑ l ∈ T, if k=l then (6:ℝ) else 3 :=
          sum_congr rfl (fun l hl => hgram k hk l hl)
        _ = _ := common_twin_gram_sum T k hk
    rw [h]
    exact common_center_twin_scalar _ ht
  have hgNorm : g ⬝ᵥ g = η0 := by
    have hgU : g ⬝ᵥ U = 3*t := by
      change g ⬝ᵥ (∑ k ∈ T, S k)=_
      rw [common_dot_sum]
      calc
        _ = ∑ _k ∈ T, (3:ℝ) := sum_congr rfl (fun k hk => by
          rw [dotProduct_comm,hgTwin k hk])
        _ = _ := by simp [t,nsmul_eq_mul,mul_comm]
    rw [formula,← common_dot_one,dotProduct_comm g (1 : Fin 13 → ℝ),hgOne,hgU]
    exact common_center_high_scalar _ ht
  refine ⟨g,hp,hgNorm,common_center_floor _ ht,?_⟩
  intro x
  rw [formula,hd x]
  have h : H x ⬝ᵥ U = 3*t := by
    change H x ⬝ᵥ (∑ k ∈ T,S k) = _
    rw [common_dot_sum]
    calc
      _ = ∑ _k ∈ T, (3:ℝ) := sum_congr rfl (fun k hk => htwin x k hk)
      _ = _ := by simp [t,nsmul_eq_mul,mul_comm]
  rw [h]
  exact common_center_high_scalar _ ht

/-- The eight low-support representatives ordered with the positive-deficit
singletons first. Any excess between distinct representatives is on the
first two singleton rows. -/
structure TightFiveData (B : Blocks) where
  L : Fin 8 → LowSix B
  supports : ∀ a : LowSix B, ∃ i, lowRow B (L i) = lowRow B a
  distinct : Function.Injective (lowRow B ∘ L)
  p_le : positiveCount B 6 3 ≤ 2
  positive_iff : ∀ i, 0 < deficit B 6 3 (L i) ↔ i.val < positiveCount B 6 3
  m : ℕ
  m_le : m ≤ 2
  m_eq : m = excess B 3 (L 0).val (L 1).val
  m_zero : positiveCount B 6 3 < 2 → m = 0
  low_pair : ∀ i j, i ≠ j →
    indexedSubsetDegree B {(L i).val,(L j).val} =
      3 + (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then m else 0)
  fibre : ∀ i,
    ((univ : Finset (LowSix B)).filter (fun x => lowRow B x = lowRow B (L i))).card =
    if i.val < positiveCount B 6 3 then 1 else 2
  singleton_deficit : ∀ i, i.val < positiveCount B 6 3 → deficit B 6 3 (L i) = 3 - m

private theorem tight_setup_rank (e p : ℕ) (h : e+p=2) :
    14+e+p=2*(13-5) := by omega

private theorem tight_support_count (l n p r : ℕ)
    (hl : l+p=2*r) (hr : 13-r=5) (hc : l=2*n+p) : p+n=8 := by omega

private theorem tight_p_bound (e p : ℕ) (h : e+p=2) : p≤2 := by omega

private theorem tight_index_cases {i p : ℕ} (hi : i<p) (hp : p≤2) : i=0 ∨ i=1 := by omega

private theorem tight_index_of_lt_two (p i : ℕ) (hp : p<2) (hi : i<p) : i=0 := by omega

private theorem tight_p_cases (p : ℕ) (h : p≤2) : p<2 ∨ p=2 := by omega

private theorem tight_m_bound (m : ℕ) (h : 0<3-m) : m≤2 := by omega

private theorem tight_deficit_value (m d : ℕ) (h : m+d=3) : d=3-m := by omega

private theorem positive_low_unique (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank)
    {x y : LowSix B} (hp : 0<deficit B 6 3 x) (he : lowRow B y=lowRow B x) :
    y=x := by
  classical
  let T := (univ : Finset (LowSix B)).filter (fun z => lowRow B z = lowRow B x)
  have hcard : T.card=1 := by
    have hh := low_fibre_card B x
      (fun a ha => by
        obtain ⟨b,hb,hr,hu,_⟩ := tight_low_twins B h hrank a ha
        exact ⟨b,hb,hr,hu⟩) h
    simpa only [T,if_neg hp.ne'] using hh
  have hy : y∈T := mem_filter.mpr ⟨mem_univ _,he⟩
  have hx : x∈T := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact (card_le_one.mp hcard.le) y hy x hx

private theorem zero_low_pair (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank)
    {x y : LowSix B} (hz : deficit B 6 3 x=0) (hne : lowRow B x≠lowRow B y) :
    indexedSubsetDegree B {x.val,y.val}=3 := by
  obtain ⟨z,hz',hr,_,hpair⟩ := tight_low_twins B h hrank x hz
  exact hpair y (fun he => hne (congrArg (lowRow B) he.symm))
    (fun he => hne (by rw [he,hr]))

private theorem zero_low_excess (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank)
    {x y : LowSix B} (hz : deficit B 6 3 x=0) (hne : lowRow B x≠lowRow B y) :
    excess B 3 x.val y.val=0 := by
  simp [excess,zero_low_pair B h hrank hz hne]

private theorem tight_excess_comm (B : Blocks) (x y : Pt) :
    excess B 3 x y=excess B 3 y x := by
  simp [excess,eq_comm,BoundaryIncidence.pair_comm B]

private theorem tight_fibre_size (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank)
    (x : LowSix B) :
    ((univ : Finset (LowSix B)).filter (fun z => lowRow B z=lowRow B x)).card =
      if 0<deficit B 6 3 x then 1 else 2 := by
  have hcard := low_fibre_card B x (fun a ha => by
    obtain ⟨b,hb,hr,hu,_⟩ := tight_low_twins B h hrank a ha
    exact ⟨b,hb,hr,hu⟩) h
  by_cases he : deficit B 6 3 x=0
  · simpa [he] using hcard
  · simpa [he,Nat.pos_of_ne_zero he] using hcard

/-- Enumerate disjoint support sets by positive class first and then their
complement. The finset cardinality records exactly where the order changes. -/
private theorem ordered_supports {α : Type*} [DecidableEq α]
    (P N : Finset α) (hdis : Disjoint P N) (hsize : P.card+N.card=8) :
    ∃ R : Fin 8 → α, Function.Injective R ∧
      (∀ x ∈ P ∪ N, ∃ i, R i=x) ∧ (∀ i, R i∈P ∪ N) ∧
      ∀ i, R i∈P ↔ i.val < P.card := by
  classical
  let p := P.card
  let n := N.card
  let eP : Fin p ≃ ↥P := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe])).symm
  let eN : Fin n ≃ ↥N := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe])).symm
  let C : Fin (p+n) → α :=
    Fin.addCases (fun i : Fin p => (eP i).val) (fun j : Fin n => (eN j).val)
  have hLeft (i : Fin p) : C (i.castAdd n)=(eP i).val := by simp [C]
  have hRight (j : Fin n) : C (j.natAdd p)=(eN j).val := by simp [C]
  have hIndex (i : Fin (p+n)) :
      (∃ j : Fin p, i=j.castAdd n) ∨ (∃ j : Fin n, i=j.natAdd p) :=
    Fin.addCases (motive := fun k : Fin (p+n) =>
        (∃ j : Fin p, k=j.castAdd n) ∨ (∃ j : Fin n, k=j.natAdd p))
      (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) i
  have hCinj : Function.Injective C := by
    intro i j he
    rcases hIndex i with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
      rcases hIndex j with ⟨l,rfl⟩ | ⟨l,rfl⟩
    · rw [hLeft,hLeft] at he
      exact congrArg (Fin.castAdd n) (eP.injective (Subtype.ext he))
    · rw [hLeft,hRight] at he
      exact (disjoint_left.mp hdis (eP k).property (he.symm ▸ (eN l).property)).elim
    · rw [hRight,hLeft] at he
      exact (disjoint_left.mp hdis (eP l).property (he ▸ (eN k).property)).elim
    · rw [hRight,hRight] at he
      exact congrArg (Fin.natAdd p) (eN.injective (Subtype.ext he))
  let R (i : Fin 8) := C (Fin.cast hsize.symm i)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact Fin.ext (congrArg (fun k : Fin (p+n) => k.val) (hCinj he))
  · intro x hx
    rcases mem_union.mp hx with hP | hN
    · let j := eP.symm ⟨x,hP⟩
      refine ⟨Fin.cast hsize (j.castAdd n),?_⟩
      have hh : C (j.castAdd n)=x := (hLeft j).trans
        (congrArg Subtype.val (eP.apply_symm_apply ⟨x,hP⟩))
      exact hh
    · let j := eN.symm ⟨x,hN⟩
      refine ⟨Fin.cast hsize (j.natAdd p),?_⟩
      have hh : C (j.natAdd p)=x := (hRight j).trans
        (congrArg Subtype.val (eN.apply_symm_apply ⟨x,hN⟩))
      exact hh
  · intro i
    change C (Fin.cast hsize.symm i)∈P ∪ N
    rcases hIndex (Fin.cast hsize.symm i) with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [hj,hLeft]
      exact mem_union.mpr (Or.inl (eP j).property)
    · rw [hj,hRight]
      exact mem_union.mpr (Or.inr (eN j).property)
  · intro i
    change C (Fin.cast hsize.symm i)∈P ↔ (Fin.cast hsize.symm i).val<p
    rcases hIndex (Fin.cast hsize.symm i) with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [hj,hLeft]
      exact iff_of_true (eP j).property j.isLt
    · rw [hj,hRight]
      exact iff_of_false (fun he => disjoint_left.mp hdis he (eN j).property)
        (not_lt_of_ge (Nat.le_add_right p j.val))

private theorem tight_ordered_low (B : Blocks) (h : CoverData B) (hu : corank B=5)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank) :
    ∃ L : Fin 8 → LowSix B, Function.Injective (lowRow B ∘ L) ∧
      (∀ a : LowSix B, ∃ i, lowRow B (L i)=lowRow B a) ∧
      ∀ i, 0<deficit B 6 3 (L i) ↔ i.val<positiveCount B 6 3 := by
  classical
  let A := (univ : Finset (LowSix B)).filter (fun x => 0<deficit B 6 3 x)
  let P := A.image (lowRow B)
  let S := lowSupports B
  let N := S \ P
  have hPsub : P ⊆ S := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ (mem_univ x)
  have hp : P.card=positiveCount B 6 3 := by
    apply card_image_of_injOn
    intro a ha b _ hab
    exact (positive_low_unique B h hrank (mem_filter.mp ha).2 hab.symm).symm
  have hp_iff (x : LowSix B) : lowRow B x ∈ P ↔ 0<deficit B 6 3 x := by
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp hx
      have hpos := (mem_filter.mp hy).2
      rw [positive_low_unique B h hrank hpos hyx.symm]
      exact hpos
    · intro hx
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  let f (r : Fin 13 → ℝ) := ((univ : Finset (LowSix B)).filter (fun x => lowRow B x=r)).card
  have hcf (r : Fin 13 → ℝ) (hr : r∈S) : f r=(if r∈P then 1 else 2) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    dsimp only [f]
    rw [tight_fibre_size B h hrank]
    simp only [hp_iff]
  have hsumP : (∑ r ∈ P, f r)=P.card := by
    rw [sum_congr rfl (g := fun _ => 1) (fun r hr => by rw [hcf r (hPsub hr),if_pos hr])]
    simp
  have hsumN : (∑ r ∈ N, f r)=2*N.card := by
    rw [sum_congr rfl (g := fun _ => 2) (fun r hr => by
      rw [hcf r (mem_sdiff.mp hr).1,if_neg (mem_sdiff.mp hr).2])]
    simp [Nat.mul_comm]
  have hsum : (lowPoints B 6).card=(∑ r ∈ S, f r) := by
    simpa only [card_univ,Fintype.card_coe] using
      card_eq_sum_card_image (lowRow B) (univ : Finset (LowSix B))
  rw [← sum_sdiff (f := f) hPsub] at hsum
  change (lowPoints B 6).card = (∑ r ∈ N, f r) + (∑ r ∈ P, f r) at hsum
  rw [hsumN,hsumP,hp] at hsum
  have hsize := tight_support_count _ _ _ _ hrank hu hsum
  rw [← hp] at hsize
  have hd : Disjoint P N := disjoint_left.mpr fun r hr hn => (mem_sdiff.mp hn).2 hr
  have hparts : P ∪ N=S := by
    ext r
    by_cases he : r∈P
    · simp [he,hPsub he]
    · simp [N,he]
  obtain ⟨R,hRinj,hRexists,hRmem,hRpos⟩ := ordered_supports P N hd hsize
  have hex (i : Fin 8) : ∃ x : LowSix B, lowRow B x=R i := by
    have hm := hRmem i
    rw [hparts] at hm
    obtain ⟨x,_,hx⟩ := mem_image.mp hm
    exact ⟨x,hx⟩
  choose L hL using hex
  refine ⟨L, ?_, ?_, ?_⟩
  · intro i j he
    exact hRinj ((hL i).symm.trans (he.trans (hL j)))
  · intro a
    obtain ⟨i,hi⟩ := hRexists (lowRow B a) (hparts.symm ▸ mem_image_of_mem _ (mem_univ a))
    exact ⟨i,(hL i).trans hi⟩
  · intro i
    rw [← hp_iff,hL,hRpos,hp]

private theorem tight_fin_index_cases {i : Fin 8} {p : ℕ} (hi : i.val<p) (hp : p≤2) :
    i=0 ∨ i=1 := by
  rcases tight_index_cases hi hp with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem tight_fin_pair_cases {i j : Fin 8} {p : ℕ} (hi : i.val<p) (hj : j.val<p)
    (hp : p≤2) (hne : i≠j) : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
  rcases tight_fin_index_cases hi hp with h0 | h1
  · refine Or.inl ⟨h0,(tight_fin_index_cases hj hp).resolve_left ?_⟩
    exact fun hj0 => hne (h0.trans hj0.symm)
  · refine Or.inr ⟨h1,(tight_fin_index_cases hj hp).resolve_right ?_⟩
    exact fun hj1 => hne (h1.trans hj1.symm)

private theorem tight_singleton_excess_of_two (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card+positiveCount B 6 3=2*(incidence B 6).rank)
    (x z : LowSix B) (hx : 0<deficit B 6 3 x)
    (honly : ∀ y, 0<deficit B 6 3 y → y=x ∨ y=z) :
    (∑ y : LowSix B, excess B 3 x.val y.val)=excess B 3 x.val z.val := by
  classical
  apply sum_eq_single z
  · intro y _ hne
    by_cases hy : deficit B 6 3 y=0
    · have hrows : lowRow B y≠lowRow B x := by
        intro hh
        exact hx.ne' ((positive_low_unique B h hrank hx hh) ▸ hy)
      rw [tight_excess_comm]
      exact zero_low_excess B h hrank hy hrows
    · have he := (honly y (Nat.pos_of_ne_zero hy)).resolve_right hne
      subst y
      simp [excess]
  · simp

private theorem tight_pair_from_excess (q e : ℕ) (hq : 3≤q) (he : e=q-3) :
    q=3+e := by omega

/-- Extract all eight distinct low-support rows and their exact multiplicities
from the tight corank-five budget. -/
theorem tight_five_data (B : Blocks) (h : CoverData B) (hu : corank B=5)
    (ht : eta B 6+positiveCount B 6 3=2) : Nonempty (TightFiveData B) := by
  classical
  let p := positiveCount B 6 3
  have hp : p≤2 := tight_p_bound _ _ ht
  have hRank := tight_rank_eq B h hu (tight_setup_rank _ _ ht)
  obtain ⟨L,hLinj,hLcov,hLpos⟩ := tight_ordered_low B h hu hRank
  let m := excess B 3 (L 0).val (L 1).val
  have hrows {i j : Fin 8} (hne : i≠j) : lowRow B (L i)≠lowRow B (L j) :=
    fun he => hne (hLinj he)
  have hnonpos (i : Fin 8) (hn : ¬i.val<p) : deficit B 6 3 (L i)=0 :=
    Nat.eq_zero_of_not_pos (fun h' => hn ((hLpos i).mp h'))
  have hi0 : (0 : Fin 8) ≠ 1 := by decide
  have hposCov (x : LowSix B) (hx : 0<deficit B 6 3 x) : x=L 0 ∨ x=L 1 := by
    obtain ⟨i,hi⟩ := hLcov x
    have he := positive_low_unique B h hRank hx hi
    have hip : i.val<p := (hLpos i).mp (he.symm ▸ hx)
    rcases tight_fin_index_cases hip hp with h0 | h1
    · exact Or.inl (he.symm.trans (congrArg L h0))
    · exact Or.inr (he.symm.trans (congrArg L h1))
  have hzero (hple : p<2) : m=0 := by
    have hn : ¬(1 : Fin 8).val<p := not_lt_of_ge (Nat.le_of_lt_succ hple)
    change excess B 3 (L 0).val (L 1).val = 0
    rw [tight_excess_comm]
    exact zero_low_excess B h hRank (hnonpos 1 hn) (hrows (Ne.symm hi0))
  have hdef (i : Fin 8) (hi : i.val<p) : deficit B 6 3 (L i)=3-m := by
    have hδ := (hLpos i).mpr hi
    have hbal := low_weight_balance B h (L i)
    rcases tight_fin_index_cases hi hp with h0 | h1
    · subst i
      have hs := tight_singleton_excess_of_two B h hRank (L 0) (L 1) hδ hposCov
      rw [hs] at hbal
      exact tight_deficit_value m _ hbal
    · subst i
      have hs := tight_singleton_excess_of_two B h hRank (L 1) (L 0) hδ
        (fun y hy => (hposCov y hy).symm)
      rw [hs,tight_excess_comm B (L 1).val (L 0).val] at hbal
      exact tight_deficit_value m _ hbal
  have hm : m≤2 := by
    rcases tight_p_cases p hp with hsmall | he
    · rw [hzero hsmall]; decide
    · have h0 : (0 : Fin 8).val<p := by rw [he]; decide
      have hd := (hLpos 0).mpr h0
      rw [hdef 0 h0] at hd
      exact tight_m_bound m hd
  refine ⟨⟨L,hLcov,hLinj,hp,hLpos,m,hm,rfl,hzero,?_,?_,hdef⟩⟩
  · intro i j hne
    by_cases hij : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
    · rw [if_pos hij]
      have hne' : (L 0).val≠(L 1).val :=
        fun he => hrows hi0 (congrArg (lowRow B) (Subtype.ext he))
      have hmu := tight_pair_from_excess _ m (h.pair _ _ hne')
        (by simp only [m,excess,if_neg hne'])
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hmu
      · exact (BoundaryIncidence.pair_comm B (L 1).val (L 0).val).trans hmu
    · rw [if_neg hij,add_zero]
      by_cases hip : i.val<p
      · have hjn : ¬j.val<p := fun h' => hij (tight_fin_pair_cases hip h' hp hne)
        rw [BoundaryIncidence.pair_comm]
        exact zero_low_pair B h hRank (hnonpos j hjn) (hrows (Ne.symm hne))
      · exact zero_low_pair B h hRank (hnonpos i hip) (hrows hne)
  · intro i
    rw [tight_fibre_size B h hRank]
    simp only [hLpos]


namespace TightFiveData

variable {B : Blocks}

/-- Degrees and exceptions are indexed by the actual points. -/
def exceptions (B : Blocks) : Finset Pt := highPoints B 6 \ regular B

def degreeExcess (B : Blocks) (y : Pt) : ℕ := indexedDegree B y - 7

def singletonIndices (B : Blocks) : Finset (Fin 8) :=
  univ.filter fun j => j.val < positiveCount B 6 3

def twinIndices (B : Blocks) : Finset (Fin 8) :=
  univ.filter fun j => positiveCount B 6 3 ≤ j.val

def entry (B : Blocks) (x : Pt) (i : Fin 13) : ℕ := if x ∈ B i then 1 else 0

theorem entry_cast (B : Blocks) (x : Pt) (i : Fin 13) : (entry B x i : ℝ) = row B x i := by
  by_cases h : x ∈ B i <;> simp [entry,AffineCapacity.row,h]

def t (d : TightFiveData B) (i : Fin 13) : ℕ := ∑ j, entry B (d.L j).val i

def s (d : TightFiveData B) (i : Fin 13) : ℕ :=
  ∑ j ∈ singletonIndices B, entry B (d.L j).val i

noncomputable def augmented (d : TightFiveData B) : Matrix (Fin 9) (Fin 13) ℝ :=
  Matrix.of (Fin.lastCases (1 : Fin 13 → ℝ) (fun j : Fin 8 => lowRow B (d.L j)))

def profile (d : TightFiveData B) : Fin 3 := ⟨d.m, Nat.lt_succ_of_le d.m_le⟩

private theorem singleton_card_calc : ∀ p : Fin 3,
    ((univ : Finset (Fin 8)).filter fun j => j.val < p.val).card=p.val := by decide

private theorem twin_card_calc : ∀ p : Fin 3,
    ((univ : Finset (Fin 8)).filter fun j => p.val ≤ j.val).card=8-p.val := by decide

theorem singleton_card (d : TightFiveData B) : (singletonIndices B).card=positiveCount B 6 3 :=
  singleton_card_calc ⟨_,Nat.lt_succ_of_le d.p_le⟩

theorem twin_card (d : TightFiveData B) : (twinIndices B).card=8-positiveCount B 6 3 :=
  twin_card_calc ⟨_,Nat.lt_succ_of_le d.p_le⟩

private theorem dot_low_self (x : LowSix B) : lowRow B x ⬝ᵥ lowRow B x = 6 := by
  simp only [dotProduct,lowRow,row_dot,pair_self,low_degree,Nat.cast_ofNat]

private theorem dot_low_one (x : LowSix B) : lowRow B x ⬝ᵥ (1 : Fin 13 → ℝ) = 6 := by
  simp only [dotProduct,Pi.one_apply,mul_one,lowRow,row_sum,low_degree,Nat.cast_ofNat]

private theorem dot_at_low (d : TightFiveData B) (j k : Fin 8) :
    lowRow B (d.L j) ⬝ᵥ lowRow B (d.L k) =
      if j=k then 6 else 3 + if TightFiveGram.singletonEdge j k then (d.m : ℝ) else 0 := by
  by_cases h : j=k
  · subst k
    rw [if_pos rfl,dot_low_self]
  · rw [if_neg h]
    change (∑ i, row B (d.L j).val i * row B (d.L k).val i) = _
    rw [row_dot,d.low_pair j k h]
    simp only [TightFiveGram.singletonEdge,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_ite]


theorem augmented_low (d : TightFiveData B) (j : Fin 8) :
    d.augmented j.castSucc=lowRow B (d.L j) := by
  change Fin.lastCases (motive := fun _ : Fin 9 => Fin 13 → ℝ) 1 (fun k => lowRow B (d.L k)) j.castSucc=_
  rw [Fin.lastCases_castSucc]

theorem augmented_last (d : TightFiveData B) : d.augmented (Fin.last 8)=1 := by
  change Fin.lastCases (motive := fun _ : Fin 9 => Fin 13 → ℝ) 1 (fun k => lowRow B (d.L k)) (Fin.last 8)=_
  rw [Fin.lastCases_last]

theorem augmented_gram (d : TightFiveData B) :
    d.augmented * d.augmentedᵀ = TightFiveGram.gram d.profile := by
  ext j k
  change d.augmented j ⬝ᵥ d.augmented k = _
  refine Fin.lastCases ?_ (fun a => ?_) j
  · refine Fin.lastCases ?_ (fun b => ?_) k
    · rw [d.augmented_last]
      change (1 : Fin 13 → ℝ) ⬝ᵥ (1 : Fin 13 → ℝ) = ((13 : ℤ) : ℝ)
      norm_num [dotProduct]
    · have hb : b.val≠8 := Nat.ne_of_lt b.isLt
      have he : (Fin.last 8)≠b.castSucc := fun h => hb (congrArg (fun i : Fin 9 => i.val) h.symm)
      simp only [d.augmented_last,d.augmented_low,Matrix.of_apply,
        TightFiveGram.gram,TightFiveGram.gramInt,if_neg he,Fin.val_last,true_or,if_true,Int.cast_ofNat]
      rw [dotProduct_comm,dot_low_one]
  · refine Fin.lastCases ?_ (fun b => ?_) k
    · have ha : a.val≠8 := Nat.ne_of_lt a.isLt
      have he : a.castSucc≠(Fin.last 8) := fun h => ha (congrArg (fun i : Fin 9 => i.val) h)
      simp only [d.augmented_last,d.augmented_low,Matrix.of_apply,
        TightFiveGram.gram,TightFiveGram.gramInt,if_neg he,Fin.val_last,or_true,if_true,Int.cast_ofNat]
      exact dot_low_one _
    · have ha : a.val≠8 := Nat.ne_of_lt a.isLt
      have hb : b.val≠8 := Nat.ne_of_lt b.isLt
      have ga : (a.castSucc : Fin 9).val=a.val := rfl
      have gb : (b.castSucc : Fin 9).val=b.val := rfl
      simp only [d.augmented_low,Matrix.of_apply,TightFiveGram.gram,TightFiveGram.gramInt,
        Fin.castSucc_inj,ga,gb,ha,hb,false_or,if_false,Int.cast_ite,Int.cast_ofNat,
        Int.cast_add,Int.cast_natCast,Int.cast_zero,profile]
      have he : TightFiveGram.singletonEdge a b ↔
          (a.val=0 ∧ b.val=1) ∨ (a.val=1 ∧ b.val=0) := by
        simp only [TightFiveGram.singletonEdge,Fin.ext_iff]
        rfl
      rw [d.dot_at_low]
      simp only [he]

theorem augmented_inverse (d : TightFiveData B) :
    d.augmented*d.augmentedᵀ*TightFiveGram.inverse d.profile = 1 := by
  rw [d.augmented_gram,TightFiveGram.mul_inverse]

theorem t_cast (d : TightFiveData B) (i : Fin 13) :
    (d.t i : ℝ) = ∑ j, lowRow B (d.L j) i := by simp [t,entry_cast]

theorem s_cast (d : TightFiveData B) (i : Fin 13) :
    (d.s i : ℝ) = ∑ j ∈ singletonIndices B, lowRow B (d.L j) i := by
  simp [s,entry_cast]

theorem first_moment (d : TightFiveData B) : (∑ i, d.t i) = 48 := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  simp_rw [d.t_cast]
  rw [sum_comm]
  have h (j : Fin 8) : (∑ i, lowRow B (d.L j) i)=6 := by
    simp only [lowRow,row_sum,low_degree,Nat.cast_ofNat]
  norm_num [h]

private theorem row_gram_fill (m : ℝ) (i j : Fin 8) :
    (if i=j then 6 else 3 + if TightFiveGram.singletonEdge i j then m else 0) =
      3 + (if i=j then 3 else 0) + if TightFiveGram.singletonEdge i j then m else 0 := by
  by_cases he : i=j
  · subst j
    have hn : ¬ TightFiveGram.singletonEdge i i := by
      intro ht
      rcases ht with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩ <;> exact (by decide : (0 : Fin 8) ≠ 1) (h₀.symm.trans h₁)
    simp [hn]
    norm_num
  · simp [he]

private theorem single_edge_sum (m : ℝ) (i : Fin 8) :
    (∑ j : Fin 8, if TightFiveGram.singletonEdge i j then m else 0) =
      (if i=0 then m else 0) + (if i=1 then m else 0) := by
  by_cases h0 : i=0
  · subst i
    simp [TightFiveGram.singletonEdge,show (0 : Fin 8) ≠ 1 by decide]
  by_cases h1 : i=1
  · subst i
    simp [TightFiveGram.singletonEdge,show (1 : Fin 8) ≠ 0 by decide]
  · simp [TightFiveGram.singletonEdge,h0,h1]

theorem second_moment (d : TightFiveData B) : (∑ i, (d.t i)^2) = 216+2*d.m := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,d.t_cast]
  have he (i : Fin 13) : (∑ j, lowRow B (d.L j) i)^2 =
      ∑ j, ∑ k, lowRow B (d.L j) i * lowRow B (d.L k) i := by
    rw [pow_two,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [he]
  rw [sum_comm]
  have hd (j : Fin 8) :
      (∑ i : Fin 13, ∑ k : Fin 8, lowRow B (d.L j) i * lowRow B (d.L k) i) =
        ∑ k, lowRow B (d.L j) ⬝ᵥ lowRow B (d.L k) := sum_comm
  simp_rw [hd,d.dot_at_low,row_gram_fill,sum_add_distrib,single_edge_sum]
  simp [sum_add_distrib]
  ring

theorem low_column_sum (d : TightFiveData B) (i : Fin 13) :
    (∑ x : LowSix B, lowRow B x i) + (d.s i : ℝ)=2*(d.t i : ℝ) := by
  classical
  let ix : LowSix B → Fin 8 := fun x => (d.supports x).choose
  have hix (x : LowSix B) : lowRow B (d.L (ix x))=lowRow B x := (d.supports x).choose_spec
  have hf (j : Fin 8) :
      (univ.filter fun x : LowSix B => ix x=j) =
        (univ.filter fun x : LowSix B => lowRow B x=lowRow B (d.L j)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    rw [← hix x]
    exact d.distinct.eq_iff.symm
  have hg (j : Fin 8) :
      (∑ x ∈ univ.filter (fun x : LowSix B => ix x=j), lowRow B x i) =
        (if j.val < positiveCount B 6 3 then (1 : ℝ) else 2) * lowRow B (d.L j) i := by
    rw [hf j]
    have hcon : (∑ x ∈ univ.filter (fun x : LowSix B => lowRow B x=lowRow B (d.L j)),
        lowRow B x i) =
      ∑ _x ∈ univ.filter (fun x : LowSix B => lowRow B x=lowRow B (d.L j)), lowRow B (d.L j) i := by
      exact sum_congr rfl (fun x hx => congrFun (mem_filter.mp hx).2 i)
    rw [hcon,sum_const,nsmul_eq_mul,d.fibre]
    split_ifs <;> norm_num
  rw [← sum_fiberwise (univ : Finset (LowSix B)) ix (fun x => lowRow B x i),sum_congr rfl (fun j _ => hg j),
    d.t_cast,d.s_cast,singletonIndices,sum_filter,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

private theorem high_trace_arithmetic (a b t s : ℝ) (h₁ : a+b=28) (h₂ : b+s=2*t) :
    a=28-2*t+s := by linarith only [h₁,h₂]

theorem high_column_sum (d : TightFiveData B) (h : CoverData B) (i : Fin 13) :
    (∑ y ∈ highPoints B 6, row B y i)=28-2*(d.t i : ℝ)+(d.s i : ℝ) := by
  have hc : (∑ x : Pt, row B x i)=28 := by
    simp only [AffineCapacity.row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he : (univ.filter fun x : Pt => x ∈ B i)=B i := by ext x; simp
    rw [he,h.size]
    rfl
  have hh := sum_sdiff (f := fun x : Pt => row B x i) (subset_univ (lowPoints B 6))
  rw [hc,← sum_coe_sort (lowPoints B 6) (fun x => row B x i)] at hh
  change (∑ y ∈ highPoints B 6, row B y i) + (∑ x : LowSix B, lowRow B x i)=28 at hh
  have hlow := d.low_column_sum i
  exact high_trace_arithmetic _ _ _ _ hh hlow


private theorem nat_sub_floor (a b : ℕ) (h : b≤a) : a=b+(a-b) := by omega

theorem high_degree_eq (h : CoverData B) {y : Pt} (hy : y ∈ highPoints B 6) :
    indexedDegree B y=7+degreeExcess B y :=
  nat_sub_floor _ _ (high_degree B 6 h.degree hy)

theorem high_pair_eq (d : TightFiveData B) (h : CoverData B) (j : Fin 8)
    {y : Pt} (hy : y ∈ highPoints B 6) :
    indexedSubsetDegree B {(d.L j).val,y}=3+excess B 3 (d.L j).val y := by
  have hne := low_ne_high B 6 (d.L j) hy
  simpa only [excess,if_neg hne] using nat_sub_floor _ _ (h.pair _ _ hne)

theorem twin_excess_zero (d : TightFiveData B) {j : Fin 8}
    (hj : positiveCount B 6 3 ≤ j.val) {y : Pt} (hy : y ∈ highPoints B 6) :
    excess B 3 (d.L j).val y=0 := by
  have hd : deficit B 6 3 (d.L j)=0 := Nat.eq_zero_of_not_pos
    (fun hp => (not_lt_of_ge hj) ((d.positive_iff j).mp hp))
  have hlo : excess B 3 (d.L j).val y ≤ deficit B 6 3 (d.L j) :=
    single_le_sum (fun _ _ => Nat.zero_le _) hy
  exact Nat.eq_zero_of_le_zero (hlo.trans_eq hd)

theorem twin_high_pair (d : TightFiveData B) (h : CoverData B) {j : Fin 8}
    (hj : positiveCount B 6 3 ≤ j.val) {y : Pt} (hy : y ∈ highPoints B 6) :
    indexedSubsetDegree B {(d.L j).val,y}=3 := by
  rw [d.high_pair_eq h j hy,d.twin_excess_zero hj hy,add_zero]

private theorem regular_excess_zero (x : LowSix B) {y : Pt} (hy : y ∈ regular B) :
    excess B 3 x.val y=0 := by
  simp [excess,(mem_filter.mp hy).2.2 x]

theorem exception_degree_sum (B : Blocks) :
    (∑ y ∈ exceptions B, degreeExcess B y)=eta B 6 := by
  have hs := sum_sdiff (f := degreeExcess B) (regular_mem_high B)
  change (∑ y ∈ exceptions B, degreeExcess B y) + (∑ y ∈ regular B, degreeExcess B y)=eta B 6 at hs
  have hz : (∑ y ∈ regular B, degreeExcess B y)=0 := by
    apply sum_eq_zero
    intro y hy
    simp [degreeExcess,regular_degree B 6 3 hy]
  rwa [hz,add_zero] at hs

theorem exception_singleton_sum (d : TightFiveData B) (j : Fin 8)
    (hj : j.val < positiveCount B 6 3) :
    (∑ y ∈ exceptions B, excess B 3 (d.L j).val y)=3-d.m := by
  have hs := sum_sdiff (f := fun y => excess B 3 (d.L j).val y) (regular_mem_high B)
  have hz : (∑ y ∈ regular B, excess B 3 (d.L j).val y)=0 :=
    sum_eq_zero (fun y hy => regular_excess_zero (d.L j) hy)
  rw [hz,add_zero] at hs
  exact hs.trans (d.singleton_deficit j hj)

theorem exception_nonzero (d : TightFiveData B) (h : CoverData B) {y : Pt}
    (hy : y ∈ exceptions B) :
    1≤degreeExcess B y + ∑ j ∈ singletonIndices B, excess B 3 (d.L j).val y := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have h₁ := Nat.eq_zero_of_add_eq_zero_right hzero
  have h₂ := Nat.eq_zero_of_add_eq_zero_left hzero
  obtain ⟨hhigh,hnreg⟩ := mem_sdiff.mp hy
  apply hnreg
  refine mem_filter.mpr ⟨hhigh,?_,?_⟩
  · rw [high_degree_eq h hhigh,h₁,add_zero]
  · intro x
    obtain ⟨j,hj⟩ := d.supports x
    have hpair : indexedSubsetDegree B {x.val,y}=indexedSubsetDegree B {(d.L j).val,y} := by
      rw [BoundaryIncidence.pair_comm B x.val y,BoundaryIncidence.pair_comm B (d.L j).val y]
      exact pair_eq_of_row_eq_right B hj.symm
    rw [hpair,d.high_pair_eq h j hhigh]
    have hz : excess B 3 (d.L j).val y=0 := by
      by_cases hlt : j.val < positiveCount B 6 3
      · have hm : j ∈ singletonIndices B := mem_filter.mpr ⟨mem_univ _,hlt⟩
        have hle := single_le_sum (f := fun k => excess B 3 (d.L k).val y)
          (fun _ _ => Nat.zero_le _) hm
        exact Nat.eq_zero_of_le_zero (hle.trans_eq h₂)
      · exact d.twin_excess_zero (not_lt.mp hlt) hhigh
    rw [hz,add_zero]

theorem exception_charge_sum (d : TightFiveData B) :
    (∑ y ∈ exceptions B, (degreeExcess B y +
      ∑ j ∈ singletonIndices B, excess B 3 (d.L j).val y)) =
      eta B 6 + positiveCount B 6 3*(3-d.m) := by
  rw [sum_add_distrib,exception_degree_sum,sum_comm]
  have he : (∑ j ∈ singletonIndices B, ∑ y ∈ exceptions B, excess B 3 (d.L j).val y) =
      ∑ _j ∈ singletonIndices B, (3-d.m) := by
    exact sum_congr rfl (fun j hj => d.exception_singleton_sum j (mem_filter.mp hj).2)
  rw [he,sum_const,Nat.nsmul_eq_mul,d.singleton_card]

private theorem exception_card_calc (r n u e : ℕ) (h₁ : r+n=u) (h₂ : u+e=40) :
    r=40-e-n := by omega

theorem exception_card (B : Blocks) (h : CoverData B) :
    (exceptions B).card = 40-eta B 6-(regular B).card :=
  exception_card_calc _ _ _ _ (card_sdiff_add_card_eq_card (regular_mem_high B)) (high_card_add_excess B h)

private theorem tight_positive (e p : ℕ) (h : e+p=2) : 0<e ∨ 0<p := by omega

theorem exception_card_bounds (d : TightFiveData B) (h : CoverData B)
    (ht : eta B 6+positiveCount B 6 3=2) :
    1≤(exceptions B).card ∧ (exceptions B).card≤eta B 6+positiveCount B 6 3*(3-d.m) := by
  have hlt := (tight_positive _ _ ht).elim (regular_card_lt_high_of_eta B)
    (regular_card_lt_high_of_pos B)
  have hct : (exceptions B).card+(regular B).card=(highPoints B 6).card :=
    card_sdiff_add_card_eq_card (regular_mem_high B)
  have hp : 0<(exceptions B).card := Nat.pos_of_ne_zero (fun he => by
    rw [he,zero_add] at hct
    exact (Nat.ne_of_lt hlt) hct)
  have hle := sum_le_sum (s := exceptions B)
    (fun y hy => d.exception_nonzero h hy)
  rw [exception_charge_sum] at hle
  exact ⟨hp,by simpa using hle⟩

/-- Incidence rows indexed by a finite set of actual points. -/
noncomputable def pointRows (B : Blocks) (A : Finset Pt) : Matrix (↥A) (Fin 13) ℝ :=
  Matrix.of fun x => row B x.val

def degreeSeven (B : Blocks) : Finset Pt :=
  (highPoints B 6).filter fun x => indexedDegree B x=7

noncomputable def projection (d : TightFiveData B) : Matrix (Fin 13) (Fin 13) ℝ :=
  fixedProjector d.augmented (TightFiveGram.inverse d.profile)

noncomputable def center (d : TightFiveData B) : Fin 13 → ℝ :=
  fixedCenter d.augmented (TightFiveGram.inverse d.profile) TightFiveGram.rhs

noncomputable def projectedRows (d : TightFiveData B) (A : Finset Pt) : Matrix (↥A) (Fin 13) ℝ :=
  Matrix.of fun x => d.projection *ᵥ row B x.val

noncomputable def highImage (d : TightFiveData B) (y : Pt) : Fin 9 → ℝ :=
  d.augmented *ᵥ row B y

noncomputable def projectedLength (d : TightFiveData B) (y : Pt) : ℝ :=
  (indexedDegree B y : ℝ) -
    d.highImage y ⬝ᵥ (TightFiveGram.inverse d.profile *ᵥ d.highImage y)

private theorem dot_one_row (x : Pt) :
    (1 : Fin 13 → ℝ) ⬝ᵥ row B x = (indexedDegree B x : ℝ) := by
  simp only [dotProduct,Pi.one_apply,one_mul,row_sum]

theorem high_image_low (d : TightFiveData B) (h : CoverData B) (j : Fin 8)
    {y : Pt} (hy : y ∈ highPoints B 6) :
    d.highImage y j.castSucc=3+ (excess B 3 (d.L j).val y : ℝ) := by
  change (d.augmented j.castSucc) ⬝ᵥ row B y=_
  simp only [d.augmented_low,dotProduct,lowRow,row_dot]
  rw [d.high_pair_eq h j hy,Nat.cast_add,Nat.cast_ofNat]

theorem high_image_last (d : TightFiveData B) (h : CoverData B) {y : Pt}
    (hy : y ∈ highPoints B 6) : d.highImage y (Fin.last 8)=7+(degreeExcess B y : ℝ) := by
  change d.augmented (Fin.last 8) ⬝ᵥ row B y=_
  rw [d.augmented_last]
  rw [dot_one_row,high_degree_eq h hy,Nat.cast_add,Nat.cast_ofNat]

private theorem regular_image (d : TightFiveData B) (x : ↥(regular B)) :
    d.augmented *ᵥ (pointRows B (regular B) x)=TightFiveGram.rhs := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change d.augmented (Fin.last 8) ⬝ᵥ row B x.val = ((7 : ℤ) : ℝ)
    rw [d.augmented_last]
    rw [dot_one_row,regular_degree B 6 3 x.property]
    norm_num
  · change (d.augmented k.castSucc) ⬝ᵥ row B x.val = _
    simp only [d.augmented_low,dotProduct,lowRow,row_dot,
      (mem_filter.mp x.property).2.2 (d.L k)]
    have he : ∀ k : Fin 8, TightFiveGram.rhsInt k.castSucc=3 := by decide
    change ((3 : ℕ) : ℝ) = (TightFiveGram.rhsInt k.castSucc : ℝ)
    rw [he]
    rfl

private theorem degree_seven_pair (h : CoverData B) (x y : Pt)
    (hx : indexedDegree B x=7) : 3 ≤ indexedSubsetDegree B {x,y} := by
  by_cases he : x=y
  · subst y
    rw [pair_self,hx]
    decide
  · exact h.pair _ _ he

private theorem total_budget_calc (a : ℕ) (h : a+162=196) : a=34 := by omega

private theorem degree_seven_budget (h : CoverData B) {x : Pt} (hx : indexedDegree B x=7) :
    (∑ y : Pt, (indexedSubsetDegree B {x,y}-3))=34 := by
  have he := sum_congr (show (univ : Finset Pt)=univ from rfl)
    (fun y _ => Nat.sub_add_cancel (degree_seven_pair h x y hx))
  rw [sum_add_distrib,BoundaryRank.indexed_pair_sum_of_uniform B h.size,hx] at he
  apply total_budget_calc
  simpa using he

private theorem degree_seven_data (h : CoverData B) (A : Finset Pt)
    (hA : ∀ x ∈ A, indexedDegree B x=7) :
    (∀ x i, pointRows B A x i=0 ∨ pointRows B A x i=1) ∧
    (∀ x, (∑ i, pointRows B A x i)=7) ∧
    (∀ x y, 3≤pointRows B A x ⬝ᵥ pointRows B A y) ∧
    (∀ x, (∑ y, ((pointRows B A x ⬝ᵥ pointRows B A y) - 3))≤34) := by
  refine ⟨fun x i => row_binary B x.val i,?_,?_,?_⟩
  · intro x
    change (∑ i, row B x.val i)=7
    rw [row_sum,hA _ x.property]
    rfl
  · intro x y
    change (3 : ℝ) ≤ (∑ i, row B x.val i*row B y.val i)
    rw [row_dot]
    exact Nat.cast_le.mpr (degree_seven_pair h _ _ (hA _ x.property))
  · intro x
    have hf (y : ↥A) : pointRows B A x ⬝ᵥ pointRows B A y - 3 =
        ((indexedSubsetDegree B {x.val,y.val}-3 : ℕ) : ℝ) := by
      change (∑ i, row B x.val i*row B y.val i)-3=_
      rw [row_dot,Nat.cast_sub (degree_seven_pair h _ _ (hA _ x.property))]
      rfl
    simp only [hf,← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_coe_sort A (fun y => indexedSubsetDegree B {x.val,y} - 3)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (degree_seven_budget h (hA _ x.property))

private theorem covariance_rank_four_constant : (34 : ℝ)*(12-9)=102 := by norm_num

/-- The regular rows share the fixed center given by the full augmented inverse. -/
theorem normal_bounds (d : TightFiveData B) (h : CoverData B) (i : Fin 13) :
    let n : ℝ := (regular B).card
    let v := fixedVariance (pointRows B (regular B)) d.center i
    (n*(7-TightFiveGram.centerNorm d.profile)-102)*d.projection i i≤v ∧ v≤34*d.projection i i := by
  obtain ⟨hb,hd,hp,hc⟩ := degree_seven_data h (regular B) (fun _ hy => regular_degree B 6 3 hy)
  obtain ⟨_,_,hv⟩ := covariance_bounds_from_inverse d.augmented
    (TightFiveGram.inverse d.profile) TightFiveGram.rhs (pointRows B (regular B))
    (TightFiveGram.centerNorm d.profile) d.augmented_inverse
    (TightFiveGram.inverse_transpose _) (TightFiveGram.center_norm_exact _)
    (TightFiveGram.three_le_centerNorm _) d.regular_image hb hd hp hc
  simpa only [projection,center,Fintype.card_coe,Fintype.card_fin,Nat.cast_ofNat,
    covariance_rank_four_constant] using hv i

/-- Each exceptional point satisfies its own bound at its projected center. -/
theorem exception_bound (d : TightFiveData B) (y : Pt) (i : Fin 13) :
    (row B y i - fixedCenter d.augmented (TightFiveGram.inverse d.profile) (d.highImage y) i)^2
      ≤ d.projection i i * d.projectedLength y := by
  have he := fixedProjector_residual_sq_le d.augmented (TightFiveGram.inverse d.profile)
    d.augmented_inverse (TightFiveGram.inverse_transpose _) (row B y) (row_binary B y) i
  simpa only [projection,projectedLength,highImage,row_sum] using he

private theorem twin_edge_false {j k : Fin 8}
    (hj : positiveCount B 6 3 ≤ j.val) (hk : positiveCount B 6 3 ≤ k.val)
    (he : TightFiveGram.singletonEdge j k) : positiveCount B 6 3 < 2 := by
  have hn : positiveCount B 6 3 ≤ 0 := by
    rcases he with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact hj
    · exact hk
  exact hn.trans_lt (by decide)

private theorem twin_dot (d : TightFiveData B) {j k : Fin 8}
    (hj : positiveCount B 6 3 ≤ j.val) (hk : positiveCount B 6 3 ≤ k.val) :
    lowRow B (d.L j) ⬝ᵥ lowRow B (d.L k) = if j=k then 6 else 3 := by
  rw [d.dot_at_low]
  split_ifs with hij he
  · rfl
  · rw [d.m_zero (twin_edge_false hj hk he),Nat.cast_zero,add_zero]
  · rw [add_zero]

/-- The spectral bounds remain valid after including every exceptional point of degree seven. -/
theorem uniform_bounds (d : TightFiveData B) (h : CoverData B) :
    let A := degreeSeven B
    let Z := d.projectedRows A
    let T := (Zᵀ * Z).trace
    T=(∑ x : ↥A, d.projectedLength x.val) ∧
      ((34:ℝ) • d.projection-Zᵀ*Z).PosSemidef ∧
      ∀ i, (T-102)*d.projection i i≤(∑ x : ↥A, (Z x i)^2) ∧
        (∑ x : ↥A, (Z x i)^2)≤34*d.projection i i := by
  classical
  let A := degreeSeven B
  let T := (twinIndices B).image (Fin.castSucc : Fin 8 → Fin 9)
  have hA (x : Pt) (hx : x ∈ A) : indexedDegree B x=7 := (mem_filter.mp hx).2
  obtain ⟨hb,hd,hp,hc⟩ := degree_seven_data h A hA
  have hSum (k : Fin 9) (hk : k ∈ T) : (∑ i, d.augmented k i)=6 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    simp only [d.augmented_low,lowRow,row_sum,low_degree,Nat.cast_ofNat]
  have hGram (k : Fin 9) (hk : k ∈ T) (l : Fin 9) (hl : l ∈ T) :
      d.augmented k ⬝ᵥ d.augmented l = if k=l then 6 else 3 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    simpa only [d.augmented_low,Fin.castSucc_inj] using
      d.twin_dot (mem_filter.mp hj).2 (mem_filter.mp hq).2
  have htwin (x : ↥A) (k : Fin 9) (hk : k ∈ T) : pointRows B A x ⬝ᵥ d.augmented k=3 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    rw [dotProduct_comm,d.augmented_low]
    change (∑ i, row B (d.L j).val i * row B x.val i)=_
    rw [row_dot,d.twin_high_pair h (mem_filter.mp hj).2 (mem_filter.mp x.property).1]
    rfl
  obtain ⟨g0,hg0,hNorm,hFloor,hg⟩ := exists_uniform_center d.augmented
    (TightFiveGram.inverse d.profile) (pointRows B A) T (Fin.last 8)
    d.augmented_inverse (TightFiveGram.inverse_transpose _) d.augmented_last hSum hGram hd htwin
  let η0 : ℝ := (4*(T.card:ℝ)+49)/((T.card:ℝ)+13)
  obtain ⟨_,htr,hPSD,hv⟩ := uniform_covariance_bounds_from_inverse d.augmented
    (TightFiveGram.inverse d.profile) (pointRows B A) g0 η0
    d.augmented_inverse (TightFiveGram.inverse_transpose _) hg0 hNorm hFloor hg hb hd hp hc
  dsimp only
  refine ⟨?_,hPSD,?_⟩
  · have hh : (((d.projectedRows A)ᵀ)*(d.projectedRows A)).trace =
        ∑ x : ↥A, (7-d.highImage x.val ⬝ᵥ (TightFiveGram.inverse d.profile *ᵥ d.highImage x.val)) := htr
    change (((d.projectedRows A)ᵀ)*(d.projectedRows A)).trace=_
    rw [hh]
    apply sum_congr rfl
    intro x _
    change (7 : ℝ) - d.highImage x.val ⬝ᵥ
      (TightFiveGram.inverse d.profile *ᵥ d.highImage x.val)=d.projectedLength x.val
    rw [projectedLength,hA _ x.property,Nat.cast_ofNat]
  · intro i
    simpa only [Fintype.card_fin,Nat.cast_ofNat,covariance_rank_four_constant] using hv i


end TightFiveData

private def boolInteger (b : Bool) : ℤ := if b then 1 else 0
private def boolNatural (b : Bool) : ℕ := if b then 1 else 0
private def tailCount (b : Fin 8 → Bool) : ℕ := ∑ j : Fin 6, boolNatural (b j.succ.succ)
private def m2Column (b : Fin 8 → Bool) : Fin 9 → ℤ :=
  Fin.append (fun j => boolInteger (b j)) ![1]

private def M2Entries (b : Fin 8 → Bool) : Prop :=
  let u : ℤ := tailCount b
  let v := m2Column b
  303 - v ⬝ᵥ (TightFiveGram.inverseNumerator 2 *ᵥ v) = 36-35*u+5*u^2 ∧
    v ⬝ᵥ (TightFiveGram.inverseNumerator 2 *ᵥ TightFiveGram.rhsInt)=204-15*u

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem m2_entries_01 :
    ∀ a b c d e f : Bool, M2Entries ![false,true,a,b,c,d,e,f] := by
  intro a b
  cases a <;> cases b <;> unfold M2Entries <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem m2_entries_10 :
    ∀ a b c d e f : Bool, M2Entries ![true,false,a,b,c,d,e,f] := by
  intro a b
  cases a <;> cases b <;> unfold M2Entries <;> decide

private theorem m2_entries_checked (b : Fin 8 → Bool) (hne : b 0≠b 1) : M2Entries b := by
  have hx : ![b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7]=b := by
    funext i
    fin_cases i <;> rfl
  rw [← hx]
  cases h0 : b 0 <;> cases h1 : b 1
  · exact (hne (h0.trans h1.symm)).elim
  · exact m2_entries_01 _ _ _ _ _ _
  · exact m2_entries_10 _ _ _ _ _ _
  · exact (hne (h0.trans h1.symm)).elim

private theorem projector_numerator (x y : ℝ) (h : 303-x=y) :
    1-x/303=y/303 := by linarith only [h]

private theorem m2Entries_real (b : Fin 8 → Bool) (hne : b 0≠b 1) :
    let u : ℝ := tailCount b
    let v : Fin 9 → ℝ := fun j => (m2Column b j : ℝ)
    1-v ⬝ᵥ (TightFiveGram.inverse 2 *ᵥ v)=(36-35*u+5*u^2)/303 ∧
      v ⬝ᵥ (TightFiveGram.inverse 2 *ᵥ TightFiveGram.rhs)=(204-15*u)/303 := by
  dsimp only
  have he := m2_entries_checked b hne
  constructor
  · rw [TightFiveGram.inverse_dot_cast]
    change 1-((m2Column b ⬝ᵥ (TightFiveGram.inverseNumerator 2 *ᵥ m2Column b) : ℤ) : ℝ)/303=_
    apply projector_numerator
    have hc := congrArg (fun x : ℤ => (x : ℝ)) he.1
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using hc
  · change (fun j => (m2Column b j : ℝ)) ⬝ᵥ
      (TightFiveGram.inverse 2 *ᵥ fun j => (TightFiveGram.rhsInt j : ℝ))=_
    rw [TightFiveGram.inverse_dot_cast]
    change ((m2Column b ⬝ᵥ (TightFiveGram.inverseNumerator 2 *ᵥ TightFiveGram.rhsInt) : ℤ) : ℝ)/303=_
    congr 1
    have hc := congrArg (fun x : ℤ => (x : ℝ)) he.2
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hc

private theorem unequal_bits_one (a b : Bool) (hne : a≠b) : boolNatural a+boolNatural b=1 := by
  cases a <;> cases b <;> first | exact (hne rfl).elim | decide

private theorem tailCount_le (b : Fin 8 → Bool) : tailCount b≤6 := by
  calc
    _ ≤ ∑ _j : Fin 6, (1 : ℕ) := sum_le_sum fun i _ => by
      unfold boolNatural
      split_ifs <;> decide
    _ = _ := by simp

private theorem m2_singleton_indices :
    ((univ : Finset (Fin 8)).filter fun x => x.val<2) = {0,1} := by decide

private theorem sum_tails_eq (b : Fin 8 → Bool) :
    (∑ j, boolNatural (b j))=boolNatural (b 0)+boolNatural (b 1)+tailCount b := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

private theorem m2_column_count_arithmetic (a c k : ℝ)
    (h : a+c=28-2*(1+k)+1) (hc0 : 0≤c) (hc2 : c≤2) :
    25-2*k≤a ∧ a≤27-2*k := by constructor <;> linarith only [h,hc0,hc2]

private theorem m2_r_budget (p m e r n : ℕ) (hp : p=2) (hm : m=2) (he : e=0)
    (hb : r≤e+p*(3-m)) (hc : r+n+e=40) : r≤2 ∧ 38≤n := by
  subst p; subst m; subst e
  omega

private theorem cast_bool_entry (b : Bool) : (boolInteger b : ℝ)=(boolNatural b : ℝ) := by
  cases b <;> norm_num [boolInteger,boolNatural]

private def observedBits {B : Blocks} (d : TightFiveData B) (i : Fin 13) (j : Fin 8) : Bool :=
  decide ((d.L j).val ∈ B i)

private theorem observed_entry {B : Blocks} (d : TightFiveData B) (i : Fin 13) (j : Fin 8) :
    TightFiveData.entry B (d.L j).val i=boolNatural (observedBits d i j) := by
  by_cases h : (d.L j).val∈B i <;> simp [TightFiveData.entry,boolNatural,observedBits,h]

private theorem observed_column {B : Blocks} (d : TightFiveData B) (i : Fin 13) :
    (fun j => d.augmented j i) = fun j => (m2Column (observedBits d i) j : ℝ) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [d.augmented_last]
    change (1 : ℝ) = ((1 : ℤ) : ℝ)
    exact Int.cast_one.symm
  · rw [d.augmented_low]
    have he : m2Column (observedBits d i) k.castSucc=boolInteger (observedBits d i k) := by
      change Fin.append _ (![1] : Fin 1 → ℤ) (k.castAdd 1)=_
      rw [Fin.append_left]
    rw [he,cast_bool_entry,← observed_entry]
    exact (TightFiveData.entry_cast B (d.L k).val i).symm

private theorem observed_bit_equiv {B : Blocks} (d : TightFiveData B) (i : Fin 13) (j : Fin 8) :
    lowRow B (d.L j) i=(boolNatural (observedBits d i j) : ℝ) := by
  rw [← observed_entry,TightFiveData.entry_cast]

private theorem nonneg_bit (r : ℝ) (h : r=0 ∨ r=1) : 0≤r := by rcases h with rfl|rfl <;> norm_num
private theorem bit_at_most_one (r : ℝ) (h : r=0 ∨ r=1) : r≤1 := by rcases h with rfl|rfl <;> norm_num

private theorem m2_column_endpoints_checked : ∀ k : Fin 7,
    let j : ℤ := k.val
    let q := 36-35*j+5*j^2
    let g := 204-15*j
    34*303*q < (25-2*j)*(303^2-606*g)+38*g^2 ∧
      34*303*q < (27-2*j)*(303^2-606*g)+38*g^2 := by
  decide

private theorem m2_column_endpoints (k : ℕ) (hk : k ≤ 6) :
    let j : ℝ := k
    let q := 36-35*j+5*j^2
    let g := 204-15*j
    34*303*q < (25-2*j)*(303^2-606*g)+38*g^2 ∧
      34*303*q < (27-2*j)*(303^2-606*g)+38*g^2 := by
  dsimp only
  have hh := m2_column_endpoints_checked ⟨k,Nat.lt_succ_of_le hk⟩
  dsimp only at hh
  have cast_lt (a b : ℤ) (hab : a<b) : (a : ℝ)<b := Int.cast_lt.mpr hab
  constructor
  · simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast] using cast_lt _ _ hh.1
  · simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast] using cast_lt _ _ hh.2

private theorem m2_scale_variance (a n q g : ℝ)
    (hv : a*(1-2*(g/303))+n*(g/303)^2 ≤ 34*(q/303)) :
    a*(303^2-606*g)+n*g^2 ≤ 34*303*q := by
  have hh := mul_le_mul_of_nonneg_right hv (by norm_num : 0 ≤ (303 : ℝ)^2)
  convert hh using 1 <;> ring

private theorem m2_column_upper_impossible (a n lo hi q g : ℝ)
    (hn : 38 ≤ n) (ha : lo ≤ a) (hb : a ≤ hi)
    (hl : 34*303*q < lo*(303^2-606*g)+38*g^2)
    (hh : 34*303*q < hi*(303^2-606*g)+38*g^2)
    (hv : a*(303^2-606*g)+n*g^2 ≤ 34*303*q) : False := by
  have hz := mul_le_mul_of_nonneg_right hn (sq_nonneg g)
  by_cases hs : 0 ≤ 303^2-606*g
  · exact (not_lt_of_ge hv) (hl.trans_le (add_le_add (mul_le_mul_of_nonneg_right ha hs) hz))
  · exact (not_lt_of_ge hv) (hh.trans_le (add_le_add
      (mul_le_mul_of_nonpos_right hb (le_of_lt (lt_of_not_ge hs))) hz))

/-- Unequal singleton bits give the specified projector and center values.
At most two exceptional points then leave a normal-column total between
(25-2k) and (27-2k), where (k) is the twin-column count. -/
private theorem m2_column_impossible (k : ℕ) (hk : k ≤ 6)
    (a n : ℝ) (hn : 38 ≤ n) (ha : 25-2*(k:ℝ) ≤ a) (hb : a ≤ 27-2*(k:ℝ))
    (hv : a*(1-2*((204-15*(k:ℝ))/303))+n*((204-15*(k:ℝ))/303)^2 ≤
      34*((36-35*(k:ℝ)+5*(k:ℝ)^2)/303)) : False := by
  obtain ⟨hl,hh⟩ := m2_column_endpoints k hk
  exact m2_column_upper_impossible _ _ _ _ _ _ hn ha hb hl hh
    (m2_scale_variance _ _ _ _ hv)


private theorem m2_exception_charge_limit {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (he : eta B 6=0) (hp : positiveCount B 6 3=2) (hm : d.m=2) :
    (TightFiveData.exceptions B).card≤2 ∧ 38≤(regular B).card := by
  have ht : eta B 6+positiveCount B 6 3=2 := by rw [he,hp]
  have hc := card_sdiff_add_card_eq_card (regular_mem_high B)
  have hh := high_card_add_excess B h
  rw [← hc] at hh
  exact m2_r_budget _ _ _ _ _ hp hm he (d.exception_card_bounds h ht).2 hh


private theorem two_exception_sizes (r : ℕ) (hr : 1≤r) (hb : r≤2) :
    r=1 ∨ r=2 := by omega

private theorem split_exception_charges (a b c d : ℕ) (h₀ : a+c=1) (h₁ : b+d=1)
    (ha : 1≤a+b) (hc : 1≤c+d) :
    (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (c=1 ∧ d=0 ∧ a=0 ∧ b=1) := by omega

open TightFiveData in
/-- At mutual excess two, the two singletons each spend one unit on the
exceptional points. The two profiles are stated up to the order of those points. -/
theorem TightFiveData.m2_exception_profiles {B : Blocks} (d : TightFiveData B)
    (h : CoverData B) (he : eta B 6=0) (hp : positiveCount B 6 3=2) (hm : d.m=2) :
    let E := TightFiveData.exceptions B
    let e₀ := excess B 3 (d.L 0).val
    let e₁ := excess B 3 (d.L 1).val
    (∃ y : Pt, E={y} ∧ TightFiveData.degreeExcess B y=0 ∧ e₀ y=1 ∧ e₁ y=1) ∨
    (∃ y z : Pt, y≠z ∧ E={y,z} ∧ TightFiveData.degreeExcess B y=0 ∧
      TightFiveData.degreeExcess B z=0 ∧ e₀ y=1 ∧ e₁ y=0 ∧ e₀ z=0 ∧ e₁ z=1) := by
  classical
  dsimp only
  have ht : eta B 6+positiveCount B 6 3=2 := by rw [he,hp]
  obtain ⟨hlo,_⟩ := d.exception_card_bounds h ht
  obtain ⟨hhi,_⟩ := m2_exception_charge_limit d h he hp hm
  let E := exceptions B
  let e₀ := excess B 3 (d.L 0).val
  let e₁ := excess B 3 (d.L 1).val
  have hd (y : Pt) (hy : y ∈ E) : degreeExcess B y=0 := by
    have hh := single_le_sum (f := degreeExcess B) (fun _ _ => Nat.zero_le _) hy
    rw [exception_degree_sum,he] at hh
    exact Nat.eq_zero_of_le_zero hh
  have hs₀ : (∑ y ∈ E, e₀ y)=1 := by
    have hx : (0 : Fin 8).val < positiveCount B 6 3 := by rw [hp]; decide
    simpa [e₀,hm] using d.exception_singleton_sum 0 hx
  have hs₁ : (∑ y ∈ E, e₁ y)=1 := by
    have hx : (1 : Fin 8).val < positiveCount B 6 3 := by rw [hp]; decide
    simpa [e₁,hm] using d.exception_singleton_sum 1 hx
  have hn (y : Pt) (hy : y ∈ E) : 1≤e₀ y+e₁ y := by
    have hh := d.exception_nonzero h hy
    rw [hd y hy,zero_add,singletonIndices,hp,m2_singleton_indices,
      sum_insert (by decide : (0 : Fin 8) ∉ ({1} : Finset (Fin 8))),sum_singleton] at hh
    exact hh
  rcases two_exception_sizes _ hlo hhi with hc | hc
  · obtain ⟨y,hy⟩ := card_eq_one.mp hc
    change E={y} at hy
    have hy' : y∈E := hy.symm ▸ mem_singleton_self y
    rw [hy,sum_singleton] at hs₀ hs₁
    exact Or.inl ⟨y,hy,hd y hy',hs₀,hs₁⟩
  · obtain ⟨y,z,hyz,hy⟩ := card_eq_two.mp hc
    change E={y,z} at hy
    have hym : y∈E := hy.symm ▸ mem_insert_self y {z}
    have hzm : z∈E := hy.symm ▸ mem_insert_of_mem (mem_singleton_self z)
    rw [hy,sum_insert (not_mem_singleton.mpr hyz),sum_singleton] at hs₀ hs₁
    rcases split_exception_charges _ _ _ _ hs₀ hs₁ (hn y hym) (hn z hzm)
      with ⟨ha,hb,hc,hd'⟩ | ⟨ha,hb,hc,hd'⟩
    · exact Or.inr ⟨y,z,hyz,hy,hd y hym,hd z hzm,ha,hb,hc,hd'⟩
    · exact Or.inr ⟨z,y,Ne.symm hyz,hy.trans (Finset.pair_comm y z),
        hd z hzm,hd y hym,ha,hb,hc,hd'⟩

private theorem m2_equal_coordinate {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (he : eta B 6=0) (hp : positiveCount B 6 3=2) (hm : d.m=2) (i : Fin 13) :
    lowRow B (d.L 0) i = lowRow B (d.L 1) i := by
  classical
  let b := observedBits d i
  by_cases hh : b 0=b 1
  · rw [observed_bit_equiv d i 0,observed_bit_equiv d i 1]
    exact congrArg (fun q : Bool => (boolNatural q : ℝ)) hh
  exfalso
  let k := tailCount b
  have hs1 := unequal_bits_one _ _ hh
  have ht : d.t i=1+k := by
    simp only [TightFiveData.t,observed_entry]
    exact (sum_tails_eq b).trans (congrArg (fun n : ℕ => n+k) hs1)
  have hs : d.s i=1 := by
    unfold TightFiveData.s TightFiveData.singletonIndices
    rw [hp,m2_singleton_indices,sum_insert (by decide : (0 : Fin 8) ∉ ({1} : Finset (Fin 8))),sum_singleton]
    simpa only [observed_entry] using hs1
  have hprofile : d.profile=2 := Fin.ext hm
  obtain ⟨hq,hg⟩ := m2Entries_real b hh
  have hq' : d.projection i i=(36-35*(k : ℝ)+5*(k : ℝ)^2)/303 := by
    unfold TightFiveData.projection
    rw [fixedProjector_diag,observed_column,hprofile]
    exact hq
  have hg' : d.center i=(204-15*(k : ℝ))/303 := by
    unfold TightFiveData.center
    rw [fixedCenter_apply,observed_column,hprofile]
    exact hg
  let A := regular B
  let a : ℝ := ∑ x : ↥A, TightFiveData.pointRows B A x i
  let E := TightFiveData.exceptions B
  let c : ℝ := ∑ x ∈ E, row B x i
  obtain ⟨hE,hn⟩ := m2_exception_charge_limit d h he hp hm
  have hc0 : 0≤c := sum_nonneg fun x _ => nonneg_bit _ (row_binary B x i)
  have hc2 : c≤2 := calc
    c ≤ ∑ _x ∈ E, (1 : ℝ) := sum_le_sum (fun x _ => bit_at_most_one _ (row_binary B x i))
    _ = (E.card : ℝ) := by simp
    _ ≤ 2 := Nat.cast_le.mpr hE
  have ha : a+c = 28-2*(1+(k : ℝ))+1 := by
    have hsum := sum_sdiff (f := fun x => row B x i) (regular_mem_high B)
    rw [← sum_coe_sort (regular B) (fun x => row B x i),d.high_column_sum h i,ht,hs] at hsum
    change c+a=28-2*((1+k : ℕ) : ℝ)+((1 : ℕ) : ℝ) at hsum
    simpa only [Nat.cast_add,Nat.cast_one,add_comm c a] using hsum
  obtain ⟨hl,hu⟩ := m2_column_count_arithmetic _ _ _ ha hc0 hc2
  have hv := (d.normal_bounds h i).2
  rw [fixedVariance_eq_column_total _ _ _ (fun x => row_binary B x.val i),hg',hq',Fintype.card_coe] at hv
  exact m2_column_impossible k (tailCount_le b) a (A.card : ℝ) (Nat.cast_le.mpr hn) hl hu hv

/-- Two singleton supports with mutual excess two would agree in every column. -/
theorem no_corank_five_tight_m2 {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (he : eta B 6=0) (hp : positiveCount B 6 3=2) (hm : d.m=2) : False := by
  have hrows : lowRow B (d.L 0)=lowRow B (d.L 1) := funext (m2_equal_coordinate d h he hp hm)
  exact (by decide : (0 : Fin 8) ≠ 1) (d.distinct hrows)

end Cover54

