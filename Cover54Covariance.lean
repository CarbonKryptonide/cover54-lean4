import Cover54Corank4
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Star
import Mathlib.Tactic

namespace Cover54

open Matrix Finset
open scoped Matrix

variable {n m : Type*} [Fintype n] [Fintype m]


private theorem fixed_diagonal_arithmetic (d q v : ℝ)
    (h₁ : 34*q-v ≤ d*q) (h₂ : 0 ≤ 34*q-v) : (34-d)*q ≤ v ∧ v≤34*q := by
  rw [sub_mul]
  constructor <;> linarith only [h₁,h₂]

private theorem cov_constant_nonneg (a c : ℝ) (hc : 0≤c) : 0≤a*(c*a) := by
  calc
    0 ≤ c*a^2 := mul_nonneg hc (sq_nonneg a)
    _ = a*(c*a) := by ring

private theorem cov_pair_inequality (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem gram_quadratic (R : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem trace_gram (R : Matrix m n ℝ) :
    trace (Rᵀ * R) = ∑ i, ∑ j, (R i j)^2 := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, transpose_apply, pow_two]
  exact sum_comm

/-- The Rayleigh quotient of a positive semidefinite matrix is bounded by its trace.
The factorization into a Gram matrix follows from Mathlib's spectral theorem. -/
private theorem psd_trace_bound (B : Matrix n n ℝ) (hB : B.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤ B.trace * (x ⬝ᵥ x) := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  have he : Rᴴ = Rᵀ := by ext i j; simp
  rw [he] at hR
  rw [hR, gram_quadratic, trace_gram]
  simp only [dotProduct, ← pow_two]
  rw [sum_mul]
  exact sum_le_sum (fun i _ => sum_mul_sq_le_sq_mul_sq univ (R i) x)

theorem coordinate_quad [DecidableEq n] (B : Matrix n n ℝ) (i : n) :
    (Pi.single i 1 : n → ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- An upper bound on a Gram matrix compressed by an orthogonal projector
and the trace of its complement give an exact lower bound on each diagonal. -/
theorem projected_diagonal_bounds (P A : Matrix n n ℝ) (d : ℝ)
    (hs : Pᵀ = P) (hP : P * P = P) (hA : A * P = A)
    (hupper : ((34 : ℝ) • P - A).PosSemidef)
    (htrace : ((34 : ℝ) • P - A).trace = d) (i : n) :
    (34 - d) * P i i ≤ A i i ∧ A i i ≤ 34 * P i i := by
  classical
  let B : Matrix n n ℝ := (34 : ℝ) • P - A
  let e : n → ℝ := Pi.single i 1
  let x : n → ℝ := P *ᵥ e
  have hB : B.PosSemidef := hupper
  have hBt : Bᵀ = B := by
    have ht := hB.1
    change Bᴴ = B at ht
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  have hBP : B * P = B := by
    simp only [B, sub_mul, smul_mul_assoc, hP, hA]
  have hPB : P * B = B := by
    have h := congrArg Matrix.transpose hBP
    simpa only [transpose_mul, hs, hBt] using h
  have hdiag : B i i = 34 * P i i - A i i := by simp [B, Matrix.smul_apply, smul_eq_mul]
  have hq : x ⬝ᵥ x = P i i := by
    change (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = _
    rw [← gram_quadratic, hs, hP]
    exact coordinate_quad P i
  have hBdiag : x ⬝ᵥ (B *ᵥ x) = B i i := by
    change (P *ᵥ e) ⬝ᵥ (B *ᵥ (P *ᵥ e)) = _
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs,
      mulVec_mulVec, mulVec_mulVec, hPB, hBP, dotProduct_comm]
    exact coordinate_quad B i
  have hRayleigh := psd_trace_bound B hB x
  change B.trace = d at htrace
  rw [htrace, hq, hBdiag, hdiag] at hRayleigh
  have hNonneg := hB.2 e
  rw [star_trivial] at hNonneg
  change 0 ≤ (Pi.single i 1 : n → ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) at hNonneg
  rw [coordinate_quad, hdiag] at hNonneg
  exact fixed_diagonal_arithmetic _ _ _ hRayleigh hNonneg

theorem dot_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_const_nonneg (x : n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ x ⬝ᵥ ((Matrix.of fun _ _ => c) *ᵥ x) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply]
  have hf : (∑ j, c * x j) = c * (∑ j, x j) := by rw [mul_sum]
  rw [hf]
  rw [← sum_mul]
  exact cov_constant_nonneg _ _ hc

/-- An entrywise nonnegative symmetric matrix inherits a Rayleigh bound from
an upper bound on its row sums. -/
theorem row_sum_bound (K : Matrix n n ℝ) (a : ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, (∑ j, K i j) ≤ a) (x : n → ℝ) :
    x ⬝ᵥ (K *ᵥ x) ≤ a * (x ⬝ᵥ x) := by
  have hleft : 2 * (x ⬝ᵥ (K *ᵥ x)) =
      ∑ i, ∑ j, K i j * (2 * x i * x j) := by
    simp only [dotProduct,Matrix.mulVec,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hright1 : (∑ i, ∑ j, K i j * (x i)^2) ≤ a * (x ⬝ᵥ x) := by
    simp only [dotProduct, ← sum_mul, mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (x i))
  have hsym : (∑ i, ∑ j, K i j * (x j)^2) = ∑ i, ∑ j, K i j * (x i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  have hbound : (∑ i, ∑ j, K i j * (2 * x i * x j)) ≤
      ∑ i, ∑ j, K i j * ((x i)^2 + (x j)^2) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (cov_pair_inequality _ _) (hn i j)
  simp_rw [mul_add, sum_add_distrib] at hbound
  rw [← hleft, hsym] at hbound
  linarith

/-- Transfer a Rayleigh bound for the row Gram matrix to the column Gram
matrix on a projector fixing the rows. -/
theorem gram_bound_on_projection (Z : Matrix m n ℝ) (P : Matrix n n ℝ)
    (hs : Pᵀ = P) (hp : P * P = P) (hz : Z * P = Z)
    (hrow : ∀ y : m → ℝ, y ⬝ᵥ ((Z * Zᵀ) *ᵥ y) ≤ 34 * (y ⬝ᵥ y)) :
    ((34 : ℝ) • P - Zᵀ * Z).PosSemidef := by
  classical
  refine ⟨?_,?_⟩
  · have ht : Pᴴ = P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, ht]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul]
  · intro x
    let u := P *ᵥ x
    let y := Z *ᵥ x
    have hPu : x ⬝ᵥ (P *ᵥ x) = u ⬝ᵥ u := by
      change x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x)
      rw [← gram_quadratic, hs, hp]
    have hZu : Z *ᵥ u = y := by
      change Z *ᵥ (P *ᵥ x) = Z *ᵥ x
      rw [mulVec_mulVec,hz]
    have hX : (Zᵀ *ᵥ y) ⬝ᵥ u = y ⬝ᵥ y := by
      rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose,hZu]
    have hCS : (y ⬝ᵥ y)^2 ≤ ((Zᵀ *ᵥ y) ⬝ᵥ (Zᵀ *ᵥ y)) * (u ⬝ᵥ u) := by
      rw [← hX]
      simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ (Zᵀ *ᵥ y) u
    have hb : ((Zᵀ *ᵥ y) ⬝ᵥ (Zᵀ *ᵥ y)) ≤ 34 * (y ⬝ᵥ y) := by
      rw [← gram_quadratic, transpose_transpose]
      exact hrow y
    have hnn := dot_self_nonneg u
    have hy0 := dot_self_nonneg y
    have hn : y ⬝ᵥ y ≤ 34 * (u ⬝ᵥ u) := by
      by_cases hzero : y ⬝ᵥ y = 0
      · rw [hzero]
        exact mul_nonneg (by norm_num) hnn
      · have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hy0 (fun he => hzero he.symm)
        have hprod := hCS.trans (mul_le_mul_of_nonneg_right hb hnn)
        have hprod' : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (34 * (u ⬝ᵥ u)) * (y ⬝ᵥ y) := by
          calc
            _ = (y ⬝ᵥ y)^2 := by ring
            _ ≤ 34 * (y ⬝ᵥ y) * (u ⬝ᵥ u) := hprod
            _ = _ := by ring
        exact le_of_not_gt (fun hneg => (not_lt_of_ge hprod') (mul_lt_mul_of_pos_right hneg hpos))
    rw [star_trivial,sub_mulVec,smul_mulVec_assoc,dotProduct_sub,dotProduct_smul,
      gram_quadratic,hPu]
    simpa [smul_eq_mul,u,y] using sub_nonneg.mpr hn

theorem mulVec_left_dot (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm _ y, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

theorem dot_self_binary {x : n → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) :
    x ⬝ᵥ x = ∑ i, x i := by
  apply sum_congr rfl
  intro i _
  rcases h i with hi | hi <;> norm_num [hi]


/-- Orthogonal projector onto the kernel of the augmented low-row matrix. -/
noncomputable def fixedProjector {κ : Type*} [Fintype κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  1 - Sᵀ * D * S

/-- Fixed center solving the augmented low-row constraints. -/
noncomputable def fixedCenter {κ : Type*} [Fintype κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (b : κ → ℝ) : Fin 13 → ℝ :=
  Sᵀ *ᵥ (D *ᵥ b)

noncomputable def centeredRows {α : Type*}
    (H : Matrix α (Fin 13) ℝ) (g : Fin 13 → ℝ) : Matrix α (Fin 13) ℝ :=
  Matrix.of fun a => H a - g

noncomputable def fixedVariance {α : Type*} [Fintype α]
    (H : Matrix α (Fin 13) ℝ) (g : Fin 13 → ℝ) (i : Fin 13) : ℝ :=
  ∑ a, (H a i - g i)^2

private theorem covariance_lower_coefficient (c r t : ℝ) (h : c = 34*r-t) :
    34-c=t-34*(r-1) := by linarith

/-- An exact inverse of the augmented low Gram matrix gives both fixed-center
variance bounds. The hypotheses use the actual normal-row degrees, pair floor,
and the row budget 34. -/
theorem covariance_bounds_from_inverse {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ (Fin 13) ℝ) (D : Matrix κ κ ℝ) (b : κ → ℝ)
    (H : Matrix α (Fin 13) ℝ) (η : ℝ)
    (hinv : S * Sᵀ * D = 1) (hDs : Dᵀ = D)
    (hNorm : b ⬝ᵥ (D *ᵥ b) = η) (hNormFloor : 3≤η)
    (hrow : ∀ a, S *ᵥ H a = b)
    (hbin : ∀ a i, H a i = 0 ∨ H a i = 1)
    (hdeg : ∀ a, (∑ i, H a i) = 7)
    (hpair : ∀ a c, 3 ≤ H a ⬝ᵥ H c)
    (hbudget : ∀ a, (∑ c, ((H a ⬝ᵥ H c)-3)) ≤ 34) :
    let P := fixedProjector S D
    let g := fixedCenter S D b
    let Z := centeredRows H g
    let t := (Fintype.card α : ℝ)*(7-η)
    P.trace = 13 - Fintype.card κ ∧
      (Zᵀ * Z).trace=t ∧
      ∀ i, (t-34*(12-Fintype.card κ))*P i i ≤ fixedVariance H g i ∧
        fixedVariance H g i ≤ 34*P i i := by
  classical
  dsimp only
  let C := Sᵀ * D
  let P := fixedProjector S D
  let g := fixedCenter S D b
  let Z := centeredRows H g
  let A := Zᵀ * Z
  have hSC : S * C = 1 := by
    dsimp [C]
    rwa [← Matrix.mul_assoc]
  have hPs : Pᵀ = P := by
    simp only [P,fixedProjector,transpose_sub,transpose_one,transpose_mul,
      transpose_transpose,hDs,Matrix.mul_assoc]
  have hSP : S * P = 0 := by
    change S * (1-C*S) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hSC,Matrix.one_mul,sub_self]
  have hP2 : P*P=P := by
    change (1-C*S)*P=P
    rw [sub_mul,one_mul,Matrix.mul_assoc,hSP,Matrix.mul_zero,sub_zero]
  have hg : S *ᵥ g = b := by
    change S *ᵥ (Sᵀ *ᵥ (D *ᵥ b)) = b
    rw [mulVec_mulVec,mulVec_mulVec,hinv,one_mulVec]
  have hdot (v : Fin 13 → ℝ) (hv : S *ᵥ v=b) : g ⬝ᵥ v=η := by
    change (Sᵀ *ᵥ (D *ᵥ b)) ⬝ᵥ v = η
    rw [mulVec_left_dot,transpose_transpose,hv,dotProduct_comm,hNorm]
  have hgg : g ⬝ᵥ g=η := hdot g hg
  have hHg (a : α) : H a ⬝ᵥ g=η := (dotProduct_comm _ _).trans (hdot _ (hrow a))
  have hgH (a : α) : g ⬝ᵥ H a=η := hdot _ (hrow a)
  have hZker (a : α) : S *ᵥ Z a=0 := by
    change S *ᵥ (H a-g)=0
    rw [mulVec_sub,hrow,hg,sub_self]
  have hZfix (a : α) : P *ᵥ Z a=Z a := by
    change (1-C*S) *ᵥ Z a=Z a
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec,hZker,mulVec_zero,sub_zero]
  have hZP : Z*P=Z := by
    ext a i
    have hi := congrFun (hZfix a) i
    change (Z a ᵥ* P) i=_
    rw [← mulVec_transpose,hPs,hi]
  have hGram (a c : α) : (Z * Zᵀ) a c = (H a ⬝ᵥ H c)-η := by
    change (H a-g) ⬝ᵥ (H c-g) = _
    simp only [sub_dotProduct,dotProduct_sub,hHg,hgH,hgg]
    ring
  let K : Matrix α α ℝ := Z * Zᵀ + Matrix.of (fun _ _ => η-3)
  have hK (a c : α) : K a c=(H a ⬝ᵥ H c)-3 := by
    simp only [K,Matrix.add_apply,Matrix.of_apply,hGram]
    ring
  have hKn (a c : α) : 0≤K a c := by rw [hK]; exact sub_nonneg.mpr (hpair _ _)
  have hKs (a c : α) : K a c=K c a := by rw [hK,hK,dotProduct_comm]
  have hKb (a : α) : (∑ c, K a c)≤34 := by simpa only [hK] using hbudget a
  have hRayleigh (v : α → ℝ) : v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) ≤ 34*(v ⬝ᵥ v) := by
    have hb := row_sum_bound K 34 hKn hKs hKb v
    change v ⬝ᵥ ((Z * Zᵀ + Matrix.of (fun _ _ => η-3)) *ᵥ v) ≤ _ at hb
    rw [add_mulVec,dotProduct_add] at hb
    exact (le_add_of_nonneg_right (dot_const_nonneg v _ (sub_nonneg.mpr hNormFloor))).trans hb
  have hPtrace : P.trace=13-Fintype.card κ := by
    change (1-C*S).trace=_
    rw [Matrix.trace_sub,Matrix.trace_mul_comm C S,hSC]
    simp [Matrix.trace_one]
  have hAtrace : A.trace=(Fintype.card α : ℝ)*(7-η) := by
    change (Zᵀ*Z).trace=_
    rw [trace_gram]
    have hsq (a : α) : (∑ i, (Z a i)^2)=7-η := by
      have hself : H a ⬝ᵥ H a=7 := (dot_self_binary (hbin a)).trans (hdeg a)
      have hr : Z a ⬝ᵥ Z a=7-η := by
        change (H a-g) ⬝ᵥ (H a-g)=_
        simp only [dotProduct_sub,sub_dotProduct,hself,hHg,hgH,hgg]
        ring
      simpa only [dotProduct,pow_two] using hr
    simp only [hsq,sum_const,card_univ,nsmul_eq_mul]
  let d : ℝ := 34*(13-Fintype.card κ)-(Fintype.card α : ℝ)*(7-η)
  have htrace : ((34 : ℝ) • P-A).trace=d := by
    rw [Matrix.trace_sub,Matrix.trace_smul,hPtrace,hAtrace]
    rfl
  have hAP : A*P=A := by
    change (Zᵀ*Z)*P=Zᵀ*Z
    rw [Matrix.mul_assoc,hZP]
  refine ⟨hPtrace,hAtrace,?_⟩
  intro i
  have hb := projected_diagonal_bounds P A d hPs hP2 hAP
    (gram_bound_on_projection Z P hPs hP2 hZP hRayleigh) htrace i
  have hv : A i i=fixedVariance H g i := by
    change (Zᵀ*Z) i i=_
    simp only [Matrix.mul_apply,transpose_apply,fixedVariance,Z,centeredRows,Matrix.of_apply,
      Pi.sub_apply,pow_two]
  have hc : 34-d=(Fintype.card α : ℝ)*(7-η)-34*(12-Fintype.card κ) := by
    dsimp [d]
    ring
  rw [hv,hc] at hb
  exact hb

theorem fixedProjector_diag {κ : Type*} [Fintype κ] (S : Matrix κ (Fin 13) ℝ)
    (D : Matrix κ κ ℝ) (i : Fin 13) :
    fixedProjector S D i i = 1 - ((fun j => S j i) ⬝ᵥ (D *ᵥ fun j => S j i)) := by
  simp only [fixedProjector,Matrix.sub_apply,Matrix.one_apply,if_pos rfl,Matrix.mul_assoc]
  rfl

theorem fixedCenter_apply {κ : Type*} [Fintype κ] (S : Matrix κ (Fin 13) ℝ)
    (D : Matrix κ κ ℝ) (b : κ → ℝ) (i : Fin 13) :
    fixedCenter S D b i = ((fun j => S j i) ⬝ᵥ (D *ᵥ b)) := rfl

private theorem expand_binary_variance (x c : ℝ) (h : x=0 ∨ x=1) :
    (x-c)^2=x-2*c*x+c^2 := by
  rcases h with rfl | rfl <;> ring

theorem fixedVariance_eq_column_total {α : Type*} [Fintype α]
    (H : Matrix α (Fin 13) ℝ) (g : Fin 13 → ℝ) (i : Fin 13)
    (hbin : ∀ a, H a i=0 ∨ H a i=1) :
    fixedVariance H g i =
      (∑ a, H a i)*(1-2*g i) + (Fintype.card α : ℝ)*(g i)^2 := by
  unfold fixedVariance
  simp_rw [fun a => expand_binary_variance (H a i) (g i) (hbin a)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

private theorem cluster_variance_contradiction (t : ℝ) (hlo : 0≤t) (hhi : t≤5)
    (h : (26-2*t)*(1-2*((13-t)/20))+40*((13-t)/20)^2 ≤ 34*((t-3)^2/60)) : False := by
  have ht : 0 ≤ t*(6-t) := mul_nonneg hlo (by linarith)
  nlinarith only [h,ht]

/-- The required AC-only coordinate in the slack-two cluster has variance at
least 91/10, while its projected variance bound is at most 51/10. -/
theorem cluster_coordinate_impossible {α : Type*} [Fintype α]
    (H : Matrix α (Fin 13) ℝ) (g : Fin 13 → ℝ) (i : Fin 13) (t : ℝ)
    (hn : Fintype.card α=40) (hbin : ∀ a, H a i=0 ∨ H a i=1)
    (ht : 0≤t ∧ t≤5) (hs : (∑ a, H a i)=26-2*t)
    (hg : g i=(13-t)/20) (hv : fixedVariance H g i≤34*((t-3)^2/60)) : False := by
  rw [fixedVariance_eq_column_total H g i hbin,hs,hg,hn,Nat.cast_ofNat] at hv
  exact cluster_variance_contradiction t ht.1 ht.2 hv


end Cover54
