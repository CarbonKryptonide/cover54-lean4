import Cover54Covariance

namespace Cover54

open Finset Matrix
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

private theorem five_rank (r : ℕ) (h : 13-r=5) : r=8 := by omega

private theorem five_slack_one_rank (l e p : ℕ) (hl : l=14+e) (hs : e+p=1) :
    l+p+1=2*8 := by omega

private theorem five_slack_one_count (e p f d : ℕ) (hc : CorankFiveCases e p f)
    (hs : e+p=1) (hd : 40≤f+2*e+d) (hcap : 3+d≤3*p) : False := by
  unfold CorankFiveCases at hc
  omega

theorem no_corank_five_slack_one (B : Blocks) (h : CoverData B) (hu : corank B = 5)
    (hc : CorankFiveCases (eta B 6) (positiveCount B 6 3) (regular B).card)
    (hs : eta B 6 + positiveCount B 6 3 = 1) : False := by
  have hr : (incidence B 6).rank=8 := five_rank _ hu
  have hslack := five_slack_one_rank _ _ _ (low_card B h) hs
  rw [← hr] at hslack
  exact five_slack_one_count _ _ _ _ hc hs (deficit_charge B h)
    (deficit_sum_le_of_slack_one B h hslack)

private theorem twin_card (n : ℕ) (h : 10=2*n) : n=5 := by omega

private theorem low_dot_of_excess (B : Blocks) (h : CoverData B) {a b : LowSix B} {e : ℕ}
    (hne : a ≠ b) (hex : excess B 3 a.val b.val = e) :
    lowRow B a ⬝ᵥ lowRow B b = 3 + (e : ℝ) := by
  have hn : a.val ≠ b.val := fun he => hne (Subtype.ext he)
  have hp := h.pair _ _ hn
  have he : indexedSubsetDegree B {a.val,b.val}-3 = e := by
    simpa only [excess,if_neg hn] using hex
  change (∑ i, row B a.val i * row B b.val i) = _
  have hm : indexedSubsetDegree B {a.val,b.val} = 3+e := by
    rw [← he,Nat.add_comm,Nat.sub_add_cancel hp]
  rw [row_dot,hm,Nat.cast_add]
  rfl

private theorem low_dot_self (B : Blocks) (a : LowSix B) :
    lowRow B a ⬝ᵥ lowRow B a = 6 := by
  change (∑ i, row B a.val i * row B a.val i) = _
  rw [row_dot,pair_self,low_degree]
  rfl

private theorem low_dot_one (B : Blocks) (a : LowSix B) :
    lowRow B a ⬝ᵥ (1 : Fin 13 → ℝ) = 6 := by
  simp only [dotProduct,Pi.one_apply,mul_one,lowRow,row_sum,low_degree]
  rfl

private theorem same_low_excess (B : Blocks) {a b : LowSix B}
    (hne : a≠b) (hr : lowRow B a=lowRow B b) : excess B 3 a.val b.val=3 := by
  have he : (indexedSubsetDegree B {a.val,b.val} : ℝ) = (6 : ℕ) := by
    rw [← row_dot]
    change (lowRow B a ⬝ᵥ lowRow B b) = _
    rw [← hr,low_dot_self]
    rfl
  have hm : indexedSubsetDegree B {a.val,b.val}=6 := Nat.cast_injective he
  simp [excess,show a.val≠b.val from fun he => hne (Subtype.ext he),hm]

private def cluster (B : Blocks) (s : SlackTwoLow B) : Finset (LowSix B) := {s.a,s.b,s.c,s.d}
private def outside (B : Blocks) (s : SlackTwoLow B) : Finset (LowSix B) :=
  univ \ cluster B s
private noncomputable def twinSupports (B : Blocks) (s : SlackTwoLow B) : Finset (Fin 13 → ℝ) :=
  (outside B s).image (lowRow B)

private theorem outside_not_cluster (B : Blocks) (s : SlackTwoLow B)
    {a : LowSix B} (ha : a ∈ outside B s) : a ∉ cluster B s := (mem_sdiff.mp ha).2

private theorem outside_fibre (B : Blocks) (s : SlackTwoLow B)
    {a : LowSix B} (ha : a ∈ outside B s) :
    ∃ b ∈ outside B s, b ≠ a ∧ lowRow B b = lowRow B a ∧
      (outside B s).filter (fun x => lowRow B x = lowRow B a) = {a,b} := by
  classical
  obtain ⟨b,hb,hba,hr,_,hrest⟩ := s.twins a (outside_not_cluster B s ha)
  have hb' : b ∈ outside B s := mem_sdiff.mpr ⟨mem_univ _,hb⟩
  refine ⟨b,hb',hba,hr,?_⟩
  ext x
  constructor
  · intro hx
    have he := (mem_filter.mp hx).2
    by_cases hx' : x=a
    · exact mem_insert.mpr (Or.inl hx')
    by_cases hxb : x=b
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hxb))
    exact (by decide : (3 : ℕ) ≠ 0)
      ((same_low_excess B (Ne.symm hx') he.symm).symm.trans (hrest x hxb)) |>.elim
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨ha,rfl⟩
    · rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨hb',hr⟩

private theorem twin_supports_card (B : Blocks) (h : CoverData B) (s : SlackTwoLow B)
    (he : eta B 6=0) : (twinSupports B s).card=5 := by
  classical
  have hLc : Fintype.card (LowSix B)=14 := by
    rw [Fintype.card_coe,low_card B h,he]
  have ho : (outside B s).card=10 := by
    have hh := card_sdiff_add_card_eq_card (subset_univ (cluster B s))
    change (outside B s).card + (cluster B s).card = _ at hh
    rw [card_univ,hLc,show (cluster B s).card=4 from s.card] at hh
    exact Nat.eq_sub_of_add_eq hh
  have hf (r : Fin 13 → ℝ) (hr : r ∈ twinSupports B s) :
      ((outside B s).filter fun x => lowRow B x=r).card=2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,_,hy,_,hh⟩ := outside_fibre B s hx
    rw [hh,card_pair (Ne.symm hy)]
  have hs := card_eq_sum_card_image (lowRow B) (outside B s)
  change (outside B s).card = ∑ r ∈ twinSupports B s, _ at hs
  rw [ho,sum_congr rfl hf,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hs
  exact twin_card _ hs

private theorem bit_bound (n : ℕ) (f : Fin n → Bool) :
    (∑ i, if f i then 1 else 0 : ℕ) ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℕ) := sum_le_sum fun i _ => by cases f i <;> decide
    _ = _ := by simp

private theorem row_bit_eq (z : ℝ) (h : z=0 ∨ z=1) :
    z = (if decide (z=1) then (1 : ℝ) else 0) := by
  classical
  rcases h with rfl | rfl <;> norm_num

private theorem finite_cast_dot {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℤ) :
    (fun i => (x i : ℝ)) ⬝ᵥ
        ((Matrix.of fun i j => (D i j : ℝ)/60) *ᵥ fun i => (y i : ℝ)) =
      ((x ⬝ᵥ (D *ᵥ y) : ℤ) : ℝ)/60 := by
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,div_mul_eq_mul_div,
    ← sum_div,← mul_div_assoc,Int.cast_sum,Int.cast_mul]

/-- Augmented Gram matrix in the order of the five twin representatives,
the three selected cluster rows, and the all-ones row. -/
private def clusterGramInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![6,3,3,3,3,3,3,3,6;
     3,6,3,3,3,3,3,3,6;
     3,3,6,3,3,3,3,3,6;
     3,3,3,6,3,3,3,3,6;
     3,3,3,3,6,3,3,3,6;
     3,3,3,3,3,6,3,4,6;
     3,3,3,3,3,3,6,5,6;
     3,3,3,3,3,4,5,6,6;
     6,6,6,6,6,6,6,6,13]

/-- The symmetric inverse, scaled by 60 for an integer check. -/
private def clusterInverseInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![19,-1,-1,-1,-1,-1,-1,0,-6;
     -1,19,-1,-1,-1,-1,-1,0,-6;
     -1,-1,19,-1,-1,-1,-1,0,-6;
     -1,-1,-1,19,-1,-1,-1,0,-6;
     -1,-1,-1,-1,19,-1,-1,0,-6;
     -1,-1,-1,-1,-1,24,9,-15,-6;
     -1,-1,-1,-1,-1,9,39,-30,-6;
     0,0,0,0,0,-15,-30,45,0;
     -6,-6,-6,-6,-6,-6,-6,0,24]

private def clusterTargetInt : Fin 9 → ℤ := ![3,3,3,3,3,3,3,3,7]

private noncomputable def clusterGram : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => (clusterGramInt i j : ℝ)
private noncomputable def clusterInverse : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => (clusterInverseInt i j : ℝ)/60
private noncomputable def clusterTarget (i : Fin 9) : ℝ := clusterTargetInt i

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem cluster_inverse_checked :
    ∀ i j : Fin 9, (∑ k, clusterGramInt i k * clusterInverseInt k j) =
      if i=j then 60 else 0 := by decide

private theorem cluster_inverse_symm_checked :
    ∀ i j : Fin 9, clusterInverseInt i j = clusterInverseInt j i := by decide

private theorem cluster_mul_inverse : clusterGram*clusterInverse=1 := by
  ext i j
  simp only [clusterGram,clusterInverse,Matrix.mul_apply,Matrix.of_apply,← mul_div_assoc]
  rw [← sum_div]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (cluster_inverse_checked i j)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_ofNat,Int.cast_zero] at h
  rw [h]
  by_cases hij : i=j <;> simp [Matrix.one_apply,hij]

private theorem cluster_inverse_symm : clusterInverseᵀ=clusterInverse := by
  ext i j
  simp only [clusterInverse,Matrix.transpose_apply,Matrix.of_apply,cluster_inverse_symm_checked j i]

private theorem cluster_center_norm_checked :
    clusterTargetInt ⬝ᵥ (clusterInverseInt *ᵥ clusterTargetInt)=231 := by decide

private theorem cluster_center_norm :
    clusterTarget ⬝ᵥ (clusterInverse *ᵥ clusterTarget)=77/20 := by
  change (fun i => (clusterTargetInt i : ℝ)) ⬝ᵥ
    ((Matrix.of fun i j => (clusterInverseInt i j : ℝ)/60) *ᵥ fun i => (clusterTargetInt i : ℝ)) = _
  rw [finite_cast_dot,cluster_center_norm_checked]
  norm_num

private theorem cluster_center_norm_floor : (3 : ℝ) ≤ 77/20 := by norm_num

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def lowColumn (b : Fin 5 → Bool) : Fin 9 → ℤ :=
  Fin.append (fun j => bit (b j)) ![1,0,1,1]

private def ClusterCoordinates (b : Fin 5 → Bool) : Prop :=
  let v := lowColumn b
  let t := ∑ k, bit (b k)
  60 - v ⬝ᵥ (clusterInverseInt *ᵥ v) = (t-3)^2 ∧
    v ⬝ᵥ (clusterInverseInt *ᵥ clusterTargetInt) = 3*(13-t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem cluster_coordinates_checked :
    ∀ a b c d e : Bool, ClusterCoordinates ![a,b,c,d,e] := by
  unfold ClusterCoordinates
  decide

private theorem coordinate_diag (x z : ℝ) (h : 60-x=z) : 1-x/60=z/60 := by linarith
private theorem coordinate_center (x z : ℝ) (h : x=3*z) : x/60=z/20 := by linarith

private theorem cluster_coordinates (b : Fin 5 → Bool) :
    let t : ℝ := ∑ k, (bit (b k) : ℝ)
    let v : Fin 9 → ℝ := fun i => lowColumn b i
    1-v ⬝ᵥ (clusterInverse *ᵥ v)=(t-3)^2/60 ∧
      v ⬝ᵥ (clusterInverse *ᵥ clusterTarget)=(13-t)/20 := by
  dsimp only
  have hb : ![b 0,b 1,b 2,b 3,b 4] = b := by funext i; fin_cases i <;> rfl
  have hc : ClusterCoordinates b :=
    hb ▸ cluster_coordinates_checked (b 0) (b 1) (b 2) (b 3) (b 4)
  constructor
  · rw [clusterInverse,finite_cast_dot]
    apply coordinate_diag
    have h := congrArg (fun x : ℤ => (x : ℝ)) hc.1
    simpa only [Int.cast_sub,Int.cast_sum,Int.cast_pow,Int.cast_ofNat] using h
  · change (fun i => (lowColumn b i : ℝ)) ⬝ᵥ
      ((Matrix.of fun i j => (clusterInverseInt i j : ℝ)/60) *ᵥ fun i => (clusterTargetInt i : ℝ)) = _
    rw [finite_cast_dot]
    apply coordinate_center
    have h := congrArg (fun x : ℤ => (x : ℝ)) hc.2
    simpa only [Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_ofNat] using h


private abbrev clusterPoints {B : Blocks} (s : SlackTwoLow B) : Fin 4 → LowSix B :=
  ![s.a,s.b,s.c,s.d]

private theorem cluster_image (B : Blocks) (s : SlackTwoLow B) :
    univ.image (clusterPoints s) = cluster B s := by
  ext x
  simp only [mem_image,mem_univ,true_and,cluster,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (h|h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩

private theorem cluster_injective (B : Blocks) (s : SlackTwoLow B) :
    Function.Injective (clusterPoints s) := by
  classical
  have hc : (univ.image (clusterPoints s)).card = (univ : Finset (Fin 4)).card := by
    rw [cluster_image,show (cluster B s).card=4 from s.card,card_univ,Fintype.card_fin]
  exact fun _ _ he => card_image_iff.mp hc (mem_univ _) (mem_univ _) he

private noncomputable def augmented (T : Fin 5 → Fin 13 → ℝ) (a b c : Fin 13 → ℝ) :
    Matrix (Fin 9) (Fin 13) ℝ :=
  Matrix.of (Fin.append T ![a,b,c,(1 : Fin 13 → ℝ)])

private theorem one_dot_one : (1 : Fin 13 → ℝ) ⬝ᵥ (1 : Fin 13 → ℝ)=13 := by
  simp [dotProduct]


private theorem augmented_left (T : Fin 5 → Fin 13 → ℝ) (a b c : Fin 13 → ℝ) (i : Fin 5) :
    augmented T a b c (i.castAdd 4)=T i := by
  change Fin.append T ![a,b,c,1] (i.castAdd 4)=T i
  rw [Fin.append_left]

private theorem augmented_right (T : Fin 5 → Fin 13 → ℝ) (a b c : Fin 13 → ℝ) (i : Fin 4) :
    augmented T a b c (i.natAdd 5)=![a,b,c,1] i := by
  change Fin.append T ![a,b,c,1] (i.natAdd 5)=_
  rw [Fin.append_right]

private theorem cross_gram_left : ∀ (i : Fin 5) (j : Fin 4),
    clusterGramInt (i.castAdd 4) (j.natAdd 5) = if j=3 then 6 else 3 := by decide

private theorem cross_gram_right : ∀ (i : Fin 4) (j : Fin 5),
    clusterGramInt (i.natAdd 5) (j.castAdd 4) = if i=3 then 6 else 3 := by decide

private theorem augmented_cross_dot (u a b c : Fin 13 → ℝ)
    (ha : u ⬝ᵥ a=3) (hb : u ⬝ᵥ b=3) (hc : u ⬝ᵥ c=3)
    (h1 : u ⬝ᵥ (1 : Fin 13 → ℝ)=6) (j : Fin 4) :
    u ⬝ᵥ (![a,b,c,1] : Fin 4 → Fin 13 → ℝ) j =
      ((if j=3 then (6 : ℤ) else 3) : ℝ) := by
  fin_cases j
  · change u ⬝ᵥ a = ((3 : ℤ) : ℝ)
    simpa only [Int.cast_ofNat] using ha
  · change u ⬝ᵥ b = ((3 : ℤ) : ℝ)
    simpa only [Int.cast_ofNat] using hb
  · change u ⬝ᵥ c = ((3 : ℤ) : ℝ)
    simpa only [Int.cast_ofNat] using hc
  · change u ⬝ᵥ (1 : Fin 13 → ℝ) = ((6 : ℤ) : ℝ)
    simpa only [Int.cast_ofNat] using h1

private theorem cluster_gram_of_rows (T : Fin 5 → Fin 13 → ℝ) (a b c : Fin 13 → ℝ)
    (hT : ∀ i j, T i ⬝ᵥ T j = if i=j then 6 else 3)
    (hTa : ∀ i, T i ⬝ᵥ a=3) (hTb : ∀ i, T i ⬝ᵥ b=3) (hTc : ∀ i, T i ⬝ᵥ c=3)
    (haa : a ⬝ᵥ a=6) (hbb : b ⬝ᵥ b=6) (hcc : c ⬝ᵥ c=6)
    (hab : a ⬝ᵥ b=3) (hac : a ⬝ᵥ c=4) (hbc : b ⬝ᵥ c=5)
    (hT1 : ∀ i, T i ⬝ᵥ (1 : Fin 13 → ℝ)=6)
    (ha1 : a ⬝ᵥ (1 : Fin 13 → ℝ)=6) (hb1 : b ⬝ᵥ (1 : Fin 13 → ℝ)=6)
    (hc1 : c ⬝ᵥ (1 : Fin 13 → ℝ)=6) :
    augmented T a b c * (augmented T a b c)ᵀ=clusterGram := by
  have hTT (i j : Fin 5) :
      T i ⬝ᵥ T j = (clusterGramInt (i.castAdd 4) (j.castAdd 4) : ℝ) := by
    rw [hT]
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  change augmented T a b c i ⬝ᵥ augmented T a b c j = clusterGram i j
  have hidx (i : Fin 9) : (∃ x : Fin 5, i=x.castAdd 4) ∨ (∃ x : Fin 4, i=x.natAdd 5) :=
    Fin.addCases (motive := fun i : Fin (5+4) =>
      (∃ x : Fin 5, i=x.castAdd 4) ∨ (∃ x : Fin 4, i=x.natAdd 5))
      (fun x => Or.inl ⟨x,rfl⟩) (fun x => Or.inr ⟨x,rfl⟩) i
  rcases hidx i with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> rcases hidx j with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [augmented_left,augmented_left]
    exact hTT x y
  · rw [augmented_left,augmented_right]
    change T x ⬝ᵥ (![a,b,c,1] : Fin 4 → Fin 13 → ℝ) y =
      (clusterGramInt (x.castAdd 4) (y.natAdd 5) : ℝ)
    rw [cross_gram_left]
    simpa only [Int.cast_ite,Int.cast_ofNat] using
      augmented_cross_dot _ _ _ _ (hTa x) (hTb x) (hTc x) (hT1 x) y
  · rw [augmented_right,augmented_left,dotProduct_comm]
    change T y ⬝ᵥ (![a,b,c,1] : Fin 4 → Fin 13 → ℝ) x =
      (clusterGramInt (x.natAdd 5) (y.castAdd 4) : ℝ)
    rw [cross_gram_right]
    simpa only [Int.cast_ite,Int.cast_ofNat] using
      augmented_cross_dot _ _ _ _ (hTa y) (hTb y) (hTc y) (hT1 y) x
  · rw [augmented_right,augmented_right]
    fin_cases x <;> fin_cases y
    · change a ⬝ᵥ a = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using haa
    · change a ⬝ᵥ b = ((3 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hab
    · change a ⬝ᵥ c = ((4 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hac
    · change a ⬝ᵥ (1 : Fin 13 → ℝ) = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using ha1
    · change b ⬝ᵥ a = ((3 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using hab
    · change b ⬝ᵥ b = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hbb
    · change b ⬝ᵥ c = ((5 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hbc
    · change b ⬝ᵥ (1 : Fin 13 → ℝ) = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hb1
    · change c ⬝ᵥ a = ((4 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using hac
    · change c ⬝ᵥ b = ((5 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using hbc
    · change c ⬝ᵥ c = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hcc
    · change c ⬝ᵥ (1 : Fin 13 → ℝ) = ((6 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using hc1
    · change (1 : Fin 13 → ℝ) ⬝ᵥ a = ((6 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using ha1
    · change (1 : Fin 13 → ℝ) ⬝ᵥ b = ((6 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using hb1
    · change (1 : Fin 13 → ℝ) ⬝ᵥ c = ((6 : ℤ) : ℝ)
      rw [dotProduct_comm]
      simpa only [Int.cast_ofNat] using hc1
    · change (1 : Fin 13 → ℝ) ⬝ᵥ (1 : Fin 13 → ℝ) = ((13 : ℤ) : ℝ)
      simpa only [Int.cast_ofNat] using one_dot_one

private theorem cluster_gram_of_low_points (B : Blocks) (h : CoverData B) (s : SlackTwoLow B)
    (T : Fin 5 → LowSix B) (hT : ∀ k, T k ∈ outside B s)
    (hTin : Function.Injective (lowRow B ∘ T)) :
    let S := augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c)
    S*Sᵀ=clusterGram := by
  dsimp only
  apply cluster_gram_of_rows
  · intro i j
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl]
      exact low_dot_self B _
    · rw [if_neg hij]
      have hne : T i ≠ T j := fun he => hij (hTin (congrArg (lowRow B) he))
      obtain ⟨y,_,_,hrow,_,hrest⟩ := s.twins (T i) (outside_not_cluster B s (hT i))
      have hh : T j ≠ y := fun he => hne (congrArg T (hTin ((congrArg (lowRow B) he).trans hrow)).symm)
      simpa only [Function.comp_apply,Nat.cast_zero,add_zero] using
        low_dot_of_excess B h hne (hrest (T j) hh)
  · intro i
    rw [dotProduct_comm]
    have hn := outside_not_cluster B s (hT i)
    have ha : s.a ∈ cluster B s := by simp [cluster]
    simpa only [Function.comp_apply,Nat.cast_zero,add_zero] using
      low_dot_of_excess B h (show s.a ≠ T i from fun e => hn (e ▸ ha)) (s.separated _ ha _ hn)
  · intro i
    rw [dotProduct_comm]
    have hn := outside_not_cluster B s (hT i)
    have hb : s.b ∈ cluster B s := by simp [cluster]
    simpa only [Function.comp_apply,Nat.cast_zero,add_zero] using
      low_dot_of_excess B h (show s.b ≠ T i from fun e => hn (e ▸ hb)) (s.separated _ hb _ hn)
  · intro i
    rw [dotProduct_comm]
    have hn := outside_not_cluster B s (hT i)
    have hc : s.c ∈ cluster B s := by simp [cluster]
    simpa only [Function.comp_apply,Nat.cast_zero,add_zero] using
      low_dot_of_excess B h (show s.c ≠ T i from fun e => hn (e ▸ hc)) (s.separated _ hc _ hn)
  · exact low_dot_self B _
  · exact low_dot_self B _
  · exact low_dot_self B _
  · have hn : s.a ≠ s.b := fun e => (by decide : (0 : Fin 4) ≠ 1)
      (cluster_injective B s (show clusterPoints s 0=clusterPoints s 1 from e))
    simpa only [Nat.cast_zero,add_zero] using low_dot_of_excess B h hn s.ab
  · have hn : s.a ≠ s.c := fun e => (by decide : (0 : Fin 4) ≠ 2)
      (cluster_injective B s (show clusterPoints s 0=clusterPoints s 2 from e))
    have hh := low_dot_of_excess B h hn s.ac
    norm_num at hh
    exact hh
  · have hn : s.b ≠ s.c := fun e => (by decide : (1 : Fin 4) ≠ 2)
      (cluster_injective B s (show clusterPoints s 1=clusterPoints s 2 from e))
    have hh := low_dot_of_excess B h hn s.bc
    norm_num at hh
    exact hh
  · exact fun i => low_dot_one B (T i)
  · exact low_dot_one B _
  · exact low_dot_one B _
  · exact low_dot_one B _

private theorem normal_gram_row (B : Blocks) (x : ↥(regular B)) (y : LowSix B) :
    lowRow B y ⬝ᵥ row B x.val = 3 := by
  change (∑ i, row B y.val i * row B x.val i) = _
  rw [row_dot,(mem_filter.mp x.property).2.2 y]
  rfl

private theorem normal_row_sum (B : Blocks) (x : ↥(regular B)) :
    (∑ i, row B x.val i)=7 := by rw [row_sum,regular_degree B 6 3 x.property]; rfl

private theorem normal_pair_floor (B : Blocks) (h : CoverData B) (x y : ↥(regular B)) :
    3≤row B x.val ⬝ᵥ row B y.val := by
  change (3 : ℝ) ≤ ∑ i, row B x.val i * row B y.val i
  rw [row_dot]
  apply Nat.cast_le.mpr
  by_cases he : x=y
  · subst y
    rw [pair_self,regular_degree B 6 3 x.property]
    decide
  · exact h.pair _ _ (fun e => he (Subtype.ext e))

private theorem normal_row_budget (B : Blocks) (h : CoverData B) (x : ↥(regular B)) :
    (∑ y : ↥(regular B), (row B x.val ⬝ᵥ row B y.val - 3)) ≤ 34 := by
  have hfloor (y : ↥(regular B)) : 3 ≤ indexedSubsetDegree B {x.val,y.val} :=
    Nat.cast_le.mp (by simpa only [dotProduct,row_dot] using normal_pair_floor B h x y)
  have he (y : ↥(regular B)) :
      row B x.val ⬝ᵥ row B y.val - 3 = ((indexedSubsetDegree B {x.val,y.val}-3 : ℕ) : ℝ) := by
    rw [dotProduct,row_dot,Nat.cast_sub (hfloor y)]
    rfl
  simp only [he,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  rw [sum_coe_sort (regular B) (fun y => indexedSubsetDegree B {x.val,y} - 3)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq
    (regular_pair_weight_budget B h x.property)

private theorem augmented_image (B : Blocks) (s : SlackTwoLow B) (T : Fin 5 → LowSix B)
    (x : ↥(regular B)) :
    augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c) *ᵥ row B x.val =
      clusterTarget := by
  funext i
  change augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c) i ⬝ᵥ
    row B x.val = clusterTarget i
  fin_cases i
  all_goals
    first
    | exact normal_gram_row B x _
    | change (∑ i, 1 * row B x.val i)=7
      simpa only [one_mul] using normal_row_sum B x


private theorem twin_trace (B : Blocks) (s : SlackTwoLow B)
    (e : Fin 5 ≃ ↥(twinSupports B s)) (T : Fin 5 → LowSix B)
    (hm : ∀ k, T k ∈ outside B s) (hr : ∀ k, lowRow B (T k)=(e k).val)
    (i : Fin 13) :
    ∑ x ∈ outside B s, lowRow B x i = 2*(∑ k, lowRow B (T k) i) := by
  classical
  let F := twinSupports B s
  let w (r : Fin 13 → ℝ) := r i
  have hmap : (outside B s).toSet.MapsTo (lowRow B) F :=
    fun x hx => mem_image_of_mem _ hx
  have hval (r : Fin 13 → ℝ) (hr' : r ∈ F) :
      (∑ x ∈ (outside B s).filter (fun x => lowRow B x=r), lowRow B x i) = 2*w r := by
    let k := e.symm ⟨r,hr'⟩
    have hR : lowRow B (T k)=r := (hr k).trans (congrArg Subtype.val (e.apply_symm_apply ⟨r,hr'⟩))
    obtain ⟨y,_,hy,hyrow,hyf⟩ := outside_fibre B s (hm k)
    rw [← hR,hyf,sum_insert (not_mem_singleton.mpr (Ne.symm hy)),sum_singleton,hyrow]
    simp only [w,← hR,two_mul]
  calc
    _ = ∑ r ∈ F, ∑ x ∈ (outside B s).filter (fun x => lowRow B x=r), lowRow B x i :=
      (sum_fiberwise_of_maps_to hmap (fun x => lowRow B x i)).symm
    _ = ∑ r ∈ F, 2*w r := sum_congr rfl hval
    _ = 2*(∑ k, lowRow B (T k) i) := by
      rw [← mul_sum]
      congr 1
      have hs := Equiv.sum_comp e (fun r => w r.val)
      rw [show (∑ r : ↥F, w r.val) = ∑ r ∈ F, w r from sum_coe_sort F w] at hs
      simpa only [w,hr] using hs.symm

private theorem cluster_trace (B : Blocks) (s : SlackTwoLow B) (i : Fin 13)
    (ha : lowRow B s.a i=1) (hb : lowRow B s.b i=0)
    (hc : lowRow B s.c i=1) (hd : lowRow B s.d i=0) :
    ∑ x ∈ cluster B s, lowRow B x i = 2 := by
  rw [← cluster_image B s,sum_image (cluster_injective B s).injOn]
  norm_num [Fin.sum_univ_succ,ha,hb,hc,hd]

private theorem point_column_sum (B : Blocks) (h : CoverData B) (i : Fin 13) :
    (∑ x : Pt, row B x i)=28 := by
  simp only [AffineCapacity.row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (univ.filter fun x : Pt => x ∈ B i) = B i := by ext x; simp
  rw [he,h.size]
  rfl

private theorem complement_column_sum (B : Blocks) (h : CoverData B) (i : Fin 13)
    (hreg : regular B = highPoints B 6) :
    (∑ x : ↥(regular B), row B x.val i) + (∑ y : LowSix B, lowRow B y i)=28 := by
  rw [sum_coe_sort (regular B) (fun x => row B x i),
    sum_coe_sort (lowPoints B 6) (fun x => row B x i),hreg,highPoints,
    sum_sdiff (subset_univ _)]
  exact point_column_sum B h i

private theorem finite_bit_column (z : Fin 5 → ℝ) (h : ∀ j, z j=0 ∨ z j=1) :
    ∃ b : Fin 5 → Bool, (∀ j, z j = (bit (b j) : ℝ)) ∧
      (∑ j, z j) = ((∑ j, if b j then 1 else 0 : ℕ) : ℝ) := by
  classical
  let b (j : Fin 5) : Bool := decide (z j=1)
  have he (j : Fin 5) : z j = (bit (b j) : ℝ) := by
    have hh := row_bit_eq (z j) (h j)
    cases hb : b j <;> simpa only [b,bit,hb,Bool.false_eq_true,↓reduceIte,Int.cast_zero,
      Int.cast_one,if_true] using hh
  refine ⟨b,he,?_⟩
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [he]
  cases b j <;> rfl

private theorem augmented_column (T : Fin 5 → Fin 13 → ℝ) (a b c : Fin 13 → ℝ)
    (i : Fin 13) (bits : Fin 5 → Bool) (h : ∀ j, T j i=(bit (bits j) : ℝ))
    (ha : a i=1) (hb : b i=0) (hc : c i=1) :
    (fun j => augmented T a b c j i) = (fun j => (lowColumn bits j : ℝ)) := by
  funext j
  refine Fin.addCases (motive := fun j : Fin (5+4) =>
    augmented T a b c j i = (lowColumn bits j : ℝ)) ?_ ?_ j
  · intro j
    simpa only [augmented,lowColumn,Matrix.of_apply,Fin.append_left] using h j
  · intro j
    simp only [augmented,lowColumn,Matrix.of_apply,Fin.append_right]
    fin_cases j
    · change a i = ((1 : ℤ) : ℝ)
      simpa only [Int.cast_one] using ha
    · change b i = ((0 : ℤ) : ℝ)
      simpa only [Int.cast_zero] using hb
    · change c i = ((1 : ℤ) : ℝ)
      simpa only [Int.cast_one] using hc
    · change (1 : ℝ) = ((1 : ℤ) : ℝ)
      rw [Int.cast_one]

private theorem finish_trace_count (a b t : ℝ) (h₁ : a+b=28) (h₂ : b=2*t+2) :
    a=26-2*t := by linarith only [h₁,h₂]

private theorem low_trace_count (B : Blocks) (s : SlackTwoLow B) (i : Fin 13)
    (e : Fin 5 ≃ ↥(twinSupports B s)) (T : Fin 5 → LowSix B)
    (hm : ∀ k, T k ∈ outside B s) (hr : ∀ k, lowRow B (T k)=(e k).val)
    (ha : lowRow B s.a i=1) (hb : lowRow B s.b i=0)
    (hc : lowRow B s.c i=1) (hd : lowRow B s.d i=0) :
    (∑ x : LowSix B, lowRow B x i) = 2*(∑ k, lowRow B (T k) i)+2 := by
  have he := sum_sdiff (f := fun x => lowRow B x i) (subset_univ (cluster B s))
  change (∑ x ∈ outside B s, lowRow B x i) + (∑ x ∈ cluster B s, lowRow B x i) = _ at he
  rw [twin_trace B s e T hm hr i,cluster_trace B s i ha hb hc hd] at he
  exact he.symm

/-- The AC-only column in the four-point component violates the covariance bound. -/
theorem no_corank_five_slack_two (B : Blocks) (h : CoverData B) (hu : corank B = 5)
    (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 0) (hf : (regular B).card = 40) : False := by
  classical
  obtain ⟨s⟩ := low_slack_two B h hu he hp
  have hsup := twin_supports_card B h s he
  let e : Fin 5 ≃ ↥(twinSupports B s) := (Fintype.equivFinOfCardEq (by simpa using hsup)).symm
  have hex (k : Fin 5) : ∃ x ∈ outside B s, lowRow B x=(e k).val :=
    mem_image.mp (e k).property
  choose T hT hTr using hex
  have hTin : Function.Injective (lowRow B ∘ T) := by
    intro i j h'
    exact e.injective (Subtype.ext ((hTr i).symm.trans (h'.trans (hTr j))))
  let S := augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c)
  let H : Matrix (↥(regular B)) (Fin 13) ℝ := fun x => row B x.val
  have hSI : S*Sᵀ*clusterInverse=1 := by
    change augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c) *
      (augmented (lowRow B ∘ T) (lowRow B s.a) (lowRow B s.b) (lowRow B s.c))ᵀ *
      clusterInverse=1
    rw [cluster_gram_of_low_points B h s T hT hTin]
    exact cluster_mul_inverse
  have hb (x : ↥(regular B)) (i : Fin 13) : H x i=0 ∨ H x i=1 := row_binary B x.val i
  obtain ⟨_,_,hv⟩ := covariance_bounds_from_inverse S clusterInverse clusterTarget H
    (77/20) hSI cluster_inverse_symm cluster_center_norm cluster_center_norm_floor
    (augmented_image B s T) hb (normal_row_sum B) (normal_pair_floor B h) (normal_row_budget B h)
  obtain ⟨i,ha,hb',hc,hd⟩ := s.pivot
  obtain ⟨bits,hbits,htsum⟩ := finite_bit_column (fun k => lowRow B (T k) i)
    (fun k => row_binary B (T k).val i)
  let t : ℕ := ∑ k, if bits k then 1 else 0
  have hts : (∑ k, lowRow B (T k) i) = (t : ℝ) := htsum
  have htu : t≤5 := bit_bound 5 bits
  have htn : 0≤(t : ℝ) ∧ (t : ℝ)≤5 := ⟨Nat.cast_nonneg _,Nat.cast_le.mpr htu⟩
  have htc : (∑ k, (bit (bits k) : ℝ))=(t : ℝ) := by
    simpa only [hbits] using hts
  have hcol : (fun j => S j i) = fun j => (lowColumn bits j : ℝ) :=
    augmented_column (lowRow B ∘ T) _ _ _ i bits hbits ha hb' hc
  have hC := cluster_coordinates bits
  dsimp only at hC
  rw [htc] at hC
  obtain ⟨hq,hg⟩ := hC
  have hG : fixedCenter S clusterInverse clusterTarget i = (13-(t : ℝ))/20 := by
    rw [fixedCenter_apply,hcol]
    exact hg
  have hP : fixedProjector S clusterInverse i i = ((t : ℝ)-3)^2/60 := by
    rw [fixedProjector_diag,hcol]
    exact hq
  have hHn : Fintype.card ↥(regular B)=40 := by rw [Fintype.card_coe,hf]
  have hHigh := high_card_add_excess B h
  rw [he,add_zero] at hHigh
  have hreg : regular B = highPoints B 6 :=
    eq_of_subset_of_card_le (regular_mem_high B) (hHigh.trans hf.symm).le
  have hlow := low_trace_count B s i e T hT hTr ha hb' hc hd
  rw [hts] at hlow
  have htotal := finish_trace_count _ _ _ (complement_column_sum B h i hreg) hlow
  have hv' := (hv i).2
  change fixedVariance H (fixedCenter S clusterInverse clusterTarget) i ≤
    34*fixedProjector S clusterInverse i i at hv'
  rw [hP] at hv'
  exact cluster_coordinate_impossible H (fixedCenter S clusterInverse clusterTarget) i
    (t : ℝ) hHn (fun x => hb x i) htn htotal hG hv'

private theorem non_tight_numbers (e p f : ℕ) (h : CorankFiveCases e p f) (hnt : e+p<2) :
    e+p=1 ∨ (e=0 ∧ p=0 ∧ f=40) := by
  unfold CorankFiveCases at h
  omega

theorem no_corank_five_non_tight (B : Blocks) (h : CoverData B) (hu : corank B = 5)
    (hc : CorankFiveCases (eta B 6) (positiveCount B 6 3) (regular B).card)
    (hnt : eta B 6 + positiveCount B 6 3 < 2) : False := by
  rcases non_tight_numbers _ _ _ hc hnt with hs | ⟨he,hp,hf⟩
  · exact no_corank_five_slack_one B h hu hc hs
  · exact no_corank_five_slack_two B h hu he hp hf

end Cover54
