import Cover54Corank5TightM0

/-!
# Corank five

The mutual-excess-one case uses the normal-row variance bound on the mixed
columns and Cauchy–Schwarz on the remaining column groups. The final theorem
combines this case with the other tight and non-tight cases.
-/

namespace Cover54

open Finset Matrix TightFiveData
open scoped Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

private def bitNat (b : Bool) : ℕ := if b then 1 else 0
private def bitInt (b : Bool) : ℤ := if b then 1 else 0
private def twinCount (b : Fin 8 → Bool) : ℕ := ∑ j : Fin 6, bitNat (b j.succ.succ)
private def gramColumn (b : Fin 8 → Bool) : Fin 9 → ℤ :=
  Fin.append (fun j => bitInt (b j)) ![1]

private def MixedColumnFormulas (b : Fin 8 → Bool) : Prop :=
  let k : ℤ := twinCount b
  let v := gramColumn b
  246 - v ⬝ᵥ (TightFiveGram.inverseNumerator 1 *ᵥ v) = 90 - 28*k + 4*k^2 ∧
    v ⬝ᵥ (TightFiveGram.inverseNumerator 1 *ᵥ TightFiveGram.rhsInt) = 165 - 12*k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem mixed_column_01 :
    ∀ a b c d e f : Bool, MixedColumnFormulas ![false,true,a,b,c,d,e,f] := by
  intro a b
  cases a <;> cases b <;> unfold MixedColumnFormulas <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem mixed_column_10 :
    ∀ a b c d e f : Bool, MixedColumnFormulas ![true,false,a,b,c,d,e,f] := by
  intro a b
  cases a <;> cases b <;> unfold MixedColumnFormulas <;> decide

private theorem mixed_column_formulas (b : Fin 8 → Bool) (hne : b 0 ≠ b 1) :
    MixedColumnFormulas b := by
  have h : ![b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7] = b := by
    funext j
    fin_cases j <;> rfl
  rw [← h]
  cases h0 : b 0 <;> cases h1 : b 1
  · exact (hne (h0.trans h1.symm)).elim
  · exact mixed_column_01 _ _ _ _ _ _
  · exact mixed_column_10 _ _ _ _ _ _
  · exact (hne (h0.trans h1.symm)).elim

private theorem projector_fraction (x y : ℝ) (h : 246-x=y) :
    1-x/246=y/246 := by linarith only [h]

private theorem mixed_column_formulas_real (b : Fin 8 → Bool) (hne : b 0 ≠ b 1) :
    let k : ℝ := twinCount b
    let v : Fin 9 → ℝ := fun j => (gramColumn b j : ℝ)
    1-v ⬝ᵥ (TightFiveGram.inverse 1 *ᵥ v)=(90-28*k+4*k^2)/246 ∧
      v ⬝ᵥ (TightFiveGram.inverse 1 *ᵥ TightFiveGram.rhs)=(165-12*k)/246 := by
  dsimp only
  obtain ⟨hq,hg⟩ := mixed_column_formulas b hne
  constructor
  · rw [TightFiveGram.inverse_dot_cast]
    change 1-((gramColumn b ⬝ᵥ (TightFiveGram.inverseNumerator 1 *ᵥ gramColumn b) : ℤ) : ℝ)/246=_
    apply projector_fraction
    have hc := congrArg (fun x : ℤ => (x : ℝ)) hq
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using hc
  · change (fun j => (gramColumn b j : ℝ)) ⬝ᵥ
      (TightFiveGram.inverse 1 *ᵥ fun j => (TightFiveGram.rhsInt j : ℝ))=_
    rw [TightFiveGram.inverse_dot_cast]
    change ((gramColumn b ⬝ᵥ (TightFiveGram.inverseNumerator 1 *ᵥ TightFiveGram.rhsInt) : ℤ) : ℝ)/246=_
    congr 1
    have hc := congrArg (fun x : ℤ => (x : ℝ)) hg
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hc

private def singletonBits {B : Blocks} (d : TightFiveData B) (i : Fin 13) (j : Fin 8) : Bool :=
  decide ((d.L j).val ∈ B i)

private theorem bitNat_le (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide

private theorem twinCount_le (b : Fin 8 → Bool) : twinCount b ≤ 6 := calc
  _ ≤ ∑ _j : Fin 6, (1 : ℕ) := sum_le_sum (fun j _ => bitNat_le (b j.succ.succ))
  _ = 6 := by simp

private theorem entry_eq_bit {B : Blocks} (d : TightFiveData B) (i : Fin 13) (j : Fin 8) :
    entry B (d.L j).val i = bitNat (singletonBits d i j) := by
  by_cases h : (d.L j).val ∈ B i <;> simp [entry,bitNat,singletonBits,h]

private theorem cast_bit (b : Bool) : (bitInt b : ℝ)=(bitNat b : ℝ) := by
  cases b <;> norm_num [bitInt,bitNat]

private theorem augmented_column {B : Blocks} (d : TightFiveData B) (i : Fin 13) :
    (fun j => d.augmented j i) = fun j => (gramColumn (singletonBits d i) j : ℝ) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [d.augmented_last]
    exact Int.cast_one.symm
  · rw [d.augmented_low]
    have he : gramColumn (singletonBits d i) k.castSucc=bitInt (singletonBits d i k) := by
      change Fin.append _ (![1] : Fin 1 → ℤ) (k.castAdd 1)=_
      rw [Fin.append_left]
    rw [he,cast_bit,← entry_eq_bit]
    exact (entry_cast B (d.L k).val i).symm

private theorem column_t {B : Blocks} (d : TightFiveData B) (i : Fin 13) :
    d.t i = bitNat (singletonBits d i 0)+bitNat (singletonBits d i 1)+twinCount (singletonBits d i) := by
  simp only [t,entry_eq_bit]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

private theorem column_s {B : Blocks} (d : TightFiveData B) (hp : positiveCount B 6 3=2)
    (i : Fin 13) :
    d.s i=bitNat (singletonBits d i 0)+bitNat (singletonBits d i 1) := by
  have hj : ((univ : Finset (Fin 8)).filter fun j => j.val < 2) = {0,1} := by decide
  unfold TightFiveData.s TightFiveData.singletonIndices
  rw [hp,hj,sum_insert (by decide : (0 : Fin 8) ∉ ({1} : Finset (Fin 8))),sum_singleton]
  simp only [entry_eq_bit]

private theorem mixed_bits (a b : Bool) (h : a ≠ b) : bitNat a + bitNat b = 1 := by
  cases a <;> cases b <;> first | exact (h rfl).elim | decide

private theorem endpoint_check : ∀ k : Fin 7,
    2 ≤ k.val → k.val ≤ 5 →
    let j : ℤ := k.val
    let q := 90-28*j+4*j^2
    let g := 165-12*j
    34*246*q < (23-2*j)*(246^2-492*g)+36*g^2 ∧
      34*246*q < (27-2*j)*(246^2-492*g)+36*g^2 := by decide

private theorem mixed_variance_impossible (k : ℕ) (hk₂ : 2≤k) (hk₅ : k≤5)
    (a n : ℝ) (hn : 36≤n) (ha : 23-2*(k : ℝ)≤a) (hb : a≤27-2*(k : ℝ))
    (hv : a*(1-2*((165-12*(k : ℝ))/246))+n*((165-12*(k : ℝ))/246)^2 ≤
      34*((90-28*(k : ℝ)+4*(k : ℝ)^2)/246)) : False := by
  let q : ℝ := 90-28*(k : ℝ)+4*(k : ℝ)^2
  let g : ℝ := 165-12*(k : ℝ)
  have hs := mul_le_mul_of_nonneg_right hv (by norm_num : 0 ≤ (246 : ℝ)^2)
  have hv' : a*(246^2-492*g)+n*g^2≤34*246*q := by
    convert hs using 1 <;> dsimp only [g,q] <;> ring
  obtain ⟨hl,hu⟩ := endpoint_check ⟨k, by omega⟩ hk₂ hk₅
  have cast_lt (u v : ℤ) (h : u<v) : (u : ℝ)<v := Int.cast_lt.mpr h
  have hleft : 34*246*q < (23-2*(k : ℝ))*(246^2-492*g)+36*g^2 := by
    simpa only [q,g,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast] using cast_lt _ _ hl
  have hright : 34*246*q < (27-2*(k : ℝ))*(246^2-492*g)+36*g^2 := by
    simpa only [q,g,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast] using cast_lt _ _ hu
  have hg := mul_le_mul_of_nonneg_right hn (sq_nonneg g)
  by_cases hsign : 0≤246^2-492*g
  · exact (not_lt_of_ge hv') (hleft.trans_le
      (add_le_add (mul_le_mul_of_nonneg_right ha hsign) hg))
  · exact (not_lt_of_ge hv') (hright.trans_le
      (add_le_add (mul_le_mul_of_nonpos_right hb (le_of_lt (lt_of_not_ge hsign))) hg))

private def regularColumnTotal (B : Blocks) (i : Fin 13) : ℝ :=
  ∑ x ∈ regular B, row B x i

private theorem regular_column_limits {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (i : Fin 13) :
    28-2*(d.t i : ℝ)+(d.s i : ℝ)-((exceptions B).card : ℝ) ≤ regularColumnTotal B i ∧
      regularColumnTotal B i ≤ 28-2*(d.t i : ℝ)+(d.s i : ℝ) := by
  let c := ∑ x ∈ exceptions B, row B x i
  have hc₀ : 0≤c := sum_nonneg fun x _ => by rcases row_binary B x i with hh|hh <;> simp [hh]
  have hc₁ : c≤((exceptions B).card : ℝ) := calc
    _ ≤ ∑ _x ∈ exceptions B, (1 : ℝ) := sum_le_sum fun x _ => by
      rcases row_binary B x i with hh|hh <;> simp [hh]
    _ = _ := by simp
  have hh := sum_sdiff (f := fun x => row B x i) (regular_mem_high B)
  rw [d.high_column_sum h i] at hh
  change c+regularColumnTotal B i=28-2*(d.t i : ℝ)+(d.s i : ℝ) at hh
  rw [← hh]
  exact ⟨sub_le_iff_le_add.mpr (by
    rw [add_comm c]
    exact add_le_add_left hc₁ _),le_add_of_nonneg_left hc₀⟩

private theorem mixed_variance_inputs (a r k : ℝ) (hr : r≤4)
    (hl : 28-2*(1+k)+1-r≤a) (hu : a≤28-2*(1+k)+1) :
    23-2*k≤a ∧ a≤27-2*k := by constructor <;> linarith only [hr,hl,hu]

private theorem twin_count_cases (k : ℕ) (hk : k≤6) (h : ¬ (2≤k ∧ k≤5)) :
    1+k=1 ∨ 1+k=2 ∨ 1+k=7 := by omega

private theorem mixed_column_values {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hp : positiveCount B 6 3=2) (hm : d.m=1) (hr : (exceptions B).card≤4)
    (hn : 36≤(regular B).card) (i : Fin 13) (hne : singletonBits d i 0 ≠ singletonBits d i 1) :
    d.t i=1 ∨ d.t i=2 ∨ d.t i=7 := by
  let b := singletonBits d i
  let k := twinCount b
  have hs : d.s i=1 := (column_s d hp i).trans (mixed_bits _ _ hne)
  have ht : d.t i=1+k := by rw [column_t, mixed_bits _ _ hne]
  rw [ht]
  refine twin_count_cases k (twinCount_le b) ?_
  rintro ⟨hk₂,hk₅⟩
  have hprofile : d.profile=1 := Fin.ext hm
  obtain ⟨hq,hg⟩ := mixed_column_formulas_real b hne
  have hq' : d.projection i i=(90-28*(k : ℝ)+4*(k : ℝ)^2)/246 := by
    unfold TightFiveData.projection
    rw [fixedProjector_diag,augmented_column,hprofile]
    exact hq
  have hg' : d.center i=(165-12*(k : ℝ))/246 := by
    unfold TightFiveData.center
    rw [fixedCenter_apply,augmented_column,hprofile]
    exact hg
  have hcol := regular_column_limits d h i
  simp only [ht,hs,Nat.cast_add,Nat.cast_one] at hcol
  obtain ⟨hlo,hhi⟩ := mixed_variance_inputs _ _ _ (Nat.cast_le.mpr hr) hcol.1 hcol.2
  have hv := (d.normal_bounds h i).2
  rw [fixedVariance_eq_column_total _ _ _ (fun x => row_binary B x.val i),Fintype.card_coe,hg',hq'] at hv
  change (∑ x : ↥(regular B), row B x.val i)*_+_ ≤ _ at hv
  rw [sum_coe_sort (regular B) (fun x => row B x i)] at hv
  exact mixed_variance_impossible k hk₂ hk₅ _ _ (Nat.cast_le.mpr hn) hlo hhi hv

private def columnUniverse : Finset (Fin 13) := univ

private def pointColumns (B : Blocks) (x : Pt) : Finset (Fin 13) :=
  columnUniverse.filter fun i => x ∈ B i

private def side {B : Blocks} (d : TightFiveData B) (A : Finset (Fin 13))
    (j : Fin 8) (b : Bool) : Finset (Fin 13) :=
  A.filter fun i => singletonBits d i j = b

private def quadrant {B : Blocks} (d : TightFiveData B) (A : Finset (Fin 13))
    (a b : Bool) : Finset (Fin 13) := side d (side d A 0 a) 1 b

private theorem mem_quadrant {B : Blocks} (d : TightFiveData B) (A : Finset (Fin 13))
    (a b : Bool) (i : Fin 13) :
    i ∈ quadrant d A a b ↔ i ∈ A ∧ singletonBits d i 0=a ∧ singletonBits d i 1=b := by
  simp only [quadrant,side,mem_filter,and_assoc]

private theorem quadrant_subset {B : Blocks} (d : TightFiveData B) {A C : Finset (Fin 13)}
    (h : A ⊆ C) (a b : Bool) : quadrant d A a b ⊆ quadrant d C a b := by
  intro i hi
  rw [mem_quadrant] at hi ⊢
  exact ⟨h hi.1,hi.2⟩

private theorem side_split {B : Blocks} (d : TightFiveData B) (A : Finset (Fin 13))
    (j : Fin 8) (f : Fin 13 → ℕ) :
    (∑ i ∈ side d A j true, f i) + (∑ i ∈ side d A j false, f i) = ∑ i ∈ A, f i := by
  have hd : Disjoint (side d A j true) (side d A j false) := by
    refine disjoint_left.mpr (fun i h₁ h₂ => ?_)
    exact Bool.noConfusion ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hu : side d A j true ∪ side d A j false = A := by
    ext i
    cases hb : singletonBits d i j <;> simp [side,hb]
  rw [← sum_union hd,hu]

private theorem quadrant_split_zero {B : Blocks} (d : TightFiveData B)
    (A : Finset (Fin 13)) (a : Bool) (f : Fin 13 → ℕ) :
    (∑ i ∈ quadrant d A a true, f i)+(∑ i ∈ quadrant d A a false, f i)=
      ∑ i ∈ side d A 0 a, f i :=
  side_split d (side d A 0 a) 1 f

private theorem quadrant_split_one {B : Blocks} (d : TightFiveData B)
    (A : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    (∑ i ∈ quadrant d A true true, f i)+(∑ i ∈ quadrant d A false true, f i)=
      ∑ i ∈ side d A 1 true, f i := by
  have hcomm (a : Bool) : quadrant d A a true = side d (side d A 1 true) 0 a := by
    ext i
    simp [quadrant,side,filter_filter,and_assoc,and_left_comm,and_comm]
  rw [hcomm true,hcomm false,side_split]

private theorem quadrant_sum {B : Blocks} (d : TightFiveData B)
    (A : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    (∑ i ∈ quadrant d A true true, f i)+(∑ i ∈ quadrant d A true false, f i)+
      ((∑ i ∈ quadrant d A false true, f i)+(∑ i ∈ quadrant d A false false, f i)) =
      ∑ i ∈ A, f i := by
  rw [quadrant_split_zero,quadrant_split_zero,side_split]

private theorem point_column_weight (B : Blocks) (x : Pt) (f : Fin 13 → ℕ) :
    (∑ i ∈ pointColumns B x, f i) = ∑ i, f i * entry B x i := by
  rw [pointColumns,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hx : x ∈ B i <;> simp [entry,hx]

private theorem side_univ {B : Blocks} (d : TightFiveData B) (j : Fin 8) :
    side d columnUniverse j true = pointColumns B (d.L j).val := by
  ext i
  simp [side,pointColumns,singletonBits]

private theorem side_point_card {B : Blocks} (d : TightFiveData B) (x : Pt) (j : Fin 8) :
    (side d (pointColumns B x) j true).card = indexedSubsetDegree B {(d.L j).val,x} := by
  congr 1
  ext i
  simp [side,pointColumns,columnUniverse,singletonBits,indexedSubsetDegree,
    insert_subset_iff,singleton_subset_iff,and_comm]

private theorem intersection_card {B : Blocks} (d : TightFiveData B) (hm : d.m=1) :
    (quadrant d columnUniverse true true).card=4 := by
  unfold quadrant
  rw [side_univ,side_point_card,BoundaryIncidence.pair_comm,d.low_pair 0 1 (by decide),hm]
  decide


private theorem quadrant_card_arithmetic (a b c e : ℕ)
    (ha : a=4) (h₀ : a+b=6) (h₁ : a+c=6) (ht : a+b+(c+e)=13) :
    b=2 ∧ c=2 ∧ e=5 := by omega

private theorem quadrant_cards {B : Blocks} (d : TightFiveData B) (hm : d.m=1) :
    (quadrant d columnUniverse true true).card=4 ∧
      (quadrant d columnUniverse true false).card=2 ∧
      (quadrant d columnUniverse false true).card=2 ∧
      (quadrant d columnUniverse false false).card=5 := by
  have h₀ := quadrant_split_zero d columnUniverse true (fun _ => 1)
  have h₁ := quadrant_split_one d columnUniverse (fun _ => 1)
  have ht := quadrant_sum d columnUniverse (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,side_univ] at h₀ h₁ ht
  have hd (j : Fin 8) : (pointColumns B (d.L j).val).card=6 := low_degree B 6 (d.L j)
  rw [hd] at h₀ h₁
  rw [show columnUniverse.card=13 by decide] at ht
  have hb := intersection_card d hm
  refine ⟨hb, ?_⟩
  exact quadrant_card_arithmetic _ _ _ _ hb h₀ h₁ ht

private theorem singleton_weight {B : Blocks} (d : TightFiveData B) (hm : d.m=1)
    (j : Fin 8) (hj : j=0 ∨ j=1) :
    (∑ i ∈ side d columnUniverse j true, d.t i)=28 := by
  rw [side_univ,point_column_weight,TightFiveM0.weighted_entry_sum]
  have hpair (k : Fin 8) :
      indexedSubsetDegree B {(d.L k).val,(d.L j).val} =
        (if k=j then 6 else if k=0 ∨ k=1 then 4 else 3) := by
    by_cases hk : k=j
    · subst k
      simp
    rw [d.low_pair k j hk,hm,if_neg hk]
    rcases hj with rfl | rfl <;> (simp [hk]; split_ifs <;> decide)
  simp only [hpair]
  rcases hj with rfl|rfl <;> decide

private theorem regular_weight {B : Blocks} (d : TightFiveData B) {x : Pt}
    (hx : x ∈ regular B) : (∑ i ∈ pointColumns B x, d.t i)=24 := by
  rw [point_column_weight,TightFiveM0.weighted_entry_sum]
  have he (j : Fin 8) : indexedSubsetDegree B {(d.L j).val,x}=3 :=
    (mem_filter.mp hx).2.2 (d.L j)
  simp only [he,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

private theorem mixed_quadrant_values {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hp : positiveCount B 6 3=2) (hm : d.m=1) (hr : (exceptions B).card≤4)
    (hn : 36≤(regular B).card) {a b : Bool} (hab : a≠b)
    {i : Fin 13} (hi : i ∈ quadrant d columnUniverse a b) :
    d.t i=1 ∨ d.t i=2 ∨ d.t i=7 := by
  obtain ⟨_,h₀,h₁⟩ := (mem_quadrant d _ _ _ _).mp hi
  exact mixed_column_values d h hp hm hr hn i (fun he => hab (h₀.symm.trans (he.trans h₁)))

private theorem quadrant_t_bound {B : Blocks} (d : TightFiveData B)
    {a b : Bool} {A : Finset (Fin 13)} {i : Fin 13}
    (hi : i ∈ quadrant d A a b) : d.t i≤bitNat a+bitNat b+6 := by
  obtain ⟨_,h₀,h₁⟩ := (mem_quadrant d _ _ _ _).mp hi
  rw [column_t,h₀,h₁]
  exact Nat.add_le_add_left (twinCount_le _) _

private theorem nat_cauchy_schwarz (A : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    (∑ i ∈ A, f i)^2 ≤ A.card * (∑ i ∈ A, (f i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) f

private theorem allowed_mixed_pairs (a b c e : ℕ)
    (ha : a=1 ∨ a=2 ∨ a=7) (hb : b=1 ∨ b=2 ∨ b=7)
    (hc : c=1 ∨ c=2 ∨ c=7) (he : e=1 ∨ e=2 ∨ e=7)
    (hs : a+b=c+e)
    (h : 5*(28-(a+b))^2+4*(20-(a+b))^2 ≤ 20*(218-(a^2+b^2+c^2+e^2))) :
    a=2 ∧ b=2 ∧ c=2 ∧ e=2 := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases he with rfl|rfl|rfl <;> norm_num at hs h ⊢

private theorem mixed_weights_from_moments (w₁ w₀ q₁ q₀ a b c e : ℕ)
    (ha : a=1 ∨ a=2 ∨ a=7) (hb : b=1 ∨ b=2 ∨ b=7)
    (hc : c=1 ∨ c=2 ∨ c=7) (he : e=1 ∨ e=2 ∨ e=7)
    (hs₀ : w₁+(a+b)=28) (hs₁ : w₁+(c+e)=28)
    (hs : w₁+(a+b)+((c+e)+w₀)=48) (hq : q₁+(a^2+b^2)+((c^2+e^2)+q₀)=218)
    (h₁ : w₁^2 ≤ 4*q₁) (h₀ : w₀^2 ≤ 5*q₀) :
    a=2 ∧ b=2 ∧ c=2 ∧ e=2 := by
  have hw₁ : w₁=28-(a+b) := by omega
  have hw₀ : w₀=20-(a+b) := by omega
  apply allowed_mixed_pairs a b c e ha hb hc he (by omega)
  rw [← hw₁, ← hw₀]
  omega

private theorem sum_on_two (a b : Fin 13) (hne : a≠b) (f : Fin 13 → ℕ) :
    (∑ i ∈ ({a,b} : Finset (Fin 13)), f i)=f a+f b := by
  rw [sum_insert (by simpa only [mem_singleton] using hne),sum_singleton]

private theorem mixed_quadrants_two {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hp : positiveCount B 6 3=2) (hm : d.m=1) (hr : (exceptions B).card≤4)
    (hn : 36≤(regular B).card) :
    (∀ i ∈ quadrant d columnUniverse true false, d.t i=2) ∧
      (∀ i ∈ quadrant d columnUniverse false true, d.t i=2) := by
  obtain ⟨h₁₁,h₁₀,h₀₁,h₀₀⟩ := quadrant_cards d hm
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp h₁₀
  obtain ⟨c,e,hce,hCE⟩ := card_eq_two.mp h₀₁
  have h10 (i : Fin 13) (hi : i ∈ ({a,b} : Finset (Fin 13))) :=
    mixed_quadrant_values d h hp hm hr hn (by decide : true ≠ false) (hAB ▸ hi)
  have h01 (i : Fin 13) (hi : i ∈ ({c,e} : Finset (Fin 13))) :=
    mixed_quadrant_values d h hp hm hr hn (by decide : false ≠ true) (hCE ▸ hi)
  have hw₀ := (quadrant_split_zero d columnUniverse true d.t).trans (singleton_weight d hm 0 (Or.inl rfl))
  have hw₁ := (quadrant_split_one d columnUniverse d.t).trans (singleton_weight d hm 1 (Or.inr rfl))
  have hw := (quadrant_sum d columnUniverse d.t).trans d.first_moment
  have hq := (quadrant_sum d columnUniverse (fun i => (d.t i)^2)).trans (d.second_moment.trans
    (congrArg (fun n : ℕ => 216+2*n) hm))
  simp only [hAB,hCE,sum_on_two _ _ hab,sum_on_two _ _ hce] at hw₀ hw₁ hw hq
  have hQ₁ := nat_cauchy_schwarz (quadrant d columnUniverse true true) d.t
  have hQ₀ := nat_cauchy_schwarz (quadrant d columnUniverse false false) d.t
  rw [h₁₁] at hQ₁
  rw [h₀₀] at hQ₀
  obtain ⟨ha,hb,hc,he⟩ := mixed_weights_from_moments _ _ _ _ _ _ _ _
    (h10 a (by simp)) (h10 b (by simp)) (h01 c (by simp)) (h01 e (by simp))
    hw₀ hw₁ hw hq hQ₁ hQ₀
  constructor
  · intro i hi
    rw [hAB,mem_insert,mem_singleton] at hi
    exact hi.elim (fun hi => hi ▸ ha) (fun hi => hi ▸ hb)
  · intro i hi
    rw [hCE,mem_insert,mem_singleton] at hi
    exact hi.elim (fun hi => hi ▸ hc) (fun hi => hi ▸ he)

private structure SingletonPartition {B : Blocks} (d : TightFiveData B) : Prop where
  card11 : (quadrant d columnUniverse true true).card=4
  card10 : (quadrant d columnUniverse true false).card=2
  card01 : (quadrant d columnUniverse false true).card=2
  card00 : (quadrant d columnUniverse false false).card=5
  two10 : ∀ i ∈ quadrant d columnUniverse true false, d.t i=2
  two01 : ∀ i ∈ quadrant d columnUniverse false true, d.t i=2
  weight11 : (∑ i ∈ quadrant d columnUniverse true true, d.t i)=24
  weight00 : (∑ i ∈ quadrant d columnUniverse false false, d.t i)=16
  squareSum : (∑ i ∈ quadrant d columnUniverse false false, (d.t i)^2)+
    (∑ i ∈ quadrant d columnUniverse true true, (d.t i)^2)=202

private theorem mixed_sum {B : Blocks} (d : TightFiveData B)
    (A : Finset (Fin 13)) (hA : ∀ i ∈ A, d.t i=2) :
    (∑ i ∈ A, d.t i)=2*A.card := by
  rw [sum_congr rfl hA,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

private theorem mixed_square_sum {B : Blocks} (d : TightFiveData B)
    (A : Finset (Fin 13)) (hA : ∀ i ∈ A, d.t i=2) :
    (∑ i ∈ A, (d.t i)^2)=4*A.card := by
  have he (i : Fin 13) (hi : i ∈ A) : (d.t i)^2=(4 : ℕ) := by norm_num [hA i hi]
  rw [sum_congr rfl he,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

private theorem partition_weight_arithmetic (w₁ w₀ q₁ q₀ : ℕ)
    (hw₁ : w₁+2*2=28) (hw : w₁+2*2+(2*2+w₀)=48)
    (hq : q₁+4*2+(4*2+q₀)=218) :
    w₁=24 ∧ w₀=16 ∧ q₀+q₁=202 := by omega

private theorem singleton_partition {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (hp : positiveCount B 6 3=2) (hm : d.m=1) (hr : (exceptions B).card≤4)
    (hn : 36≤(regular B).card) : SingletonPartition d := by
  obtain ⟨h₁₁,h₁₀,h₀₁,h₀₀⟩ := quadrant_cards d hm
  obtain ⟨hm₁₀,hm₀₁⟩ := mixed_quadrants_two d h hp hm hr hn
  have hw₁ := (quadrant_split_zero d columnUniverse true d.t).trans (singleton_weight d hm 0 (Or.inl rfl))
  have hw := (quadrant_sum d columnUniverse d.t).trans d.first_moment
  have hq := (quadrant_sum d columnUniverse (fun i => (d.t i)^2)).trans (d.second_moment.trans
    (congrArg (fun n : ℕ => 216+2*n) hm))
  rw [mixed_sum d _ hm₁₀,h₁₀] at hw₁
  rw [mixed_sum d _ hm₁₀,mixed_sum d _ hm₀₁,h₁₀,h₀₁] at hw
  rw [mixed_square_sum d _ hm₁₀,mixed_square_sum d _ hm₀₁,h₁₀,h₀₁] at hq
  obtain ⟨hw₁,hw₀,hq⟩ := partition_weight_arithmetic _ _ _ _ hw₁ hw hq
  exact ⟨h₁₁,h₁₀,h₀₁,h₀₀,hm₁₀,hm₀₁,hw₁,hw₀,hq⟩

private theorem regular_counts_arithmetic (k₁₁ k₁₀ k₀₁ k₀₀ w₀ w₁ : ℕ)
    (hc₀ : k₁₁+k₁₀=3) (hc₁ : k₁₁+k₀₁=3) (h₁₀ : k₁₀≤2)
    (hcard : k₁₁+k₁₀+(k₀₁+k₀₀)=7) (hw : w₁+2*k₁₀+(2*k₀₁+w₀)=24) :
    k₀₀=k₁₁+1 ∧ (k₁₁=1 ∨ k₁₁=2 ∨ k₁₁=3) ∧ w₀+w₁=12+4*k₁₁ := by omega

private theorem one_intersection_arithmetic (w w' v v' q₀ q₀' q₁ q₁' : ℕ)
    (hw : w'+w=16) (hv : v'+v=24) (hs : w+v=16)
    (hq : (q₀'+q₀)+(q₁'+q₁)=202)
    (h₀ : w^2≤2*q₀) (h₀' : (w')^2≤3*q₀') (h₁ : v^2≤q₁) (h₁' : (v')^2≤3*q₁') :
    False := by
  zify at hw hv hs hq h₀ h₀' h₁ h₁'
  have hw' : (w' : ℤ)=16-w := by omega
  have hv0 : (v : ℤ)=16-w := by omega
  have hv' : (v' : ℤ)=8+w := by omega
  rw [hw'] at h₀'
  rw [hv0] at h₁
  rw [hv'] at h₁'
  rcases le_or_gt (w : ℤ) 8 with hb | hb
  · nlinarith only [h₀,h₀',h₁,h₁',hq,hb,sq_nonneg ((w : ℤ)-8)]
  · have hb' : (9 : ℤ)≤w := by omega
    nlinarith only [h₀,h₀',h₁,h₁',hq,hb',sq_nonneg ((w : ℤ)-9)]

private theorem three_intersections_arithmetic (w v w' v' : ℕ)
    (hw : w'+w=16) (hv : v'+v=24) (hs : w+v=24) (h₀ : w'≤6) (h₁ : v'≤8) :
    False := by omega

private theorem regular_one_intersection_impossible {B : Blocks} {d : TightFiveData B}
    (P : SingletonPartition d) (A : Finset (Fin 13))
    (h₀ : (quadrant d A false false).card=2) (h₁ : (quadrant d A true true).card=1)
    (hw : (∑ i ∈ quadrant d A false false, d.t i)+(∑ i ∈ quadrant d A true true, d.t i)=16) :
    False := by
  let S₀ := quadrant d columnUniverse false false
  let S₁ := quadrant d columnUniverse true true
  let X₀ := quadrant d A false false
  let X₁ := quadrant d A true true
  have hsub₀ : X₀ ⊆ S₀ := quadrant_subset d (subset_univ _) _ _
  have hsub₁ : X₁ ⊆ S₁ := quadrant_subset d (subset_univ _) _ _
  have hc₀' : (S₀ \ X₀).card=3 := by rw [card_sdiff hsub₀,P.card00,h₀]
  have hc₁' : (S₁ \ X₁).card=3 := by rw [card_sdiff hsub₁,P.card11,h₁]
  have hsum₀ := (sum_sdiff (f := d.t) hsub₀).trans P.weight00
  have hsum₁ := (sum_sdiff (f := d.t) hsub₁).trans P.weight11
  have hq₀ := sum_sdiff (f := fun i => (d.t i)^2) hsub₀
  have hq₁ := sum_sdiff (f := fun i => (d.t i)^2) hsub₁
  have hq := (congrArg₂ (· + ·) hq₀ hq₁).trans P.squareSum
  have hCS₀ := nat_cauchy_schwarz X₀ d.t
  have hCS₁ := nat_cauchy_schwarz X₁ d.t
  have hCS₀' := nat_cauchy_schwarz (S₀ \ X₀) d.t
  have hCS₁' := nat_cauchy_schwarz (S₁ \ X₁) d.t
  rw [h₀] at hCS₀
  rw [h₁,one_mul] at hCS₁
  rw [hc₀'] at hCS₀'
  rw [hc₁'] at hCS₁'
  exact one_intersection_arithmetic _ _ _ _ _ _ _ _ hsum₀ hsum₁ hw hq hCS₀ hCS₀' hCS₁ hCS₁'

private theorem regular_three_intersections_impossible {B : Blocks} {d : TightFiveData B}
    (P : SingletonPartition d) (A : Finset (Fin 13))
    (h₀ : (quadrant d A false false).card=4) (h₁ : (quadrant d A true true).card=3)
    (hw : (∑ i ∈ quadrant d A false false, d.t i)+(∑ i ∈ quadrant d A true true, d.t i)=24) :
    False := by
  let S₀ := quadrant d columnUniverse false false
  let S₁ := quadrant d columnUniverse true true
  let X₀ := quadrant d A false false
  let X₁ := quadrant d A true true
  have hsub₀ : X₀ ⊆ S₀ := quadrant_subset d (subset_univ _) _ _
  have hsub₁ : X₁ ⊆ S₁ := quadrant_subset d (subset_univ _) _ _
  have hc₀' : (S₀ \ X₀).card=1 := by rw [card_sdiff hsub₀,P.card00,h₀]
  have hc₁' : (S₁ \ X₁).card=1 := by rw [card_sdiff hsub₁,P.card11,h₁]
  have ht₀ : (∑ i ∈ S₀ \ X₀, d.t i) ≤ ∑ _i ∈ S₀ \ X₀, 6 :=
    sum_le_sum (fun i hi => quadrant_t_bound d (mem_sdiff.mp hi).1)
  have ht₁ : (∑ i ∈ S₁ \ X₁, d.t i) ≤ ∑ _i ∈ S₁ \ X₁, 8 :=
    sum_le_sum (fun i hi => quadrant_t_bound d (mem_sdiff.mp hi).1)
  rw [sum_const,Nat.nsmul_eq_mul,hc₀',one_mul] at ht₀
  rw [sum_const,Nat.nsmul_eq_mul,hc₁',one_mul] at ht₁
  exact three_intersections_arithmetic _ _ _ _ ((sum_sdiff (f := d.t) hsub₀).trans P.weight00)
    ((sum_sdiff (f := d.t) hsub₁).trans P.weight11) hw ht₀ ht₁

private theorem regular_mixed_card {B : Blocks} {d : TightFiveData B}
    (P : SingletonPartition d) {x : Pt} (hx : x ∈ regular B) :
    (quadrant d (pointColumns B x) true false).card=1 := by
  let A := pointColumns B x
  have hd : A.card=7 := regular_degree B 6 3 hx
  have hpair (j : Fin 8) : (side d A j true).card=3 :=
    (side_point_card d x j).trans ((mem_filter.mp hx).2.2 (d.L j))
  have h₀ := quadrant_split_zero d A true (fun _ => 1)
  have h₁ := quadrant_split_one d A (fun _ => 1)
  have hc := quadrant_sum d A (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,hpair,hd] at h₀ h₁ hc
  have hle := (card_le_card (quadrant_subset d (show A ⊆ columnUniverse from subset_univ _) true false)).trans_eq P.card10
  have hw := (quadrant_sum d A d.t).trans (regular_weight d hx)
  have h10 : ∀ i ∈ quadrant d A true false, d.t i=2 :=
    fun i hi => P.two10 i (quadrant_subset d (subset_univ _) _ _ hi)
  have h01 : ∀ i ∈ quadrant d A false true, d.t i=2 :=
    fun i hi => P.two01 i (quadrant_subset d (subset_univ _) _ _ hi)
  rw [mixed_sum d _ h10,mixed_sum d _ h01] at hw
  obtain ⟨h00,hcases,hweight⟩ := regular_counts_arithmetic _ _ _ _ _ _ h₀ h₁ hle hc hw
  rcases hcases with ht|ht|ht
  · rw [ht] at h00 hweight
    exact (regular_one_intersection_impossible P A h00 ht hweight).elim
  · rw [ht] at h₀
    exact Nat.add_left_cancel h₀
  · rw [ht] at h00 hweight
    exact (regular_three_intersections_impossible P A h00 ht hweight).elim

private theorem mixed_row_total {B : Blocks} {d : TightFiveData B}
    (P : SingletonPartition d) {x : Pt} (hx : x ∈ regular B) :
    (∑ i ∈ quadrant d columnUniverse true false, row B x i)=1 := by
  have he : (quadrant d columnUniverse true false).filter (fun i => x ∈ B i) =
      quadrant d (pointColumns B x) true false := by
    ext i
    simp [mem_quadrant,pointColumns,and_assoc,and_left_comm,and_comm]
  have hcard := regular_mixed_card P hx
  rw [← he,card_eq_sum_ones,sum_filter] at hcard
  have hc := congrArg (fun n : ℕ => (n : ℝ)) hcard
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,AffineCapacity.row] using hc

private theorem mixed_column_lower (a r : ℝ) (h : 28-2*2+1-r≤a) : 25-r≤a := by
  linarith only [h]

private theorem mixed_population_contradiction (r n : ℝ) (hb : r+n=40) (hr : r≤4)
    (h : 2*(25-r)≤n) : False := by linarith only [hb,hr,h]

private theorem mixed_final_contradiction {B : Blocks} {d : TightFiveData B}
    (P : SingletonPartition d) (h : CoverData B) (hp : positiveCount B 6 3=2)
    (hr : (exceptions B).card≤4) (hb : (exceptions B).card+(regular B).card=40) : False := by
  let S := quadrant d columnUniverse true false
  have htotal : (∑ i ∈ S, regularColumnTotal B i)=((regular B).card : ℝ) := by
    unfold regularColumnTotal
    rw [sum_comm]
    rw [sum_congr rfl (fun x hx => mixed_row_total P hx), sum_const,nsmul_eq_mul,mul_one]
  have hlo (i : Fin 13) (hi : i ∈ S) :
      25-((exceptions B).card : ℝ)≤regularColumnTotal B i := by
    obtain ⟨_,h₀,h₁⟩ := (mem_quadrant d _ _ _ _).mp hi
    have hs : d.s i=1 := by rw [column_s d hp,h₀,h₁]; decide
    have ht := P.two10 i hi
    have hl := (regular_column_limits d h i).1
    rw [ht,hs] at hl
    exact mixed_column_lower _ _ (by simpa only [Nat.cast_ofNat,Nat.cast_one] using hl)
  have hh := sum_le_sum hlo
  rw [sum_const,nsmul_eq_mul,P.card10,htotal] at hh
  have hb' := congrArg (fun n : ℕ => (n : ℝ)) hb
  simp only [Nat.cast_add,Nat.cast_ofNat] at hb'
  exact mixed_population_contradiction _ _ hb' (Nat.cast_le.mpr hr) hh

private theorem m1_population_arithmetic (e p m r n : ℕ) (he : e=0) (hp : p=2) (hm : m=1)
    (hcard : r+n+e=40) (hr : r≤e+p*(3-m)) :
    r≤4 ∧ r+n=40 ∧ 36≤n := by
  subst e; subst p; subst m
  omega

/-- Mutual excess one makes the four mixed columns incompatible with the regular row counts. -/
theorem no_corank_five_tight_m1 {B : Blocks} (d : TightFiveData B) (h : CoverData B)
    (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 2) (hm : d.m = 1) : False := by
  have ht : eta B 6+positiveCount B 6 3=2 := by rw [he,hp]
  have hc : (exceptions B).card+(regular B).card=(highPoints B 6).card :=
    card_sdiff_add_card_eq_card (regular_mem_high B)
  have hb := high_card_add_excess B h
  rw [← hc] at hb
  obtain ⟨hr,hct,hn⟩ := m1_population_arithmetic _ _ _ _ _ he hp hm hb (d.exception_card_bounds h ht).2
  exact mixed_final_contradiction (singleton_partition d h hp hm hr hn) h hp hr hct

private theorem five_cases_budget (e p f : ℕ) (hc : CorankFiveCases e p f) :
    e+p≤2 := by
  rcases hc with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide

private theorem tight_dispatch_arithmetic (m : ℕ) (h : m≤2) : m=0 ∨ m=1 ∨ m=2 := by omega

private theorem nonzero_mutual_budget (e p m : ℕ) (ht : e+p=2)
    (hz : p<2 → m=0) (hm : m≠0) : e=0 ∧ p=2 := by omega

/-- Every admissible corank-five branch is impossible. -/
theorem no_corank_five (B : Blocks) (h : CoverData B) (hu : corank B = 5)
    (hc : CorankFiveCases (eta B 6) (positiveCount B 6 3) (regular B).card) : False := by
  rcases lt_or_eq_of_le (five_cases_budget _ _ _ hc) with hlt | ht
  · exact no_corank_five_non_tight B h hu hc hlt
  obtain ⟨d⟩ := tight_five_data B h hu ht
  rcases tight_dispatch_arithmetic d.m d.m_le with hm | hm | hm
  · exact no_corank_five_tight_m0 d h ht hm
  · obtain ⟨he,hp⟩ := nonzero_mutual_budget _ _ _ ht d.m_zero (hm.trans_ne (by decide))
    exact no_corank_five_tight_m1 d h he hp hm
  · obtain ⟨he,hp⟩ := nonzero_mutual_budget _ _ _ ht d.m_zero (hm.trans_ne (by decide))
    exact no_corank_five_tight_m2 d h he hp hm

end Cover54
