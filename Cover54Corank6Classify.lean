import Cover54Low
import Cover54Corank6Data

/-!
# Classification of the corank-six low supports

Tight rank produces seven twin classes. Their incidence rows are classified
by reindexing the first two rows into a fixed form and checking all later
extensions against one table per parent. Column signatures retain multiplicities,
so equality of signatures determines a permutation of the columns.
-/

namespace Cover54

open Finset
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

/-- The seven low supports and the incidence constraints of the corank-six case. -/
structure CorankSixData (B : Blocks) where
  regular_eq_high : regular B = highPoints B 6
  regular_card : (regular B).card = 40
  L : Fin 7 → LowSix B
  supports : ∀ a : LowSix B, ∃ j, lowRow B (L j) = lowRow B a
  distinct : Function.Injective (lowRow B ∘ L)
  fibre : ∀ j, ((univ : Finset (LowSix B)).filter
    (fun a => lowRow B a = lowRow B (L j))).card = 2
  low_degree : ∀ j, indexedDegree B (L j).val = 6
  low_pair : ∀ j k, j ≠ k → indexedSubsetDegree B {(L j).val, (L k).val} = 3
  low_triple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∃ i, (L a).val ∈ B i ∧ (L b).val ∈ B i ∧ (L c).val ∈ B i
  regular_incidence : ∀ x ∈ regular B, indexedDegree B x = 7 ∧
    (∀ j, indexedSubsetDegree B {(L j).val, x} = 3) ∧
    (∀ a b, a ≠ b → ∃ i, (L a).val ∈ B i ∧ (L b).val ∈ B i ∧ x ∈ B i)
  column_count : ∀ i, ((regular B).filter (fun x => x ∈ B i)).card +
    2 * ((univ : Finset (Fin 7)).filter (fun j => (L j).val ∈ B i)).card = 28

private theorem covers_distinct_points {B : Blocks} (h : CoverData B) {a b c : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i := by
  have hcard : ({a,b,c} : Finset Pt).card = 3 := by
    rw [card_insert_of_not_mem (by simp [hab,hac]),card_insert_of_not_mem (by simp [hbc]),card_singleton]
  obtain ⟨i,hi⟩ := h.covers {a,b,c} hcard
  exact ⟨i,hi (by simp),hi (by simp),hi (by simp)⟩

private theorem six_support_count (B : Blocks) (h : CoverData B) (he : eta B 6 = 0)
    (hf : ∀ a : LowSix B, ((univ : Finset (LowSix B)).filter
      (fun x => lowRow B x = lowRow B a)).card = 2) : (lowSupports B).card = 7 := by
  classical
  let f (v : Fin 13 → ℝ) := ((univ : Finset (LowSix B)).filter
    (fun a => lowRow B a = v)).card
  have hconst (v : Fin 13 → ℝ) (hv : v ∈ lowSupports B) : f v = 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact hf x
  have hcount : (lowPoints B 6).card = ∑ v ∈ lowSupports B, f v := by
    simpa only [card_univ,Fintype.card_coe] using
      card_eq_sum_card_image (lowRow B) (univ : Finset (LowSix B))
  rw [sum_congr rfl hconst,sum_const,Nat.nsmul_eq_mul,low_card B h,he,add_zero] at hcount
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hcount.symm

private def incidenceBit (B : Blocks) (i : Fin 13) (x : Pt) : ℕ :=
  if x ∈ B i then 1 else 0

private theorem bit_const_on_support {B : Blocks} {a b : LowSix B}
    (h : lowRow B a = lowRow B b) (i : Fin 13) :
    incidenceBit B i a.val = incidenceBit B i b.val := by
  have cast_bit (x : LowSix B) : (incidenceBit B i x.val : ℝ) = lowRow B x i := by
    by_cases hx : x.val ∈ B i <;> simp [incidenceBit,lowRow,AffineCapacity.row,hx]
  apply Nat.cast_injective (R := ℝ)
  rw [cast_bit,cast_bit,h]

private theorem sum_incidence_bit (B : Blocks) (i : Fin 13) (A : Finset Pt) :
    (∑ x ∈ A, incidenceBit B i x) = (A.filter (fun x => x ∈ B i)).card := by
  simp only [card_eq_sum_ones,sum_filter,incidenceBit]

private theorem six_column_count {B : Blocks} (h : CoverData B) (hreg : regular B = highPoints B 6)
    (L : Fin 7 → LowSix B) (hs : ∀ a : LowSix B, ∃ j, lowRow B (L j) = lowRow B a)
    (hi : Function.Injective (lowRow B ∘ L))
    (hf : ∀ a : LowSix B, ((univ : Finset (LowSix B)).filter
      (fun x => lowRow B x = lowRow B a)).card = 2) (i : Fin 13) :
    ((regular B).filter (fun x => x ∈ B i)).card +
      2 * ((univ : Finset (Fin 7)).filter (fun j => (L j).val ∈ B i)).card = 28 := by
  classical
  choose ix hx using hs
  have hfib (j : Fin 7) : (univ.filter (fun a : LowSix B => ix a = j)) =
      univ.filter (fun a : LowSix B => lowRow B a = lowRow B (L j)) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,← hx a]
    exact hi.eq_iff.symm
  have hgroup (j : Fin 7) : (∑ a ∈ univ.filter (fun a : LowSix B => ix a = j),
      incidenceBit B i a.val) = 2 * incidenceBit B i (L j).val := by
    rw [hfib j,sum_congr rfl (g := fun _ => incidenceBit B i (L j).val)
      (fun a ha => bit_const_on_support (mem_filter.mp ha).2 i),
      sum_const,Nat.nsmul_eq_mul,hf]
  have hlow : (∑ a : LowSix B, incidenceBit B i a.val) =
      2 * ((univ : Finset (Fin 7)).filter (fun j => (L j).val ∈ B i)).card := by
    rw [← sum_fiberwise (univ : Finset (LowSix B)) ix (fun a => incidenceBit B i a.val),
      sum_congr rfl (fun j _ => hgroup j), ← mul_sum]
    simp only [incidenceBit,← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have hsplit := sum_sdiff (f := incidenceBit B i) (subset_univ (lowPoints B 6))
  change (∑ x ∈ highPoints B 6, incidenceBit B i x) + _ = _ at hsplit
  rw [← hreg, ← sum_coe_sort (lowPoints B 6) (incidenceBit B i), hlow,
    sum_incidence_bit,sum_incidence_bit] at hsplit
  have hblock : (univ.filter fun x : Pt => x ∈ B i) = B i := by ext x; simp
  rwa [hblock,h.size] at hsplit

/-- All low points occur in twin fibres when the incidence rank is seven. -/
theorem corank_six_data (B : Blocks) (h : CoverData B) (hu : corank B = 6)
    (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 0) (hf : (regular B).card = 40) :
    Nonempty (CorankSixData B) := by
  classical
  have hhigh := high_card_add_excess B h
  rw [he,add_zero] at hhigh
  have hreg := eq_of_subset_of_card_le (regular_mem_high B) (hhigh.trans hf.symm).le
  have ht := tight_rank_eq B h hu (by rw [he,hp])
  have hz (x : LowSix B) : deficit B 6 3 x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hc : 0 < positiveCount B 6 3 := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hpos⟩⟩
    exact (Nat.ne_of_gt hc) hp
  have htw := tight_low_twins B h ht
  have hfc (x : LowSix B) : ((univ : Finset (LowSix B)).filter
      (fun z => lowRow B z = lowRow B x)).card = 2 := by
    simpa only [hz x,if_true] using low_fibre_card B x (fun a ha => by
      obtain ⟨b,hb,hrow,hunique,_⟩ := htw a ha
      exact ⟨b,hb,hrow,hunique⟩) h
  have hcard := six_support_count B h he hfc
  let e : Fin 7 ≃ ↥(lowSupports B) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  have hchoose (j : Fin 7) : ∃ a : LowSix B, lowRow B a = (e j).val := by
    obtain ⟨a,_,ha⟩ := mem_image.mp (e j).property
    exact ⟨a,ha⟩
  choose L hL using hchoose
  have hdist : Function.Injective (lowRow B ∘ L) :=
    fun j k hjk => e.injective (Subtype.ext ((hL j).symm.trans (hjk.trans (hL k))))
  have hs (a : LowSix B) : ∃ j, lowRow B (L j) = lowRow B a := by
    let v : ↥(lowSupports B) := ⟨lowRow B a,mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨j,hj⟩ := e.surjective v
    exact ⟨j,(hL j).trans (congrArg Subtype.val hj)⟩
  have hne {a b : Fin 7} (hne : a ≠ b) : (L a).val ≠ (L b).val :=
    fun eq => hne (hdist (congrArg (lowRow B) (Subtype.ext eq)))
  refine ⟨⟨hreg,hf,L,hs,hdist,fun j => hfc (L j),fun j => low_degree B 6 (L j),
    ?_,?_,?_,six_column_count h hreg L hs hdist hfc⟩⟩
  · intro j k hjk
    obtain ⟨z,_,hrow,_,hpair⟩ := htw (L j) (hz (L j))
    exact hpair (L k) (fun eq => (hne hjk) (congrArg Subtype.val eq.symm))
      (fun eq => hjk.symm (hdist ((congrArg (lowRow B) eq).trans hrow)))
  · intro a b c hab hac hbc
    exact covers_distinct_points h (hne hab) (hne hac) (hne hbc)
  · intro x hx
    have hh := mem_filter.mp hx
    exact ⟨hh.2.1,fun j => hh.2.2 (L j),fun a b hab =>
      covers_distinct_points h (hne hab) (low_ne_high B 6 (L a) hh.1)
        (low_ne_high B 6 (L b) hh.1)⟩

end Cover54

namespace Cover54

open Finset CorankSixTables

private def encodeBits : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * encodeBits bs + (if b then 1 else 0)

private theorem bit_digit_div (b : Bool) (a : Nat) :
    (2*a + (if b then 1 else 0)) / 2 = a := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

private theorem encodeBits_testBit (bs : List Bool) (i : Nat) (hi : i < bs.length) :
    (encodeBits bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [encodeBits, Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      rw [encodeBits,Nat.testBit_succ,bit_digit_div]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem encodeBits_lt (bs : List Bool) : encodeBits bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [encodeBits,List.length_cons,Nat.pow_succ,Bool.false_eq_true,
      ↓reduceIte] <;> omega

/-- Little-endian bit encoding of a Boolean vector. -/
def lowRowMask {k : Nat} (f : Fin k → Bool) : Nat := encodeBits (List.ofFn f)

theorem lowRowMask_testBit {k : Nat} (f : Fin k → Bool) (i : Fin k) :
    (lowRowMask f).testBit i.val = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [lowRowMask,encodeBits_testBit _ _ hi]
  simp

private theorem lowRowMask_injective {k : Nat} : Function.Injective (@lowRowMask k) := by
  intro f g he
  funext i
  rw [← lowRowMask_testBit f i,he,lowRowMask_testBit]

private def insertSignature (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSignature a bs

private def sortSignature : List Nat → List Nat
  | [] => []
  | a :: as => insertSignature a (sortSignature as)

private theorem insertSignature_perm (a : Nat) (l : List Nat) :
    (insertSignature a l).Perm (a :: l) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases hab : a ≤ b
    · rw [insertSignature,if_pos hab]
    · rw [insertSignature,if_neg hab]
      exact (ih.cons b).trans (by apply List.Perm.swap)

private theorem sortSignature_perm (l : List Nat) : (sortSignature l).Perm l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    exact (insertSignature_perm a (sortSignature as)).trans (ih.cons a)

/-- The sorted list of column bitmasks, with repeated columns retained. -/
def columnSignature {k : Nat} (M : Fin k → Fin 13 → Bool) : List Nat :=
  sortSignature (List.ofFn fun i : Fin 13 => lowRowMask (fun j => M j i))

private theorem weight_eq_length_filter {n : Nat} (f : Fin n → Bool) :
    ((univ : Finset (Fin n)).filter (fun i => f i = true)).card =
      ((List.finRange n).filter f).length := by
  rw [Fin.univ_def]
  change (Multiset.filter (fun i : Fin n => f i = true) ↑(List.finRange n)).card = _
  rw [Multiset.filter_coe,Multiset.coe_card]
  congr 1
  apply List.filter_congr
  intro i _
  cases f i <;> rfl

private theorem fibre_card_ofFn (f : Fin 13 → Nat) (v : Nat) :
    Fintype.card {i // f i = v} = (List.ofFn f).count v := by
  rw [Fintype.card_subtype]
  have h := weight_eq_length_filter (fun i => f i == v)
  simp only [beq_iff_eq] at h
  rw [h,List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  rfl

private theorem columns_matched_by_fibres {k : Nat} (M N : Fin k → Fin 13 → Bool)
    (h : ∀ v : Nat, Fintype.card {i : Fin 13 // lowRowMask (fun j => M j i) = v} =
      Fintype.card {i : Fin 13 // lowRowMask (fun j => N j i) = v}) :
    ∃ σ : Equiv.Perm (Fin 13), ∀ j i, M j (σ i) = N j i := by
  let e (v : Nat) : {i : Fin 13 // lowRowMask (fun j => N j i) = v} ≃
      {i : Fin 13 // lowRowMask (fun j => M j i) = v} :=
    Fintype.equivOfCardEq (h v).symm
  refine ⟨Equiv.ofFiberEquiv e, fun j i => ?_⟩
  exact congrFun (lowRowMask_injective (Equiv.ofFiberEquiv_map e i)) j

/-- Equal sorted column signatures give a column permutation. -/
theorem column_signature_perm {k : Nat} {M N : Fin k → Fin 13 → Bool}
    (h : columnSignature M = columnSignature N) :
    ∃ σ : Equiv.Perm (Fin 13), ∀ j i, M j (σ i) = N j i := by
  apply columns_matched_by_fibres M N
  let f := List.ofFn (fun i : Fin 13 => lowRowMask (fun j => M j i))
  let g := List.ofFn (fun i : Fin 13 => lowRowMask (fun j => N j i))
  change sortSignature f = sortSignature g at h
  have hperm : f.Perm g := (sortSignature_perm f).symm.trans
    (h ▸ sortSignature_perm g)
  intro v
  rw [fibre_card_ofFn,fibre_card_ofFn]
  exact hperm.count_eq v

def lowRowWeight (f : Fin 13 → Bool) : Nat :=
  ((univ : Finset (Fin 13)).filter (fun i => f i = true)).card

private def maskMatrix {k : Nat} (r : Fin k → Nat) (j : Fin k) (i : Fin 13) : Bool :=
  (r j).testBit i.val

private def quadrantBits3 : Nat → List (List Bool)
  | 0 => [[false, false, false]]
  | 1 => [[true, false, false], [false, true, false], [false, false, true]]
  | 2 => [[true, true, false], [true, false, true], [false, true, true]]
  | 3 => [[true, true, true]]
  | _ => []

private def quadrantBits4 : Nat → List (List Bool)
  | 0 => [[false, false, false, false]]
  | 1 => [[true, false, false, false], [false, true, false, false],
      [false, false, true, false], [false, false, false, true]]
  | 2 => [[true, true, false, false], [true, false, true, false],
      [false, true, true, false], [true, false, false, true],
      [false, true, false, true], [false, false, true, true]]
  | 3 => [[true, true, true, false], [true, true, false, true],
      [true, false, true, true], [false, true, true, true]]
  | 4 => [[true, true, true, true]]
  | _ => []

private def candidateRowsFor (a : Nat) : List (List Bool) :=
  (quadrantBits3 a).flatMap fun q₀ =>
    (quadrantBits3 (3-a)).flatMap fun q₁ =>
      (quadrantBits3 (3-a)).flatMap fun q₂ =>
        (quadrantBits4 a).map fun q₃ => q₀ ++ q₁ ++ q₂ ++ q₃

/-- The normalized candidate rows, in little-endian quadrant order. -/
private def candidateRows : List (List Bool) := [1, 2, 3].flatMap candidateRowsFor

/-- The 274 normalized masks obtained by choosing the four quadrants directly. -/
def candLowMasks : List Nat := candidateRows.map encodeBits

set_option maxRecDepth 4000 in
/-- There are 274 candidate masks after normalizing the first two rows. -/
theorem candLowMasks_length : candLowMasks.length = 274 := by
  rw [candLowMasks, List.length_map]
  decide

private theorem quadrant_three_mem : ∀ x y z : Bool,
    [x,y,z] ∈ quadrantBits3 ([x,y,z].countP id) := by decide

private theorem quadrant_four_mem : ∀ x y z w : Bool,
    [x,y,z,w] ∈ quadrantBits4 ([x,y,z,w].countP id) := by decide

private theorem lowRowWeight_eq_count (f : Fin 13 → Bool) :
    lowRowWeight f = (List.ofFn f).countP id := by
  rw [lowRowWeight, weight_eq_length_filter, List.ofFn_eq_map, List.countP_map,
    List.countP_eq_length_filter]
  rfl

private theorem quadrant_weights (a b c d : Nat)
    (hw : a+b+c+d=6) (h0 : a+b=3) (h1 : a+c=3) (hpos : 0<a) :
    a ∈ [1,2,3] ∧ b=3-a ∧ c=3-a ∧ d=a := by
  have ha : a=1 ∨ a=2 ∨ a=3 := by omega
  exact ⟨by simpa using ha, by omega, by omega, by omega⟩

private theorem candidateRows_complete (f : Fin 13 → Bool)
    (hw : lowRowWeight f = 6)
    (h0 : lowRowWeight (fun i => (63 : Nat).testBit i.val && f i) = 3)
    (h1 : lowRowWeight (fun i => (455 : Nat).testBit i.val && f i) = 3)
    (htr : ∃ i : Fin 13, (7 : Nat).testBit i.val = true ∧ f i = true) :
    List.ofFn f ∈ candidateRows := by
  let q₀ := [f 0, f 1, f 2]
  let q₁ := [f 3, f 4, f 5]
  let q₂ := [f 6, f 7, f 8]
  let q₃ := [f 9, f 10, f 11, f 12]
  have hf : List.ofFn f = q₀ ++ q₁ ++ q₂ ++ q₃ := by rfl
  have hf0 : List.ofFn (fun i : Fin 13 => (63 : Nat).testBit i.val && f i) =
      q₀ ++ q₁ ++ [false, false, false, false, false, false, false] := by rfl
  have hf1 : List.ofFn (fun i : Fin 13 => (455 : Nat).testBit i.val && f i) =
      q₀ ++ [false, false, false] ++ q₂ ++ [false, false, false, false] := by rfl
  rw [lowRowWeight_eq_count, hf, List.countP_append, List.countP_append, List.countP_append] at hw
  rw [lowRowWeight_eq_count, hf0] at h0
  rw [lowRowWeight_eq_count, hf1] at h1
  have h0' : q₀.countP id + q₁.countP id = 3 := by
    simpa only [List.countP_append, show [false, false, false, false, false, false, false].countP id = 0 by decide,
      Nat.add_zero] using h0
  have h1' : q₀.countP id + q₂.countP id = 3 := by
    simpa only [List.countP_append, show [false, false, false].countP id = 0 by decide,
      show [false, false, false, false].countP id = 0 by decide, Nat.add_zero] using h1
  obtain ⟨i,hi,hfi⟩ := htr
  have hit : true ∈ q₀ := by
    simp only [q₀, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases i <;> first
    | exact Or.inl hfi.symm
    | exact Or.inr (Or.inl hfi.symm)
    | exact Or.inr (Or.inr hfi.symm)
    | exact (Bool.false_ne_true hi).elim
  have hpos : 0 < q₀.countP id := by
    rw [List.countP_eq_length_filter]
    apply List.length_pos_of_ne_nil
    intro hz
    have ht := List.mem_filter.mpr (show true ∈ q₀ ∧ id true = true from ⟨hit,rfl⟩)
    rw [hz] at ht
    exact List.not_mem_nil ht
  let a := q₀.countP id
  have htot : a+q₁.countP id+q₂.countP id+q₃.countP id=6 := by
    simpa only [a,Nat.add_assoc] using hw
  obtain ⟨ha,hb,hc,hd⟩ := quadrant_weights a _ _ _ htot h0' h1' hpos
  rw [hf]
  refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
  unfold candidateRowsFor
  refine List.mem_flatMap.mpr ⟨q₀,quadrant_three_mem _ _ _,?_⟩
  refine List.mem_flatMap.mpr ⟨q₁,?_,?_⟩
  · rw [← hb]
    exact quadrant_three_mem _ _ _
  refine List.mem_flatMap.mpr ⟨q₂,?_,?_⟩
  · rw [← hc]
    exact quadrant_three_mem _ _ _
  refine List.mem_map.mpr ⟨q₃,?_,rfl⟩
  rw [← hd]
  exact quadrant_four_mem _ _ _ _

/-- A row meeting the two fixed rows and their common columns occurs in the list. -/
theorem candLowMasks_complete (f : Fin 13 → Bool)
    (hw : lowRowWeight f = 6)
    (h0 : lowRowWeight (fun i => (63 : Nat).testBit i.val && f i) = 3)
    (h1 : lowRowWeight (fun i => (455 : Nat).testBit i.val && f i) = 3)
    (htr : ∃ i : Fin 13, (7 : Nat).testBit i.val = true ∧ f i = true) :
    lowRowMask f ∈ candLowMasks :=
  List.mem_map.mpr ⟨List.ofFn f, candidateRows_complete f hw h0 h1 htr, rfl⟩

private def dotBool : List Bool → List Bool → Nat
  | true :: as, true :: bs => 1 + dotBool as bs
  | _ :: as, _ :: bs => dotBool as bs
  | _, _ => 0

private def tripleHitBool : List Bool → List Bool → List Bool → Bool
  | true :: _, true :: _, true :: _ => true
  | _ :: as, _ :: bs, _ :: cs => tripleHitBool as bs cs
  | _, _, _ => false

private theorem dotBool_ofFn_countP {n : Nat} (a b : Fin n → Bool) :
    dotBool (List.ofFn a) (List.ofFn b) =
      (List.ofFn fun i => a i && b i).countP id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.countP_cons]
    cases ha : a 0 <;> cases hb : b 0 <;> simp [dotBool, ha, hb, ih, Nat.add_comm]

private theorem dotBool_ofFn {n : Nat} (a b : Fin n → Bool) :
    dotBool (List.ofFn a) (List.ofFn b) =
      ((univ : Finset (Fin n)).filter (fun i => (a i && b i) = true)).card := by
  rw [dotBool_ofFn_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    weight_eq_length_filter]
  rfl

private theorem tripleHitBool_ofFn {n : Nat} (a b c : Fin n → Bool) :
    tripleHitBool (List.ofFn a) (List.ofFn b) (List.ofFn c) = true ↔
      ∃ i, a i = true ∧ b i = true ∧ c i = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      simp [List.ofFn_zero, tripleHitBool] at h
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ, Fin.exists_fin_succ]
    cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;>
      simp [tripleHitBool, ha, hb, hc, ih]

end Cover54

namespace Cover54

open Finset CorankSixTables

private def extendMasks {k : Nat} (p : Fin k → Nat) (m : Nat) : Fin (k+1) → Nat :=
  fun j => if hj : j.val < k then p ⟨j.val,hj⟩ else m

@[simp] private theorem extendMasks_last {k : Nat} (p : Fin k → Nat) (m : Nat) :
    extendMasks p m (Fin.last k) = m := by simp [extendMasks]

@[simp] private theorem extendMasks_castSucc {k : Nat} (p : Fin k → Nat) (m : Nat) (j : Fin k) :
    extendMasks p m j.castSucc = p j := by simp [extendMasks,Fin.castSucc, j.isLt]


private def reorderList {α : Type*} (ord : List Nat) (rows : List α) (fallback : α) : List α :=
  ord.map (fun i => rows[i]?.getD fallback)

private theorem ofFn_getD_list {α : Type*} {k : Nat} (l : List α) (h : l.length = k)
    (fallback : α) : (List.ofFn fun j : Fin k => l[j.val]?.getD fallback) = l := by
  subst k
  have he (j : Fin l.length) : l[j.val]?.getD fallback = l[j.val] := by
    simp only [List.getElem?_eq_getElem j.isLt, Option.getD_some]
  simpa only [he] using List.ofFn_getElem l

private theorem reorderList_ofFn {α : Type*} {k : Nat} (rows : Fin k → α) (fallback : α)
    (ord : List Nat) (h : ord.Perm (List.range k)) :
    ∃ ρ : Equiv.Perm (Fin k), reorderList ord (List.ofFn rows) fallback =
      List.ofFn (fun j => rows (ρ j)) := by
  have hlen : ord.length = k := by simpa using h.length_eq
  have hin (j : Fin k) : j.val < ord.length := by rw [hlen]; exact j.isLt
  have hb (j : Fin k) : ord[j.val]'(hin j) < k :=
    List.mem_range.mp (h.mem_iff.mp (List.getElem_mem (hin j)))
  let r (j : Fin k) : Fin k := ⟨ord[j.val]'(hin j), hb j⟩
  have hn := h.nodup_iff.mpr List.nodup_range
  have hi : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    exact (hn.getElem_inj_iff (hi := hin i) (hj := hin j)).mp (congrArg Fin.val hij)
  let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi)
  refine ⟨ρ, ?_⟩
  have hget (i : Fin k) : (ρ i).val = ord[i.val]?.getD 0 := by
    rw [List.getElem?_eq_getElem (hin i), Option.getD_some]
    rfl
  have ho : (List.ofFn fun i : Fin k => (ρ i).val) = ord := by
    simpa only [hget] using ofFn_getD_list ord hlen 0
  rw [reorderList, ← ho, List.map_ofFn]
  congr 1
  funext j
  simp [List.getElem?_ofFn, (ρ j).isLt]

private def decodeLE : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, m => decide (m % 2 = 1) :: decodeLE n (m / 2)

private def decode13 (m : Nat) : List Bool := decodeLE 13 m

private def columnCodes : List (List Bool) → List Nat
  | [] => List.replicate 13 0
  | row :: rows => List.zipWith (fun b c => 2 * c + (if b then 1 else 0)) row (columnCodes rows)

private def colSigBool (rows : List (List Bool)) : List Nat :=
  sortSignature (columnCodes rows)

private def representativeRows (k idx : Nat) : List (List Bool) :=
  ((representatives k)[idx]?.getD []).map decode13

private def upperTriples (cand : List Bool) : List (List Bool) → Bool
  | [] => true
  | row :: rows => rows.all (tripleHitBool cand row) && upperTriples cand rows

private def extensionTestBool (rows : List (List Bool)) (cand : List Bool) : Bool :=
  match rows with
  | first :: second :: rest =>
    rest.all (fun row => dotBool cand row == 3) &&
    rest.all (tripleHitBool cand first) &&
    rest.all (tripleHitBool cand second) &&
    upperTriples cand rest
  | _ => false

private def cachedPrefix (idx : Nat) : List (List Bool) × List (List Bool) :=
  (representativeRows 4 idx, cachedFourRows[idx]?.getD [])

private def prefixEntries : List (List (List Bool) × List (List Bool)) :=
  (List.range 7).map cachedPrefix

private def candidatePool (rows : List (List Bool)) : List (List Bool) :=
  match rows with
  | a :: b :: c :: d :: _ =>
    match prefixEntries.find? (fun entry => entry.1 == [a,b,c,d]) with
    | some entry => entry.2
    | none => candidateRows
  | _ => candidateRows



-- Each cached pool is exactly the structural filter for one four-row form.
set_option maxRecDepth 8000 in
private theorem cachedPrefix_exact (idx : Fin 7) :
    (cachedPrefix idx.val).2 =
      candidateRows.filter (extensionTestBool (cachedPrefix idx.val).1) := by
  fin_cases idx <;> decide +kernel

private theorem candidatePool_complete (rows : List (List Bool)) (cand : List Bool)
    (hm : cand ∈ candidateRows) (hv : extensionTestBool rows cand = true) :
    cand ∈ candidatePool rows := by
  match rows with
  | [] | [_] | [_, _] | [_, _, _] => exact hm
  | a :: b :: c :: d :: rest =>
    have hv₄ : extensionTestBool [a,b,c,d] cand = true := by
      simp [extensionTestBool,upperTriples] at hv ⊢
      tauto
    simp only [candidatePool]
    split
    · rename_i entry hfound
      have hentry := List.mem_of_find?_eq_some hfound
      have hmatched := List.find?_some hfound
      have he : entry.1 = [a,b,c,d] := beq_iff_eq.mp hmatched
      obtain ⟨idx,hidx,rfl⟩ := List.mem_map.mp hentry
      rw [cachedPrefix_exact ⟨idx,List.mem_range.mp hidx⟩]
      exact List.mem_filter.mpr ⟨hm,by rw [he]; exact hv₄⟩
    · exact hm

private def witnessList (k : Nat) : List (List (Witness k)) :=
  match k with
  | 2 => witnesses2
  | 3 => witnesses3
  | 4 => witnesses4
  | 5 => witnesses5
  | 6 => witnesses6
  | _ => []

private def witnessAt (k idx : Nat) : List (Witness k) :=
  (witnessList k)[idx]?.getD []

private def witnessKey {k : Nat} (rows : List (List Bool)) (w : Witness k) : List Nat :=
  colSigBool (rows ++ [decode13 w.mask])

private def witnessTestBool {k : Nat} (rows : List (List Bool)) (w : Witness k) : Bool :=
  let target := representativeRows (k+1) w.target
  decide (w.target < (representatives (k+1)).length) &&
  (target.length == k+1) &&
  (sortSignature w.order == List.range (k+1)) &&
  (colSigBool (reorderList w.order (rows ++ [decode13 w.mask]) []) == colSigBool target)

private def transitionTest (k idx : Nat) : Bool :=
  let rows := representativeRows k idx
  let ws := witnessAt k idx
  let keys := ws.map (witnessKey rows)
  (rows.length == k) &&
  ws.all (witnessTestBool rows) &&
  (candidatePool rows).all (fun cand =>
    !extensionTestBool rows cand || keys.contains (colSigBool (rows ++ [cand])))

-- Each check reduces the complete candidate list for one parent.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_2_0 : transitionTest 2 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_3_0 : transitionTest 3 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_3_1 : transitionTest 3 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_3_2 : transitionTest 3 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_0 : transitionTest 4 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_1 : transitionTest 4 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_2 : transitionTest 4 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_3 : transitionTest 4 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_4 : transitionTest 4 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_5 : transitionTest 4 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_4_6 : transitionTest 4 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_0 : transitionTest 5 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_1 : transitionTest 5 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_2 : transitionTest 5 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_3 : transitionTest 5 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_4 : transitionTest 5 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_5 : transitionTest 5 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_6 : transitionTest 5 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_7 : transitionTest 5 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_8 : transitionTest 5 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_9 : transitionTest 5 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_10 : transitionTest 5 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_11 : transitionTest 5 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_12 : transitionTest 5 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_5_13 : transitionTest 5 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_0 : transitionTest 6 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_1 : transitionTest 6 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_2 : transitionTest 6 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_3 : transitionTest 6 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_4 : transitionTest 6 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_5 : transitionTest 6 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_6 : transitionTest 6 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_7 : transitionTest 6 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_8 : transitionTest 6 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_9 : transitionTest 6 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_10 : transitionTest 6 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_11 : transitionTest 6 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_12 : transitionTest 6 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_13 : transitionTest 6 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_14 : transitionTest 6 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_15 : transitionTest 6 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_16 : transitionTest 6 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_17 : transitionTest 6 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_18 : transitionTest 6 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem transition_6_19 : transitionTest 6 19 = true := by decide +kernel

private theorem transition_level_2 (idx : Fin 1) : transitionTest 2 idx.val = true := by
  fin_cases idx
  · exact transition_2_0

private theorem transition_level_3 (idx : Fin 3) : transitionTest 3 idx.val = true := by
  fin_cases idx
  · exact transition_3_0
  · exact transition_3_1
  · exact transition_3_2

private theorem transition_level_4 (idx : Fin 7) : transitionTest 4 idx.val = true := by
  fin_cases idx
  · exact transition_4_0
  · exact transition_4_1
  · exact transition_4_2
  · exact transition_4_3
  · exact transition_4_4
  · exact transition_4_5
  · exact transition_4_6

private theorem transition_level_5 (idx : Fin 14) : transitionTest 5 idx.val = true := by
  fin_cases idx
  · exact transition_5_0
  · exact transition_5_1
  · exact transition_5_2
  · exact transition_5_3
  · exact transition_5_4
  · exact transition_5_5
  · exact transition_5_6
  · exact transition_5_7
  · exact transition_5_8
  · exact transition_5_9
  · exact transition_5_10
  · exact transition_5_11
  · exact transition_5_12
  · exact transition_5_13

private theorem transition_level_6 (idx : Fin 20) : transitionTest 6 idx.val = true := by
  fin_cases idx
  · exact transition_6_0
  · exact transition_6_1
  · exact transition_6_2
  · exact transition_6_3
  · exact transition_6_4
  · exact transition_6_5
  · exact transition_6_6
  · exact transition_6_7
  · exact transition_6_8
  · exact transition_6_9
  · exact transition_6_10
  · exact transition_6_11
  · exact transition_6_12
  · exact transition_6_13
  · exact transition_6_14
  · exact transition_6_15
  · exact transition_6_16
  · exact transition_6_17
  · exact transition_6_18
  · exact transition_6_19

private theorem transitions_checked (k : Nat) (hk : 2 ≤ k) (hk' : k ≤ 6)
    {idx : Nat} (hi : idx < (representatives k).length) : transitionTest k idx = true := by
  interval_cases k
  · exact transition_level_2 ⟨idx,hi⟩
  · exact transition_level_3 ⟨idx,hi⟩
  · exact transition_level_4 ⟨idx,hi⟩
  · exact transition_level_5 ⟨idx,hi⟩
  · exact transition_level_6 ⟨idx,hi⟩

private theorem decodeLE_eq_ofFn (n m : Nat) :
    decodeLE n m = List.ofFn (fun i : Fin n => m.testBit i.val) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [decodeLE,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.testBit_zero,Fin.val_succ,Nat.testBit_add_one]

private theorem decode13_eq (m : Nat) :
    decode13 m = List.ofFn (fun i : Fin 13 => m.testBit i.val) :=
  decodeLE_eq_ofFn 13 m

private def matrixRows {k : Nat} (M : Fin k → Fin 13 → Bool) : List (List Bool) :=
  List.ofFn (fun j => List.ofFn (M j))

private theorem zipWith_ofFn {α β γ : Type} {n : Nat} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.zipWith_cons_cons,ih]

private theorem columnCodes_rows {k : Nat} (M : Fin k → Fin 13 → Bool) :
    columnCodes (matrixRows M) = List.ofFn (fun i : Fin 13 => lowRowMask (fun j => M j i)) := by
  induction k with
  | zero => simp only [matrixRows,List.ofFn_zero,columnCodes,lowRowMask,encodeBits,List.ofFn_const]
  | succ k ih =>
    rw [matrixRows,List.ofFn_succ]
    change List.zipWith _ _ (columnCodes (matrixRows (fun j : Fin k => M j.succ))) = _
    rw [ih,zipWith_ofFn]
    congr 1
    funext i
    rw [show lowRowMask (fun j => M j i) =
      2 * lowRowMask (fun j : Fin k => M j.succ i) + (if M 0 i then 1 else 0) by
        rw [lowRowMask,List.ofFn_succ,encodeBits]
        rfl]

private theorem colSigBool_matrixRows {k : Nat} (M : Fin k → Fin 13 → Bool) :
    colSigBool (matrixRows M) = columnSignature M := by
  rw [colSigBool,columnCodes_rows,columnSignature]

private theorem representativeRows_eq {k idx : Nat} (hlen : (representativeRows k idx).length = k) :
    representativeRows k idx = matrixRows (maskMatrix (representative k idx)) := by
  let raw := (representatives k)[idx]?.getD []
  have hr : raw.length = k := by simpa only [representativeRows,List.length_map] using hlen
  calc
    representativeRows k idx = (List.ofFn (fun j : Fin k => raw[j.val]?.getD 0)).map decode13 := by
      rw [ofFn_getD_list raw hr 0]
      rfl
    _ = _ := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      exact decode13_eq _

private theorem matrixRows_extend {k : Nat} (p : Fin k → Nat) (m : Nat) :
    matrixRows (maskMatrix (extendMasks p m)) = matrixRows (maskMatrix p) ++ [decode13 m] := by
  have hprefix (j : Fin k) : maskMatrix (extendMasks p m) j.castSucc = maskMatrix p j := by
    funext i
    simp only [maskMatrix,extendMasks_castSucc]
  have hlast : List.ofFn (maskMatrix (extendMasks p m) (Fin.last k)) = decode13 m := by
    rw [decode13_eq]
    apply congrArg List.ofFn
    funext i
    simp only [maskMatrix,extendMasks_last]
  unfold matrixRows
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append,hprefix,hlast]

private theorem upperTriples_of_valid (cand : List Bool) (rows : List (List Bool))
    (h : ∀ (i j : Nat) (hi : i < rows.length) (hj : j < rows.length),
      i < j → tripleHitBool cand rows[i] rows[j] = true) :
    upperTriples cand rows = true := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [upperTriples,Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      exact h 0 (i+1) (by simp) (by simpa using Nat.succ_lt_succ hi) (by omega)
    · apply ih
      intro i j hi hj hij
      exact h (i+1) (j+1) (by simpa using Nat.succ_lt_succ hi)
        (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)

private theorem extensionTestBool_of_valid (cand : List Bool) (rows : List (List Bool))
    (hlen : 2 ≤ rows.length)
    (hd : ∀ (i : Nat) (hi : i < rows.length), 2 ≤ i → dotBool cand rows[i] = 3)
    (ht : ∀ (i j : Nat) (hi : i < rows.length) (hj : j < rows.length),
      i < j → tripleHitBool cand rows[i] rows[j] = true) :
    extensionTestBool rows cand = true := by
  cases rows with
  | nil => simp at hlen
  | cons first tail =>
    cases tail with
    | nil => simp at hlen
    | cons second rest =>
      simp only [extensionTestBool,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
      refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
      · intro r hr
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
        exact hd (i+2) (by simpa using Nat.succ_lt_succ (Nat.succ_lt_succ hi)) (by omega)
      · intro r hr
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
        exact ht 0 (i+2) (by simp) (by simpa using Nat.succ_lt_succ (Nat.succ_lt_succ hi)) (by omega)
      · intro r hr
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
        exact ht 1 (i+2) (by simp) (by simpa using Nat.succ_lt_succ (Nat.succ_lt_succ hi)) (by omega)
      · apply upperTriples_of_valid
        intro i j hi hj hij
        exact ht (i+2) (j+2) (by simpa using Nat.succ_lt_succ (Nat.succ_lt_succ hi))
          (by simpa using Nat.succ_lt_succ (Nat.succ_lt_succ hj)) (by omega)

private theorem transition_parent_length {k idx : Nat} (hc : transitionTest k idx = true) :
    (representativeRows k idx).length = k := by
  simp only [transitionTest,Bool.and_eq_true,beq_iff_eq] at hc
  exact hc.1.1

private theorem transition_complete {k idx : Nat} (hc : transitionTest k idx = true)
    {m : Nat} (hm : decode13 m ∈ candidateRows)
    (hv : extensionTestBool (representativeRows k idx) (decode13 m) = true) :
    ∃ (newIdx : Nat) (_ : newIdx < (representatives (k+1)).length)
      (ρ : Equiv.Perm (Fin (k+1))) (σ : Equiv.Perm (Fin 13)),
      ∀ j i, maskMatrix (extendMasks (representative k idx) m) (ρ j) (σ i) =
        maskMatrix (representative (k+1) newIdx) j i := by
  let rows := representativeRows k idx
  let p := representative k idx
  let ws := witnessAt k idx
  have hlen := transition_parent_length hc
  have hExt (a : Nat) : rows ++ [decode13 a] = matrixRows (maskMatrix (extendMasks p a)) := by
    rw [matrixRows_extend,← representativeRows_eq hlen]
  simp only [transitionTest,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨_,hAll⟩,hCover⟩ := hc
  have hp := candidatePool_complete (representativeRows k idx) (decode13 m) hm hv
  have hs := List.all_eq_true.mp hCover (decode13 m) hp
  simp only [hv,Bool.not_true,Bool.false_or,List.contains_iff_mem] at hs
  obtain ⟨w,hw,hwkey⟩ := List.mem_map.mp hs
  have hkey : columnSignature (maskMatrix (extendMasks p w.mask)) =
      columnSignature (maskMatrix (extendMasks p m)) := by
    change colSigBool (rows ++ [decode13 w.mask]) = colSigBool (rows ++ [decode13 m]) at hwkey
    rwa [hExt w.mask,hExt m,colSigBool_matrixRows,colSigBool_matrixRows] at hwkey
  obtain ⟨τ,hτ⟩ := column_signature_perm hkey.symm
  have hwTest := List.all_eq_true.mp hAll w hw
  simp only [witnessTestBool,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hwTest
  obtain ⟨⟨⟨hi,hl⟩,ho⟩,hwSig⟩ := hwTest
  have hperm : w.order.Perm (List.range (k+1)) := (sortSignature_perm w.order).symm.trans
    (by rw [ho])
  obtain ⟨ρ,hρ⟩ := reorderList_ofFn
    (fun j => List.ofFn (maskMatrix (extendMasks p w.mask) j)) [] w.order hperm
  have hsig : columnSignature (fun j => maskMatrix (extendMasks p w.mask) (ρ j)) =
      columnSignature (maskMatrix (representative (k+1) w.target)) := by
    change colSigBool (reorderList w.order (rows ++ [decode13 w.mask]) []) = _ at hwSig
    rw [hExt w.mask,show reorderList w.order (matrixRows (maskMatrix (extendMasks p w.mask))) [] =
      matrixRows (fun j => maskMatrix (extendMasks p w.mask) (ρ j)) from hρ,
      representativeRows_eq hl,colSigBool_matrixRows,colSigBool_matrixRows] at hwSig
    exact hwSig
  obtain ⟨σ,hσ⟩ := column_signature_perm hsig
  exact ⟨w.target,hi,ρ,σ.trans τ,fun j i => (hτ (ρ j) (σ i)).trans (hσ j i)⟩

end Cover54

namespace Cover54

open Finset CorankSixTables
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

private structure GoodLowMatrix {k : Nat} (M : Fin k → Fin 13 → Bool) : Prop where
  weight : ∀ j, lowRowWeight (M j) = 6
  pair : ∀ a b, a ≠ b → lowRowWeight (fun i => M a i && M b i) = 3
  triple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∃ i, M a i = true ∧ M b i = true ∧ M c i = true

private theorem pair_signature_counts (M : Fin 2 → Fin 13 → Bool)
    (h₀ : lowRowWeight (M 0) = 6) (h₁ : lowRowWeight (M 1) = 6)
    (hp : lowRowWeight (fun i => M 0 i && M 1 i) = 3) (v : Nat) :
    Fintype.card {i : Fin 13 // lowRowMask (fun j => M j i) = v} =
      if v = 0 then 4 else if v ≤ 3 then 3 else 0 := by
  let A := (univ : Finset (Fin 13)).filter (fun i => M 0 i = true)
  let C := (univ : Finset (Fin 13)).filter (fun i => M 1 i = true)
  let F (v : Nat) := (univ : Finset (Fin 13)).filter (fun i => lowRowMask (fun j => M j i) = v)
  have hb (i : Fin 13) : lowRowMask (fun j => M j i) = encodeBits [M 0 i, M 1 i] := by
    unfold lowRowMask
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  have hA : A.card = 6 := h₀
  have hC : C.card = 6 := h₁
  have hAC : (A ∩ C).card = 3 := by
    have hh : A ∩ C = univ.filter (fun i => (M 0 i && M 1 i) = true) := by
      ext i
      simp [A,C]
    rw [hh]
    exact hp
  have hUnion := card_union_add_card_inter A C
  rw [hAC,hA,hC] at hUnion
  have hUnion' : (A ∪ C).card = 9 := Nat.add_right_cancel hUnion
  have high (i : Fin 13) : lowRowMask (fun j => M j i) < 4 := by
    rw [hb]
    exact encodeBits_lt _
  rw [Fintype.card_subtype]
  change (F v).card = _
  by_cases hv : v < 4
  · interval_cases v
    · have hF : F 0 = univ \ (A ∪ C) := by
        ext i
        cases ha : M 0 i <;> cases hc : M 1 i <;> simp [F,hb,A,C,encodeBits,ha,hc]
      rw [hF,card_sdiff (subset_univ _),card_univ,Fintype.card_fin,hUnion']
      decide
    · have hF : F 1 = A \ (A ∩ C) := by
        ext i
        cases ha : M 0 i <;> cases hc : M 1 i <;> simp [F,hb,A,C,encodeBits,ha,hc]
      rw [hF,card_sdiff inter_subset_left,hA,hAC]
      decide
    · have hF : F 2 = C \ (A ∩ C) := by
        ext i
        cases ha : M 0 i <;> cases hc : M 1 i <;> simp [F,hb,A,C,encodeBits,ha,hc]
      rw [hF,card_sdiff inter_subset_right,hC,hAC]
      decide
    · have hF : F 3 = A ∩ C := by
        ext i
        cases ha : M 0 i <;> cases hc : M 1 i <;> simp [F,hb,A,C,encodeBits,ha,hc]
      rw [hF,hAC]
      decide
  · have hF : F v = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      exact hv ((mem_filter.mp hi).2 ▸ high i)
    have hv₀ : v ≠ 0 := fun he => hv (he.symm ▸ (by decide : (0 : Nat) < 4))
    have hv₃ : ¬v ≤ 3 := fun he => hv (Nat.lt_succ_of_le he)
    simp [hF,hv₀,hv₃]

/-- A pair of degree-six rows meeting in three columns can be sent to masks 63 and 455. -/
theorem normalize_low_pair (M : Fin 2 → Fin 13 → Bool)
    (h₀ : lowRowWeight (M 0) = 6) (h₁ : lowRowWeight (M 1) = 6)
    (hp : lowRowWeight (fun i => M 0 i && M 1 i) = 3) :
    ∃ σ : Equiv.Perm (Fin 13), ∀ j i,
      M j (σ i) = (if j = 0 then (63 : Nat) else 455).testBit i.val := by
  let N : Fin 2 → Fin 13 → Bool := fun j i => (if j = 0 then (63 : Nat) else 455).testBit i.val
  apply columns_matched_by_fibres M N
  have hn₀ : lowRowWeight (N 0) = 6 := by decide
  have hn₁ : lowRowWeight (N 1) = 6 := by decide
  have hnp : lowRowWeight (fun i => N 0 i && N 1 i) = 3 := by decide
  intro v
  rw [pair_signature_counts M h₀ h₁ hp,pair_signature_counts N hn₀ hn₁ hnp]

private theorem weight_permute (f : Fin 13 → Bool) (σ : Equiv.Perm (Fin 13)) :
    lowRowWeight (fun i => f (σ i)) = lowRowWeight f := by
  unfold lowRowWeight
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  let e : {i // f (σ i) = true} ≃ {i // f i = true} :=
    { toFun := fun i => ⟨σ i.val,i.property⟩
      invFun := fun i => ⟨σ.symm i.val, by rw [σ.apply_symm_apply]; exact i.property⟩
      left_inv := fun i => Subtype.ext (σ.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (σ.apply_symm_apply i.val) }
  exact Fintype.card_congr e

private theorem GoodLowMatrix.permute {k : Nat} {M : Fin k → Fin 13 → Bool}
    (h : GoodLowMatrix M) (ρ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin 13)) :
    GoodLowMatrix (fun j i => M (ρ j) (σ i)) := by
  refine ⟨fun j => (weight_permute (M (ρ j)) σ).trans (h.weight (ρ j)), ?_, ?_⟩
  · intro a b hab
    exact (weight_permute (fun i => M (ρ a) i && M (ρ b) i) σ).trans
      (h.pair _ _ (ρ.injective.ne hab))
  · intro a b c hab hac hbc
    obtain ⟨i,hi⟩ := h.triple _ _ _ (ρ.injective.ne hab) (ρ.injective.ne hac) (ρ.injective.ne hbc)
    exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩

private theorem GoodLowMatrix.prefix {k : Nat} {M : Fin (k+1) → Fin 13 → Bool}
    (h : GoodLowMatrix M) : GoodLowMatrix (fun j : Fin k => M j.castSucc) where
  weight j := h.weight j.castSucc
  pair a b hab := h.pair a.castSucc b.castSucc (fun he => hab (Fin.castSucc_inj.mp he))
  triple a b c hab hac hbc := h.triple a.castSucc b.castSucc c.castSucc
    (fun he => hab (Fin.castSucc_inj.mp he)) (fun he => hac (Fin.castSucc_inj.mp he))
    (fun he => hbc (Fin.castSucc_inj.mp he))

private def extendPermutation {k : Nat} (ρ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) where
  toFun := Fin.lastCases (Fin.last k) (fun i => (ρ i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i => (ρ.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem extendPermutation_castSucc {k : Nat} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    extendPermutation ρ i.castSucc = (ρ i).castSucc := by
  simp [extendPermutation]

private theorem valid_extension_of_matrix {k idx m : Nat} (hk : 2 ≤ k)
    (hlen : (representativeRows k idx).length = k)
    (h : GoodLowMatrix (maskMatrix (extendMasks (representative k idx) m))) :
    extensionTestBool (representativeRows k idx) (decode13 m) = true := by
  rw [representativeRows_eq hlen]
  apply extensionTestBool_of_valid
  · simpa [matrixRows] using hk
  · intro i hi _
    let a : Fin k := ⟨i, by simpa [matrixRows] using hi⟩
    have ha : (matrixRows (maskMatrix (representative k idx)))[i] =
        List.ofFn (maskMatrix (representative k idx) a) := by simp [matrixRows,a]
    rw [ha,decode13_eq,dotBool_ofFn]
    simpa only [maskMatrix,extendMasks_last,extendMasks_castSucc,lowRowWeight] using
      h.pair (Fin.last k) a.castSucc (Fin.castSucc_ne_last a).symm
  · intro i j hi hj hij
    let a : Fin k := ⟨i, by simpa [matrixRows] using hi⟩
    let b : Fin k := ⟨j, by simpa [matrixRows] using hj⟩
    have ha : (matrixRows (maskMatrix (representative k idx)))[i] =
        List.ofFn (maskMatrix (representative k idx) a) := by simp [matrixRows,a]
    have hb : (matrixRows (maskMatrix (representative k idx)))[j] =
        List.ofFn (maskMatrix (representative k idx) b) := by simp [matrixRows,b]
    have hab : a.castSucc ≠ b.castSucc := fun e => (ne_of_lt hij) (congrArg Fin.val e)
    rw [ha,hb,decode13_eq,tripleHitBool_ofFn]
    simpa only [maskMatrix,extendMasks_last,extendMasks_castSucc] using
      h.triple (Fin.last k) a.castSucc b.castSucc
        (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm hab

private theorem matrix_candidate {k : Nat} {M : Fin k → Fin 13 → Bool}
    (h : GoodLowMatrix M) {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₀ : ∀ i, M a i = (63 : Nat).testBit i.val) (h₁ : ∀ i, M b i = (455 : Nat).testBit i.val) :
    List.ofFn (M c) ∈ candidateRows := by
  apply candidateRows_complete (M c) (h.weight c)
  · simpa only [h₀] using h.pair a c hac
  · simpa only [h₁] using h.pair b c hbc
  obtain ⟨i,ha,hb,hc⟩ := h.triple a b c hab hac hbc
  rw [h₀] at ha
  rw [h₁] at hb
  have hi : ((63 : Nat) &&& 455).testBit i.val = true := by
    simp only [Nat.testBit_and,ha,hb,Bool.true_and]
  exact ⟨i,hi,hc⟩

private theorem first_masks (k : Nat) (h₂ : 2 ≤ k) (h₇ : k ≤ 7) (idx : Nat)
    (hi : idx < (representatives k).length) :
    representative k idx ⟨0,by omega⟩ = 63 ∧ representative k idx ⟨1,by omega⟩ = 455 := by
  interval_cases k
  · exact (by decide : ∀ q : Fin 1, representative 2 q.val 0 = 63 ∧ representative 2 q.val 1 = 455) ⟨idx,hi⟩
  · exact (by decide : ∀ q : Fin 3, representative 3 q.val 0 = 63 ∧ representative 3 q.val 1 = 455) ⟨idx,hi⟩
  · exact (by decide : ∀ q : Fin 7, representative 4 q.val 0 = 63 ∧ representative 4 q.val 1 = 455) ⟨idx,hi⟩
  · exact (by decide : ∀ q : Fin 14, representative 5 q.val 0 = 63 ∧ representative 5 q.val 1 = 455) ⟨idx,hi⟩
  · exact (by decide : ∀ q : Fin 20, representative 6 q.val 0 = 63 ∧ representative 6 q.val 1 = 455) ⟨idx,hi⟩
  · exact (by decide : ∀ q : Fin 22, representative 7 q.val 0 = 63 ∧ representative 7 q.val 1 = 455) ⟨idx,hi⟩

private theorem classify_low_matrix (k : Nat) (hk : 2 ≤ k) (h₇ : k ≤ 7)
    (M : Fin k → Fin 13 → Bool) (h : GoodLowMatrix M) :
    ∃ (idx : Nat) (_ : idx < (representatives k).length)
      (ρ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin 13)),
      ∀ j i, M (ρ j) (σ i) = maskMatrix (representative k idx) j i := by
  induction k with
  | zero => cases hk
  | succ k ih =>
    by_cases h₂ : 2 ≤ k
    · have h₆ : k ≤ 6 := by omega
      obtain ⟨idx,hi,ρ,σ,hold⟩ := ih h₂ (Nat.le_trans h₆ (by decide)) _ h.prefix
      let p := representative k idx
      let Q : Fin (k+1) → Fin 13 → Bool := fun j i => M (extendPermutation ρ j) (σ i)
      have hQ : GoodLowMatrix Q := h.permute (extendPermutation ρ) σ
      let m := lowRowMask (Q (Fin.last k))
      have he : Q = maskMatrix (extendMasks p m) := by
        funext j i
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [maskMatrix,m,lowRowMask_testBit]
        · change M (extendPermutation ρ j.castSucc) (σ i) = _
          rw [extendPermutation_castSucc]
          simpa [maskMatrix,p] using hold j i
      obtain ⟨hmask₀,hmask₁⟩ := first_masks k h₂ (Nat.le_trans h₆ (by decide)) idx hi
      let a : Fin k := ⟨0,by omega⟩
      let b : Fin k := ⟨1,by omega⟩
      have hab : a.castSucc ≠ b.castSucc := by
        intro h'
        have hf := congrArg Fin.val h'
        cases hf
      have hc₀ (i : Fin 13) : Q a.castSucc i = (63 : Nat).testBit i.val := by
        rw [he]
        simp only [maskMatrix,extendMasks_castSucc,p]
        rw [show representative k idx a = 63 from hmask₀]
      have hc₁ (i : Fin 13) : Q b.castSucc i = (455 : Nat).testBit i.val := by
        rw [he]
        simp only [maskMatrix,extendMasks_castSucc,p]
        rw [show representative k idx b = 455 from hmask₁]
      have hm : decode13 m ∈ candidateRows := by
        rw [decode13_eq]
        simpa only [m,lowRowMask_testBit] using matrix_candidate hQ hab
          (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _) hc₀ hc₁
      have hc := transitions_checked k h₂ h₆ hi
      have ht := valid_extension_of_matrix h₂ (transition_parent_length hc) (he ▸ hQ)
      obtain ⟨next,hn,ρ',σ',hnext⟩ := transition_complete hc hm ht
      exact ⟨next,hn,ρ'.trans (extendPermutation ρ),σ'.trans σ,fun j i =>
        (congrFun (congrFun he (ρ' j)) (σ' i)).trans (hnext j i)⟩
    · have hk' : k = 1 := by omega
      subst k
      obtain ⟨σ,hσ⟩ := normalize_low_pair M (h.weight 0) (h.weight 1) (h.pair 0 1 (by decide))
      refine ⟨0,by decide,Equiv.refl _,σ,fun j i => (hσ j i).trans ?_⟩
      fin_cases j <;> rfl

/-- Every low-support matrix in the corank-six branch is equivalent to one of the 22 representatives. -/
theorem corank_six_low_classified {B : Blocks} (d : CorankSixData B) :
    ∃ (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13)),
      ∀ (j : Fin 7) (i : Fin 13),
        ((d.L (ρ j)).val ∈ B (σ i)) ↔ (((reps7 idx j) >>> i.val) &&& 1 = 1) := by
  let M (j : Fin 7) (i : Fin 13) : Bool := decide ((d.L j).val ∈ B i)
  have hM : GoodLowMatrix M := by
    refine ⟨?_,?_,?_⟩
    · intro j
      simpa only [lowRowWeight,M,decide_eq_true_eq,indexedDegree] using d.low_degree j
    · intro a b hab
      simpa [lowRowWeight,M,indexedSubsetDegree,insert_subset_iff,singleton_subset_iff]
        using d.low_pair a b hab
    · intro a b c hab hac hbc
      simpa only [M,decide_eq_true_eq] using d.low_triple a b c hab hac hbc
  obtain ⟨idx,hi,ρ,σ,he⟩ := classify_low_matrix 7 (by decide) (by decide) M hM
  refine ⟨⟨idx,hi⟩,ρ,σ,fun j i => ?_⟩
  have hb : M (ρ j) (σ i) = true ↔ (d.L (ρ j)).val ∈ B (σ i) :=
    Iff.intro of_decide_eq_true decide_eq_true
  rw [← hb,he]
  change (reps7 ⟨idx,hi⟩ j).testBit i.val = true ↔ _
  rw [Nat.and_one_is_mod,Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,add_zero]

end Cover54
