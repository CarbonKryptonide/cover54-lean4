import Cover54Corank2
import Cover54Corank6Classify

/-!
# Corank six

The two normalized low rows give a direct quadrant generation of the possible
regular rows. A column capacity bound eliminates nineteen low matrices. In the
other three, the two columns missed by every low row give incompatible fibre
sizes and pair multiplicities.
-/

namespace Cover54

open Finset CoveringDesigns CoveringDesigns.BoundaryIncidence CoveringDesigns.AffineCapacity

private def rowBit (r : List Bool) (c : Nat) : Bool := r[c]?.getD false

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

private def highRowsFor (a : Nat) : List (List Bool) :=
  (quadrantBits3 a).flatMap fun q₀ =>
    (quadrantBits3 (3-a)).flatMap fun q₁ =>
      (quadrantBits3 (3-a)).flatMap fun q₂ =>
        (quadrantBits4 (1+a)).map fun q₃ => q₀ ++ q₁ ++ q₂ ++ q₃

private def candHighRows : List (List Bool) := [1,2,3].flatMap highRowsFor

private def dotBool : List Bool → List Bool → Nat
  | true :: as, true :: bs => 1 + dotBool as bs
  | _ :: as, _ :: bs => dotBool as bs
  | _, _ => 0

private def tripleHitBool : List Bool → List Bool → List Bool → Bool
  | true :: _, true :: _, true :: _ => true
  | _ :: as, _ :: bs, _ :: cs => tripleHitBool as bs cs
  | _, _, _ => false

private def decodeLE : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, m => decide (m % 2 = 1) :: decodeLE n (m / 2)

private def decode13 (m : Nat) : List Bool := decodeLE 13 m

private def decodedLows (idx : Nat) : List (List Bool) :=
  ((CorankSixTables.representatives 7)[idx]?.getD []).map decode13

private def lowCount (idx c : Nat) : Nat :=
  (decodedLows idx).countP (fun r => rowBit r c)

private def upperTriples (cand : List Bool) : List (List Bool) → Bool
  | [] => true
  | row :: rows => rows.all (tripleHitBool cand row) && upperTriples cand rows

private def validHighs (idx : Nat) : List (List Bool) :=
  let rows := decodedLows idx
  candHighRows.filter fun cand =>
    (rows.drop 2).all (fun row => dotBool cand row == 3) && upperTriples cand rows

set_option maxRecDepth 4000 in
private theorem candHighRows_length : candHighRows.length = 271 := by decide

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

private theorem quadrant_three_mem : ∀ x y z : Bool,
    [x,y,z] ∈ quadrantBits3 ([x,y,z].countP id) := by decide

private theorem quadrant_four_mem : ∀ x y z w : Bool,
    [x,y,z,w] ∈ quadrantBits4 ([x,y,z,w].countP id) := by decide

private theorem lowRowWeight_eq_count (f : Fin 13 → Bool) :
    lowRowWeight f = (List.ofFn f).countP id := by
  rw [lowRowWeight, weight_eq_length_filter, List.ofFn_eq_map, List.countP_map,
    List.countP_eq_length_filter]
  rfl

private theorem high_quadrant_weights (a b c d : Nat)
    (hw : a+b+c+d=7) (h0 : a+b=3) (h1 : a+c=3) (hpos : 0<a) :
    a ∈ [1,2,3] ∧ b=3-a ∧ c=3-a ∧ d=1+a := by
  have ha : a=1 ∨ a=2 ∨ a=3 := by omega
  exact ⟨by simpa using ha, by omega, by omega, by omega⟩

private theorem highRows_complete (f : Fin 13 → Bool)
    (hw : lowRowWeight f = 7)
    (h0 : lowRowWeight (fun i => (63 : Nat).testBit i.val && f i) = 3)
    (h1 : lowRowWeight (fun i => (455 : Nat).testBit i.val && f i) = 3)
    (htr : ∃ i : Fin 13, (7 : Nat).testBit i.val = true ∧ f i = true) :
    List.ofFn f ∈ candHighRows := by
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
  have htot : a+q₁.countP id+q₂.countP id+q₃.countP id=7 := by
    simpa only [a,Nat.add_assoc] using hw
  obtain ⟨ha,hb,hc,hd⟩ := high_quadrant_weights a _ _ _ htot h0' h1' hpos
  rw [hf]
  refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
  unfold highRowsFor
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

private theorem highTripleHitBool_ofFn {n : Nat} (a b c : Fin n → Bool) :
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


private theorem rowBit_ofFn (f : Fin 13 → Bool) (c : Fin 13) :
    rowBit (List.ofFn f) c.val = f c := by
  rw [rowBit,List.getElem?_ofFn,dif_pos c.isLt,Option.getD_some]

private theorem reps7_first_two (idx : Fin 22) :
    reps7 idx 0 = 63 ∧ reps7 idx 1 = 455 := by
  exact (by decide : ∀ q : Fin 22, reps7 q 0 = 63 ∧ reps7 q 1 = 455) idx

private theorem rawLows_length (idx : Fin 22) :
    ((CorankSixTables.representatives 7)[idx.val]?.getD []).length = 7 := by
  exact (by decide : ∀ q : Fin 22, ((CorankSixTables.representatives 7)[q.val]?.getD []).length = 7) idx

private theorem decodedLows_eq (idx : Fin 22) :
    decodedLows idx.val = List.ofFn (fun j : Fin 7 =>
      List.ofFn (fun i : Fin 13 => (reps7 idx j).testBit i.val)) := by
  let raw := (CorankSixTables.representatives 7)[idx.val]?.getD []
  have hg : (List.ofFn (fun j : Fin 7 => raw[j.val]?.getD 0)) = raw := by
    generalize hr : raw = r at *
    have h : r.length = 7 := hr ▸ rawLows_length idx
    rw [← h]
    simp [List.getElem?_eq_getElem]
  calc
    decodedLows idx.val = (List.ofFn (fun j : Fin 7 => raw[j.val]?.getD 0)).map decode13 := by
      rw [hg]
      rfl
    _ = _ := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      exact decode13_eq _

private theorem column_testBit_iff (n i : Nat) :
    n.testBit i = true ↔ (n >>> i) &&& 1 = 1 := by
  rw [Nat.and_one_is_mod,Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,add_zero]

private theorem lowCount_eq (idx : Fin 22) (c : Fin 13) :
    lowCount idx.val c.val =
      ((univ : Finset (Fin 7)).filter (fun j => ((reps7 idx j >>> c.val) &&& 1) = 1)).card := by
  rw [lowCount,decodedLows_eq,List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter]
  simp only [Function.comp_def,rowBit_ofFn]
  rw [← weight_eq_length_filter]
  simp only [column_testBit_iff]

private theorem upperTriples_ofFn {n : Nat} (cand : List Bool) (rows : Fin n → List Bool)
    (h : ∀ a b, a ≠ b → tripleHitBool cand (rows a) (rows b) = true) :
    upperTriples cand (List.ofFn rows) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,upperTriples,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact h 0 j.succ (Fin.succ_ne_zero j).symm
    · apply ih
      intro a b hab
      exact h a.succ b.succ (fun he => hab (Fin.succ_inj.mp he))

private theorem regular_row_mem_validHighs {B : Blocks}
    (d : CorankSixData B) (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13))
    (hclass : ∀ (j : Fin 7) (i : Fin 13), ((d.L (ρ j)).val ∈ B (σ i)) ↔
      ((reps7 idx j >>> i.val) &&& 1) = 1)
    {x : Pt} (hx : x ∈ regular B) :
    List.ofFn (fun i : Fin 13 => decide (x ∈ B (σ i))) ∈ validHighs idx.val := by
  let f (i : Fin 13) : Bool := decide (x ∈ B (σ i))
  let L (j : Fin 7) (i : Fin 13) : Bool := (reps7 idx j).testBit i.val
  have hbit (j : Fin 7) (i : Fin 13) : L j i = true ↔ (d.L (ρ j)).val ∈ B (σ i) :=
    (column_testBit_iff _ _).trans (hclass j i).symm
  obtain ⟨hdeg,hpair,htri⟩ := d.regular_incidence x hx
  have hw : lowRowWeight f = 7 := by
    change lowRowWeight (fun i : Fin 13 => (fun j => decide (x ∈ B j)) (σ i)) = 7
    rw [weight_permute (fun j => decide (x ∈ B j)) σ]
    simpa only [lowRowWeight,decide_eq_true_eq,indexedDegree] using hdeg
  have hdot (j : Fin 7) : lowRowWeight (fun i => L j i && f i) = 3 := by
    have he : (fun i => L j i && f i) =
        (fun i => decide (((d.L (ρ j)).val ∈ B i) ∧ x ∈ B i)) ∘ σ := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Function.comp_apply,decide_eq_true_eq,hbit,f]
    rw [he]
    change lowRowWeight (fun i : Fin 13 => (fun j' => decide (((d.L (ρ j)).val ∈ B j') ∧ x ∈ B j')) (σ i)) = 3
    rw [weight_permute (fun j' => decide (((d.L (ρ j)).val ∈ B j') ∧ x ∈ B j')) σ]
    simpa only [lowRowWeight,decide_eq_true_eq,indexedSubsetDegree,insert_subset_iff,
      singleton_subset_iff] using hpair (ρ j)
  have htrip (a b : Fin 7) (hab : a ≠ b) : ∃ i, f i = true ∧ L a i = true ∧ L b i = true := by
    obtain ⟨c,ha,hb,hc⟩ := htri (ρ a) (ρ b) (ρ.injective.ne hab)
    refine ⟨σ.symm c, ?_, (hbit _ _).mpr ?_, (hbit _ _).mpr ?_⟩
    · simpa only [f,Equiv.apply_symm_apply,decide_eq_true_eq] using hc
    · simpa only [Equiv.apply_symm_apply] using ha
    · simpa only [Equiv.apply_symm_apply] using hb
  obtain ⟨h0,h1⟩ := reps7_first_two idx
  have hcand : List.ofFn f ∈ candHighRows := by
    apply highRows_complete f hw
    · simpa only [L,h0] using hdot 0
    · simpa only [L,h1] using hdot 1
    obtain ⟨i,hf,hA,hB⟩ := htrip 0 1 (by decide)
    have h7 : ((63 : Nat) &&& 455).testBit i.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨by simpa only [L,h0] using hA, by simpa only [L,h1] using hB⟩
    exact ⟨i,h7,hf⟩
  change List.ofFn f ∈ validHighs idx.val
  rw [validHighs,decodedLows_eq]
  apply List.mem_filter.mpr
  refine ⟨hcand,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hr)
    simpa only [beq_iff_eq,dotBool_ofFn,lowRowWeight,Bool.and_comm] using hdot j
  · apply upperTriples_ofFn
    intro a b hab
    exact (highTripleHitBool_ofFn f (L a) (L b)).mpr (htrip a b hab)

private def singleColumnTest (idx c : Nat) : Bool :=
  let t := lowCount idx c
  let rows := validHighs idx
  decide (28 - 2 * t > 8 * rows.countP (fun u => rowBit u c)) ||
    decide (12 + 2 * t > 8 * rows.countP (fun u => !rowBit u c))

private def pairPattern (u : List Bool) (a b : Bool) : Bool :=
  (rowBit u 11 == a) && (rowBit u 12 == b)

private def high11 (idx : Nat) : List (List Bool) :=
  (validHighs idx).filter (fun u => pairPattern u true true)

private def high10 (idx : Nat) : List (List Bool) :=
  (validHighs idx).filter (fun u => pairPattern u true false)

private def partnerIn (A : List (List Bool)) (u : List Bool) : List Bool :=
  (A.find? (fun v => decide (dotBool u v < 3))).getD []

private def conflictPartner (idx : Nat) (u : List Bool) : List Bool :=
  partnerIn (high11 idx) u

private def rowsDistinct : List (List Bool) → Bool
  | [] => true
  | row :: rows => !rows.contains row && rowsDistinct rows

private def twoColumnTest (idx : Nat) : Bool :=
  let rows := validHighs idx
  let A := high11 idx
  let B := high10 idx
  [
    lowCount idx 11 == 0, lowCount idx 12 == 0, rows.length == 12,
    rows.all (fun u => !pairPattern u false false),
    A.length == 4, B.length == 4, rowsDistinct A,
    A.all (fun u => A.all (fun v => decide (u ≠ v → dotBool u v = 4))),
    B.all (fun u => A.contains (partnerIn A u) && decide (dotBool u (partnerIn A u) < 3)),
    B.all (fun u => B.all (fun v => decide (partnerIn A u = partnerIn A v → u = v)))
  ].all id

section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private theorem singleFailure1 : singleColumnTest 1 12 = true := by decide +kernel
private theorem singleFailure4 : singleColumnTest 4 12 = true := by decide +kernel
private theorem singleFailure5 : singleColumnTest 5 12 = true := by decide +kernel
private theorem singleFailure6 : singleColumnTest 6 12 = true := by decide +kernel
private theorem singleFailure7 : singleColumnTest 7 12 = true := by decide +kernel
private theorem singleFailure8 : singleColumnTest 8 12 = true := by decide +kernel
private theorem singleFailure9 : singleColumnTest 9 12 = true := by decide +kernel
private theorem singleFailure10 : singleColumnTest 10 12 = true := by decide +kernel
private theorem singleFailure11 : singleColumnTest 11 12 = true := by decide +kernel
private theorem singleFailure12 : singleColumnTest 12 12 = true := by decide +kernel
private theorem singleFailure13 : singleColumnTest 13 0 = true := by decide +kernel
private theorem singleFailure14 : singleColumnTest 14 0 = true := by decide +kernel
private theorem singleFailure15 : singleColumnTest 15 0 = true := by decide +kernel
private theorem singleFailure16 : singleColumnTest 16 0 = true := by decide +kernel
private theorem singleFailure17 : singleColumnTest 17 12 = true := by decide +kernel
private theorem singleFailure18 : singleColumnTest 18 12 = true := by decide +kernel
private theorem singleFailure19 : singleColumnTest 19 12 = true := by decide +kernel
private theorem singleFailure20 : singleColumnTest 20 0 = true := by decide +kernel
private theorem singleFailure21 : singleColumnTest 21 0 = true := by decide +kernel

private theorem twoColumnCheck0 : twoColumnTest 0 = true := by decide +kernel
private theorem twoColumnCheck2 : twoColumnTest 2 = true := by decide +kernel
private theorem twoColumnCheck3 : twoColumnTest 3 = true := by decide +kernel

end

private theorem single_column_test_sound (idx : Fin 22) (c : Fin 13)
    (h : singleColumnTest idx.val c.val = true) :
    (28 - 2 * lowCount idx.val c.val > 8 * (validHighs idx.val).countP (fun u => rowBit u c.val)) ∨
    (12 + 2 * lowCount idx.val c.val > 8 * (validHighs idx.val).countP (fun u => !rowBit u c.val)) := by
  simpa only [singleColumnTest,Bool.or_eq_true_iff,decide_eq_true_eq] using h

private theorem single_column_failure (idx : Fin 22) (h : idx ≠ 0 ∧ idx ≠ 2 ∧ idx ≠ 3) :
    ∃ c : Fin 13,
      (28 - 2 * lowCount idx.val c.val > 8 * (validHighs idx.val).countP (fun u => rowBit u c.val)) ∨
      (12 + 2 * lowCount idx.val c.val > 8 * (validHighs idx.val).countP (fun u => !rowBit u c.val)) := by
  fin_cases idx
  · exact (h.1 rfl).elim
  · exact ⟨12,single_column_test_sound _ _ singleFailure1⟩
  · exact (h.2.1 rfl).elim
  · exact (h.2.2 rfl).elim
  · exact ⟨12,single_column_test_sound _ _ singleFailure4⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure5⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure6⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure7⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure8⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure9⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure10⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure11⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure12⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure13⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure14⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure15⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure16⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure17⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure18⟩
  · exact ⟨12,single_column_test_sound _ _ singleFailure19⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure20⟩
  · exact ⟨0,single_column_test_sound _ _ singleFailure21⟩

private theorem rowsDistinct_sound (rows : List (List Bool)) (h : rowsDistinct rows = true) :
    rows.Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rows ih =>
    have ⟨hnot,hrows⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hrows⟩
    intro hmem
    have hc : rows.contains row = true := List.contains_iff_mem.mpr hmem
    change (!rows.contains row) = true at hnot
    rw [hc] at hnot
    cases hnot

private structure TwoColumnCertificate (idx : Fin 22) : Prop where
  low_zero : lowCount idx.val 11 = 0 ∧ lowCount idx.val 12 = 0
  valid_length : (validHighs idx.val).length = 12
  no00 : ∀ u ∈ validHighs idx.val, pairPattern u false false = false
  card11 : (high11 idx.val).toFinset.card = 4
  length10 : (high10 idx.val).length = 4
  dot11 : ∀ u ∈ high11 idx.val, ∀ v ∈ high11 idx.val, u ≠ v → dotBool u v = 4
  partner_mem : ∀ u ∈ high10 idx.val, conflictPartner idx.val u ∈ high11 idx.val
  partner_dot : ∀ u ∈ high10 idx.val, dotBool u (conflictPartner idx.val u) < 3
  partner_injective : ∀ u ∈ high10 idx.val, ∀ v ∈ high10 idx.val,
    conflictPartner idx.val u = conflictPartner idx.val v → u = v

private theorem twoColumnTest_sound (idx : Fin 22) (h : twoColumnTest idx.val = true) :
    TwoColumnCertificate idx := by
  simp only [twoColumnTest,List.all_cons,List.all_nil,id_eq,Bool.and_true,Bool.and_eq_true_iff,
    beq_iff_eq] at h
  obtain ⟨hz₁,hz₂,hlength,hno00,h11len,h10len,hnodup,hdot,hpartner,hinj⟩ := h
  refine ⟨⟨hz₁,hz₂⟩,hlength,?_,?_,h10len,?_,?_,?_,?_⟩
  · intro u hu
    simpa using List.all_eq_true.mp hno00 u hu
  · rw [List.toFinset_card_of_nodup (rowsDistinct_sound _ hnodup),h11len]
  · intro u hu v hv hne
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdot u hu) v hv)) hne
  · intro u hu
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hpartner u hu)).1
  · intro u hu
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hpartner u hu)).2
  · intro u hu v hv he
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hinj u hu) v hv)) he

private theorem two_column_certificate (idx : Fin 22) (h : idx = 0 ∨ idx = 2 ∨ idx = 3) :
    TwoColumnCertificate idx := by
  apply twoColumnTest_sound
  rcases h with rfl | rfl | rfl
  · exact twoColumnCheck0
  · exact twoColumnCheck2
  · exact twoColumnCheck3

private def corankSixRow (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x : Pt) : List Bool :=
  List.ofFn (fun i : Fin 13 => decide (x ∈ B (σ i)))

private theorem corankSixRow_bit (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x : Pt) (c : Fin 13) :
    rowBit (corankSixRow B σ x) c.val = decide (x ∈ B (σ c)) :=
  rowBit_ofFn _ c

private theorem corankSixRow_eq {B : Blocks} (σ : Equiv.Perm (Fin 13)) {x y : Pt} :
    corankSixRow B σ x = corankSixRow B σ y ↔ row B x = row B y := by
  constructor
  · intro hrow
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    have hb : rowBit (corankSixRow B σ x) j.val = rowBit (corankSixRow B σ y) j.val :=
      congrArg (fun u => rowBit u j.val) hrow
    simp only [corankSixRow_bit] at hb
    have hm : (x ∈ B (σ j)) = (y ∈ B (σ j)) := by
      rw [← decide_eq_true_eq (p := x ∈ B (σ j)),← decide_eq_true_eq (p := y ∈ B (σ j)),hb]
    simp only [AffineCapacity.row,hm]
  · intro hrow
    unfold corankSixRow
    apply congrArg List.ofFn
    funext i
    have hm : x ∈ B (σ i) ↔ y ∈ B (σ i) := by
      rw [← row_eq_one_iff B x (σ i),← row_eq_one_iff B y (σ i),hrow]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hm)

private theorem card_filter_reindex {α : Type*} [Fintype α]
    (e : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    ((univ : Finset α).filter (fun i => P (e i))).card = (univ.filter P).card := by
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

private theorem corankSixRow_dot (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x y : Pt) :
    dotBool (corankSixRow B σ x) (corankSixRow B σ y) = indexedSubsetDegree B {x,y} := by
  rw [corankSixRow,corankSixRow,dotBool_ofFn]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [card_filter_reindex σ (fun i => x ∈ B i ∧ y ∈ B i)]
  simp only [indexedSubsetDegree,insert_subset_iff,singleton_subset_iff]

private def sixFibre (B : Blocks) (σ : Equiv.Perm (Fin 13)) (u : List Bool) : Finset Pt :=
  (regular B).filter (fun x => corankSixRow B σ x = u)

private theorem sixFibre_repr (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x : Pt) :
    sixFibre B σ (corankSixRow B σ x) = regularFibre B (row B x) := by
  ext y
  simp only [sixFibre,regularFibre,mem_filter,corankSixRow_eq]

private theorem positive_sixFibre {B : Blocks} {σ : Equiv.Perm (Fin 13)} {u : List Bool}
    (hpos : 0 < (sixFibre B σ u).card) :
    ∃ x ∈ regular B, corankSixRow B σ x = u := by
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

private theorem sixFibre_le {B : Blocks} (h : CoverData B) (σ : Equiv.Perm (Fin 13))
    (u : List Bool) : (sixFibre B σ u).card ≤ 8 := by
  classical
  by_cases hp : 0 < (sixFibre B σ u).card
  · obtain ⟨x,hx,hr⟩ := positive_sixFibre hp
    rw [← hr,sixFibre_repr]
    exact regular_fibre_le B h _ (mem_image_of_mem _ hx)
  · exact (Nat.le_of_not_gt hp).trans (Nat.zero_le _)

private theorem six_pattern_sum (B : Blocks) (σ : Equiv.Perm (Fin 13)) (U : List (List Bool))
    (P : List Bool → Bool) (hmem : ∀ x ∈ regular B, corankSixRow B σ x ∈ U) :
    (∑ u ∈ (U.filter P).toFinset, (sixFibre B σ u).card) =
      ((regular B).filter (fun x => P (corankSixRow B σ x) = true)).card := by
  unfold sixFibre
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  by_cases hx : x ∈ regular B
  · simp [hx,hmem x hx]
  · simp [hx]

private theorem six_pattern_le {B : Blocks} (h : CoverData B) (σ : Equiv.Perm (Fin 13))
    (U : List (List Bool)) (P : List Bool → Bool)
    (hmem : ∀ x ∈ regular B, corankSixRow B σ x ∈ U) :
    ((regular B).filter (fun x => P (corankSixRow B σ x) = true)).card ≤ 8 * U.countP P := by
  rw [← six_pattern_sum B σ U P hmem,List.countP_eq_length_filter]
  calc
    _ ≤ ∑ _u ∈ (U.filter P).toFinset, 8 :=
      sum_le_sum (fun u _ => sixFibre_le h σ u)
    _ = 8 * (U.filter P).toFinset.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 8 (List.toFinset_card_le (U.filter P))

private theorem six_column_balance {B : Blocks} (d : CorankSixData B)
    (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13))
    (hclass : ∀ j i, (d.L (ρ j)).val ∈ B (σ i) ↔ ((reps7 idx j >>> i.val) &&& 1) = 1)
    (c : Fin 13) :
    ((regular B).filter (fun x => x ∈ B (σ c))).card + 2 * lowCount idx.val c.val = 28 := by
  let P (j : Fin 7) : Prop := (d.L j).val ∈ B (σ c)
  have hcols : (univ.filter (fun j => P (ρ j))).card = lowCount idx.val c.val := by
    rw [lowCount_eq idx c]
    congr 1
    ext j
    simp only [P,mem_filter,mem_univ,true_and,hclass]
  rw [card_filter_reindex ρ P] at hcols
  rw [← hcols]
  exact d.column_count (σ c)

private theorem single_column_counts (a b t : Nat)
    (h₁ : a + 2*t = 28) (h₂ : a+b=40) : a=28-2*t ∧ b=12+2*t := by omega

private theorem single_column_fibre_impossible {B : Blocks} (h : CoverData B) (d : CorankSixData B)
    (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13))
    (hclass : ∀ j i, (d.L (ρ j)).val ∈ B (σ i) ↔ ((reps7 idx j >>> i.val) &&& 1) = 1)
    (hmem : ∀ x ∈ regular B, corankSixRow B σ x ∈ validHighs idx.val)
    (c : Fin 13)
    (hfail : 8 * (validHighs idx.val).countP (fun u => rowBit u c.val) <
      28 - 2 * lowCount idx.val c.val ∨
      8 * (validHighs idx.val).countP (fun u => !rowBit u c.val) <
        12 + 2 * lowCount idx.val c.val) :
    False := by
  have hparts := filter_card_add_filter_neg_card_eq_card (s := regular B) (p := fun x => x ∈ B (σ c))
  rw [d.regular_card] at hparts
  obtain ⟨h₁,h₂⟩ := single_column_counts _ _ _ (six_column_balance d idx ρ σ hclass c) hparts
  have hin := six_pattern_le h σ (validHighs idx.val) (fun u => rowBit u c.val) hmem
  have hout := six_pattern_le h σ (validHighs idx.val) (fun u => !rowBit u c.val) hmem
  simp only [corankSixRow_bit,decide_eq_true_eq] at hin
  have hout' : ((regular B).filter (fun x => x ∉ B (σ c))).card ≤
      8 * (validHighs idx.val).countP (fun u => !rowBit u c.val) := by
    simpa [corankSixRow_bit] using hout
  rw [h₁] at hin
  rw [h₂] at hout'
  exact hfail.elim (not_lt_of_ge hin) (not_lt_of_ge hout')

private theorem occupied_card_eq_two (n11 n10 : Nat)
    (h11 : 16 ≤ n11 * 8) (h10 : 12 ≤ n10 * 8) (hdis : n10 ≤ 4 - n11) :
    n11 = 2 := by omega

private theorem two_full_fibres_contradict_budget (a b : Nat)
    (hab : a + b = 16) (ha : a ≤ 8) (hb : b ≤ 8) (hcharge : 4 * a + b ≤ 34) :
    False := by omega

/-- Each occupied `(true,false)` row forbids its assigned `(true,true)` partner.
The two remaining fibres cannot satisfy their pair budget. -/
private theorem two_zero_columns_impossible {α : Type*} [DecidableEq α]
    (H11 H10 : Finset α) (w : α → Nat)
    (hcard : H11.card = 4) (h11 : (∑ u ∈ H11, w u) = 16)
    (h10 : (∑ u ∈ H10, w u) = 12) (hcap : ∀ u, w u ≤ 8)
    (partner : α → α) (hpartner : ∀ u ∈ H10, partner u ∈ H11)
    (hinj : Set.InjOn partner (↑H10 : Set α))
    (hconf : ∀ u ∈ H10, 0 < w u → w (partner u) = 0)
    (hbudget : ∀ u ∈ H11, ∀ v ∈ H11, u ≠ v → 0 < w u → 0 < w v →
      4 * w u + w v ≤ 34) : False := by
  let occupied (H : Finset α) := H.filter (fun u => 0 < w u)
  have hsum (H : Finset α) : (∑ u ∈ occupied H, w u) = ∑ u ∈ H, w u := by
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    exact Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hu,hp⟩))
  have hbound (H : Finset α) : (∑ u ∈ occupied H, w u) ≤ (occupied H).card * 8 := calc
    _ ≤ ∑ _u ∈ occupied H, 8 := Finset.sum_le_sum (fun u _ => hcap u)
    _ = _ := by simp
  have hi : ((occupied H10).image partner).card = (occupied H10).card := by
    apply card_image_of_injOn
    intro u hu v hv he
    exact hinj (mem_filter.mp hu).1 (mem_filter.mp hv).1 he
  have himage : (occupied H10).image partner ⊆ H11 \ occupied H11 := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu10,huPos⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨hpartner u hu10, fun hn => by
      have hpos := (mem_filter.mp hn).2
      rw [hconf u hu10 huPos] at hpos
      exact (Nat.lt_irrefl 0) hpos⟩
  have hslots := card_le_card himage
  rw [hi,card_sdiff (filter_subset _ _),hcard] at hslots
  have hsum11 := (hsum H11).trans h11
  have hsum10 := (hsum H10).trans h10
  have hk : (occupied H11).card = 2 := occupied_card_eq_two _ _
    (hsum11 ▸ hbound H11) (hsum10 ▸ hbound H10) hslots
  obtain ⟨u,v,huv,hset⟩ := card_eq_two.mp hk
  have hu : u ∈ occupied H11 := by rw [hset]; simp
  have hv : v ∈ occupied H11 := by rw [hset]; simp
  obtain ⟨hu11,huPos⟩ := mem_filter.mp hu
  obtain ⟨hv11,hvPos⟩ := mem_filter.mp hv
  rw [hset,sum_insert (by simpa only [mem_singleton] using huv),sum_singleton] at hsum11
  exact two_full_fibres_contradict_budget _ _ hsum11 (hcap u) (hcap v)
    (hbudget u hu11 v hv11 huv huPos hvPos)

private theorem sixRow_bit_eleven (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x : Pt) :
    rowBit (corankSixRow B σ x) 11 = decide (x ∈ B (σ 11)) :=
  corankSixRow_bit B σ x 11

private theorem sixRow_bit_twelve (B : Blocks) (σ : Equiv.Perm (Fin 13)) (x : Pt) :
    rowBit (corankSixRow B σ x) 12 = decide (x ∈ B (σ 12)) :=
  corankSixRow_bit B σ x 12

private theorem regular_pair_floor {B : Blocks} (h : CoverData B) {x : Pt}
    (hx : x ∈ regular B) (y : Pt) : 3 ≤ indexedSubsetDegree B {x,y} := by
  by_cases hxy : x=y
  · subst y
    rw [pair_self,regular_degree B 6 3 hx]
    decide
  · exact h.pair x y hxy

private theorem two_column_counts {F A C : Finset Pt}
    (hF : F.card=40) (hA : A.card=28) (hC : C.card=28) (hU : A ∪ C=F) :
    (A ∩ C).card=16 ∧ (A \ C).card=12 := by
  have hboth := card_union_add_card_inter A C
  rw [hU,hF,hA,hC] at hboth
  have hi : (A ∩ C).card=16 :=
    Nat.add_left_cancel (show 40 + (A ∩ C).card = 40 + 16 from hboth)
  have hleft := card_sdiff_add_card_inter A C
  rw [hA,hi] at hleft
  exact ⟨hi,Nat.add_right_cancel (show (A \ C).card + 16 = 12 + 16 from hleft)⟩

private theorem two_column_fibre_sums {B : Blocks} (d : CorankSixData B)
    (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13))
    (hclass : ∀ j i, (d.L (ρ j)).val ∈ B (σ i) ↔ ((reps7 idx j >>> i.val) &&& 1) = 1)
    (hmem : ∀ x ∈ regular B, corankSixRow B σ x ∈ validHighs idx.val)
    (cert : TwoColumnCertificate idx) :
    (∑ u ∈ (high11 idx.val).toFinset, (sixFibre B σ u).card) = 16 ∧
      (∑ u ∈ (high10 idx.val).toFinset, (sixFibre B σ u).card) = 12 := by
  let F := regular B
  let A := F.filter (fun x => x ∈ B (σ 11))
  let C := F.filter (fun x => x ∈ B (σ 12))
  have hA : A.card=28 := by
    have hb := six_column_balance d idx ρ σ hclass 11
    change A.card + 2 * lowCount idx.val 11 = 28 at hb
    simpa only [cert.low_zero.1,Nat.mul_zero,Nat.add_zero] using hb
  have hC : C.card=28 := by
    have hb := six_column_balance d idx ρ σ hclass 12
    change C.card + 2 * lowCount idx.val 12 = 28 at hb
    simpa only [cert.low_zero.2,Nat.mul_zero,Nat.add_zero] using hb
  have hhit (x : Pt) (hx : x ∈ F) : x ∈ B (σ 11) ∨ x ∈ B (σ 12) := by
    by_contra hm
    have ha : x ∉ B (σ 11) := fun hh => hm (Or.inl hh)
    have hc : x ∉ B (σ 12) := fun hh => hm (Or.inr hh)
    have hb := cert.no00 _ (hmem x hx)
    simp [pairPattern,sixRow_bit_eleven,sixRow_bit_twelve,ha,hc] at hb
  have hU : A ∪ C=F := by
    ext x
    simp only [A,C,mem_union,mem_filter]
    exact ⟨fun hx => hx.elim And.left And.left,fun hx =>
      (hhit x hx).elim (fun ha => Or.inl ⟨hx,ha⟩) (fun hc => Or.inr ⟨hx,hc⟩)⟩
  obtain ⟨h11,h10⟩ := two_column_counts d.regular_card hA hC hU
  have hset11 : F.filter (fun x => pairPattern (corankSixRow B σ x) true true = true) =
      A ∩ C := by
    ext x
    by_cases hx : x ∈ F <;>
      simp [A,C,hx,pairPattern,sixRow_bit_eleven,sixRow_bit_twelve]
  have hset10 : F.filter (fun x => pairPattern (corankSixRow B σ x) true false = true) =
      A \ C := by
    ext x
    by_cases hx : x ∈ F <;>
      simp [A,C,hx,pairPattern,sixRow_bit_eleven,sixRow_bit_twelve]
  constructor
  · rw [high11,six_pattern_sum B σ _ _ hmem,hset11]
    exact h11
  · rw [high10,six_pattern_sum B σ _ _ hmem,hset10]
    exact h10

private theorem two_column_class_impossible {B : Blocks} (h : CoverData B) (d : CorankSixData B)
    (idx : Fin 22) (ρ : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 13))
    (hclass : ∀ j i, (d.L (ρ j)).val ∈ B (σ i) ↔ ((reps7 idx j >>> i.val) &&& 1) = 1)
    (hmem : ∀ x ∈ regular B, corankSixRow B σ x ∈ validHighs idx.val)
    (cert : TwoColumnCertificate idx) : False := by
  let H11 := (high11 idx.val).toFinset
  let H10 := (high10 idx.val).toFinset
  let w (u : List Bool) := (sixFibre B σ u).card
  let partner := conflictPartner idx.val
  obtain ⟨hs11,hs10⟩ := two_column_fibre_sums d idx ρ σ hclass hmem cert
  apply two_zero_columns_impossible H11 H10 w cert.card11 hs11 hs10
    (sixFibre_le h σ) partner
  · intro u hu
    exact List.mem_toFinset.mpr (cert.partner_mem u (List.mem_toFinset.mp hu))
  · intro u hu v hv hp
    exact cert.partner_injective u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) hp
  · intro u hu hpos
    by_contra hn
    obtain ⟨x,hx,hxu⟩ := positive_sixFibre hpos
    obtain ⟨y,_,hyp⟩ := positive_sixFibre (Nat.pos_of_ne_zero hn)
    have hdot := corankSixRow_dot B σ x y
    rw [hxu,hyp] at hdot
    have hbad := cert.partner_dot u (List.mem_toFinset.mp hu)
    rw [hdot] at hbad
    exact (not_lt_of_ge (regular_pair_floor h hx y)) hbad
  · intro u hu v hv hne hpos hpos'
    obtain ⟨x,hx,hxu⟩ := positive_sixFibre hpos
    obtain ⟨y,_,hyv⟩ := positive_sixFibre hpos'
    have hrows : row B x ≠ row B y := fun he =>
      hne (hxu.symm.trans (((corankSixRow_eq σ).mpr he).trans hyv))
    have hdot := corankSixRow_dot B σ x y
    rw [hxu,hyv,cert.dot11 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) hne] at hdot
    have hbudget := regular_fibre_pair_charge B h hx hrows
    rw [← sixFibre_repr B σ x,← sixFibre_repr B σ y,hxu,hyv,← hdot] at hbudget
    change 4 * w u + w v * 1 ≤ 34 at hbudget
    simpa only [Nat.mul_one] using hbudget

/-- The 22 low-support representatives are incompatible with the regular-point
column totals and the bounds on equal-support fibres. -/
theorem no_corank_six (B : Blocks) (h : CoverData B) (hu : corank B = 6)
    (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 0) (hf : (regular B).card = 40) : False := by
  obtain ⟨d⟩ := corank_six_data B h hu he hp hf
  obtain ⟨idx,ρ,σ,hclass⟩ := corank_six_low_classified d
  have hmem (x : Pt) (hx : x ∈ regular B) : corankSixRow B σ x ∈ validHighs idx.val :=
    regular_row_mem_validHighs d idx ρ σ hclass hx
  by_cases hcase : idx = 0 ∨ idx = 2 ∨ idx = 3
  · exact two_column_class_impossible h d idx ρ σ hclass hmem (two_column_certificate idx hcase)
  · obtain ⟨c,hfail⟩ := single_column_failure idx
      ⟨fun e => hcase (Or.inl e),fun e => hcase (Or.inr (Or.inl e)),
        fun e => hcase (Or.inr (Or.inr e))⟩
    exact single_column_fibre_impossible h d idx ρ σ hclass hmem c hfail

end Cover54
