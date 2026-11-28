import Cover54Corank2
import CoveringDesigns.AffineCapacity.Cube
import Mathlib.Tactic

namespace Cover54

open Finset Module
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

variable {ι : Type*} [Fintype ι]

private theorem square_nontrivial (n : ℕ) (h : n = 4) : 1 < n := by omega

private theorem square_zero_dimension (a b c : ℕ) (h : a ≤ 2) (h₁ : b < a)
    (h₂ : c < b) : c = 0 := by omega

private theorem binary_opposite_agreement (a b c d : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (had : a = d) (h : a-b-(c-d)=0) : b = a ∧ c = a := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    constructor <;> linarith only [ha, hb, hc, had, h]

/-- Four binary points with a two-dimensional space of differences form a square.
Coordinates where opposite corners agree are constant. -/
theorem binary_square_opposite (W : Submodule ℝ (ι → ℝ))
    (hW : finrank ℝ W ≤ 2) (S : Finset (ι → ℝ)) (hS : S.card = 4)
    (hbin : ∀ x ∈ S, ∀ i, x i = 0 ∨ x i = 1)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ W) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∀ i, x i = y i → ∀ z ∈ S, z i = x i := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (square_nontrivial _ hS)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let U := W ⊓ LinearMap.ker (LinearMap.proj i)
  have hUi : U < W := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro he
    have hd : x - y ∈ U := he ▸ hdiff x hx y hy
    have hz : x i - y i = 0 := hd.2
    exact hi (sub_eq_zero.mp hz)
  have hu := Submodule.finrank_lt_finrank_of_lt hUi
  let bit (p : ι) (a : ↥S) : Bool := decide (a.val p = 1)
  have hbit (p : ι) (a b : ↥S) (he : bit p a = bit p b) : a.val p = b.val p := by
    rcases hbin a a.property p with h0 | h1 <;>
      rcases hbin b b.property p with k0 | k1 <;> simp_all [bit]
  have hni : ¬ Function.Injective (bit i) := by
    intro hinj
    have h := Fintype.card_le_of_injective (bit i) hinj
    simp [hS] at h
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨a,b,hab,hab'⟩ := hni
  have habval : a.val ≠ b.val := fun h => hab' (Subtype.ext h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp habval
  let V := U ⊓ LinearMap.ker (LinearMap.proj j)
  have hV : V < U := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro he
    have ha : a.val - b.val ∈ U :=
      ⟨hdiff _ a.property _ b.property, sub_eq_zero.mpr (hbit i a b hab)⟩
    have hv : a.val - b.val ∈ V := he ▸ ha
    have hz : a.val j - b.val j = 0 := hv.2
    exact hj (sub_eq_zero.mp hz)
  have hdV := Submodule.finrank_lt_finrank_of_lt hV
  have hzero : V = ⊥ := Submodule.finrank_eq_zero.mp (square_zero_dimension _ _ _ hW hu hdV)
  let proj : ↥S → Bool × Bool := fun a => (bit i a, bit j a)
  have hinj : Function.Injective proj := by
    intro a b he
    have hei := hbit i a b (congrArg Prod.fst he)
    have hej := hbit j a b (congrArg Prod.snd he)
    have hm : a.val - b.val ∈ V :=
      ⟨⟨hdiff _ a.property _ b.property, sub_eq_zero.mpr hei⟩, sub_eq_zero.mpr hej⟩
    rw [hzero] at hm
    exact Subtype.ext (sub_eq_zero.mp (by simpa using hm))
  have hsurj : Function.Surjective proj := by
    have he : (univ.image proj) = (univ : Finset (Bool × Bool)) := by
      apply eq_univ_of_card
      rw [card_image_of_injective _ hinj]
      simp [hS]
    intro q
    obtain ⟨z,_,hz⟩ := mem_image.mp (show q ∈ univ.image proj by rw [he]; exact mem_univ q)
    exact ⟨z,hz⟩
  obtain ⟨a,ha⟩ := hsurj (false,false)
  obtain ⟨b,hb⟩ := hsurj (false,true)
  obtain ⟨c,hc⟩ := hsurj (true,false)
  obtain ⟨d,hd⟩ := hsurj (true,true)
  have hai := congrArg Prod.fst ha
  have hbi := congrArg Prod.fst hb
  have hci := congrArg Prod.fst hc
  have hdi := congrArg Prod.fst hd
  have haj := congrArg Prod.snd ha
  have hbj := congrArg Prod.snd hb
  have hcj := congrArg Prod.snd hc
  have hdj := congrArg Prod.snd hd
  have hsum : a.val - b.val - (c.val - d.val) = 0 := by
    have hm : a.val - b.val - (c.val - d.val) ∈ V := by
      refine ⟨⟨W.sub_mem (hdiff _ a.property _ b.property) (hdiff _ c.property _ d.property), ?_⟩, ?_⟩
      · change a.val i - b.val i - (c.val i - d.val i) = 0
        rw [hbit i a b (hai.trans hbi.symm), hbit i c d (hci.trans hdi.symm)]
        ring
      · change a.val j - b.val j - (c.val j - d.val j) = 0
        rw [hbit j a c (haj.trans hcj.symm), hbit j b d (hbj.trans hdj.symm)]
        ring
    rw [hzero] at hm
    simpa using hm
  refine ⟨a,a.property,d,d.property,?_,?_⟩
  · intro he
    have hd' : proj a = proj d := congrArg proj (Subtype.ext he)
    simp [ha,hd] at hd'
  · intro p had z hz
    have hsp : a.val p - b.val p - (c.val p - d.val p) = 0 := congrFun hsum p
    have hbc := binary_opposite_agreement _ _ _ _
      (hbin a a.property p) (hbin b b.property p) (hbin c c.property p) had hsp
    let z' : ↥S := ⟨z,hz⟩
    obtain hz' : z' = a ∨ z' = b ∨ z' = c ∨ z' = d := by
      rcases he : proj z' with ⟨r,s⟩
      cases r <;> cases s
      · exact Or.inl (hinj (he.trans ha.symm))
      · exact Or.inr (Or.inl (hinj (he.trans hb.symm)))
      · exact Or.inr (Or.inr (Or.inl (hinj (he.trans hc.symm))))
      · exact Or.inr (Or.inr (Or.inr (hinj (he.trans hd.symm))))
    rcases hz' with he | he | he | he
    · exact (congrArg (fun q : ↥S => q.val p) he)
    · exact (congrArg (fun q : ↥S => q.val p) he).trans hbc.1
    · exact (congrArg (fun q : ↥S => q.val p) he).trans hbc.2
    · exact (congrArg (fun q : ↥S => q.val p) he).trans had.symm

private theorem square_high_bound (n e : ℕ) (h : n + e = 40) : n ≤ 40 := by omega
private theorem square_upper_cap (l f : ℕ) (hf : 22 ≤ f) (h : f + l ≤ 28) : l ≤ 6 := by omega
private theorem square_lower_cap (l f b : ℕ) (hf : 22 ≤ f) (h : f+b ≤ 40)
    (hBL : b+l=28) : 10 ≤ l := by omega

private theorem square_incidence_impossible (C Z l : ℝ) (hCZ : C-Z=1)
    (hC : 3≤C) (hu : l≤6*C) (hl : 10*Z≤l) : False := by linarith

/-- The opposite corners of a square of regular supports violate block capacity. -/
theorem square_supports_impossible (B : Blocks) (h : CoverData B)
    (hfmin : 22 ≤ (regular B).card)
    (W : Submodule ℝ (Fin 13 → ℝ)) (hW : finrank ℝ W ≤ 2)
    (hS : ((regular B).image (row B)).card = 4)
    (hdiff : ∀ x ∈ (regular B).image (row B), ∀ y ∈ (regular B).image (row B),
      x-y ∈ W) : False := by
  classical
  let F := regular B
  let L := lowPoints B 6
  let S := F.image (row B)
  have hbin (r) (hr : r ∈ S) (i) : r i = 0 ∨ r i = 1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact row_binary B x i
  obtain ⟨r,hr,s,hs,hrs,hop⟩ := binary_square_opposite W hW S hS hbin hdiff
  obtain ⟨x,hx,he⟩ := mem_image.mp hr
  obtain ⟨y,hy,hf⟩ := mem_image.mp hs
  have hxy : x ≠ y := by intro e; subst y; exact hrs (he.symm.trans hf)
  let C := univ.filter (fun i : Fin 13 => row B x i = 1 ∧ row B y i = 1)
  let Z := univ.filter (fun i : Fin 13 => row B x i = 0 ∧ row B y i = 0)
  have hcommon (i) (hi : i ∈ C) : F ⊆ B i := by
    intro z hz
    have hxyi := (mem_filter.mp hi).2
    have heq : r i = s i := by rw [← he,← hf,hxyi.1,hxyi.2]
    apply (row_eq_one_iff B z i).mp
    rw [hop i heq (row B z) (mem_image_of_mem _ hz), ← he, hxyi.1]
  have hzeroF (i) (hi : i ∈ Z) : Disjoint F (B i) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzB
    have hxyi := (mem_filter.mp hi).2
    have heq : r i = s i := by rw [← he,← hf,hxyi.1,hxyi.2]
    have hh := hop i heq (row B z) (mem_image_of_mem _ hz)
    rw [← he,hxyi.1,(row_eq_one_iff B z i).mpr hzB] at hh
    norm_num at hh
  have hlinear (v : Fin 13 → ℝ) :
      (∑ i ∈ C, v i) - ∑ i ∈ Z, v i =
      (∑ i, v i * row B x i) + (∑ i, v i * row B y i) - ∑ i, v i := by
    simp only [C,Z,sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases row_binary B x i with hx' | hx' <;>
      rcases row_binary B y i with hy' | hy' <;>
      simp [hx',hy']
  have hCZ : (C.card : ℝ) - Z.card = 1 := by
    have hh := hlinear (fun _ => 1)
    simp [row_sum,regular_degree B 6 3 hx,regular_degree B 6 3 hy] at hh
    linarith
  have hCcard : C = univ.filter (fun i => {x,y} ⊆ B i) := by
    ext i
    simp [C,row_eq_one_iff,insert_subset_iff,singleton_subset_iff]
  have hC3 : (3 : ℝ) ≤ C.card := by
    have hh : 3 ≤ C.card := by rw [hCcard,← indexedSubsetDegree]; exact h.pair x y hxy
    exact Nat.cast_le.mpr hh
  have hrow (z) (hz : z ∈ L) :
      (∑ i ∈ C, row B z i) = ∑ i ∈ Z, row B z i := by
    have hh := hlinear (row B z)
    have hxreg := (mem_filter.mp hx).2.2 (⟨z,hz⟩ : Low B 6)
    have hyreg := (mem_filter.mp hy).2.2 (⟨z,hz⟩ : Low B 6)
    rw [row_dot,row_dot,row_sum,hxreg,hyreg,low_degree B 6 ⟨z,hz⟩] at hh
    norm_num at hh
    linarith
  have hcol (i) : (∑ z ∈ L, row B z i) = ((B i ∩ L).card : ℝ) := by
    change (∑ z ∈ L, if z ∈ B i then (1 : ℝ) else 0) = _
    rw [← sum_filter]
    rw [show L.filter (fun z => z ∈ B i) = B i ∩ L by ext z; simp [and_comm]]
    simp
  have hinc :
      (∑ i ∈ C, ((B i ∩ L).card : ℝ)) = ∑ i ∈ Z, ((B i ∩ L).card : ℝ) := by
    calc
      (∑ i ∈ C, ((B i ∩ L).card : ℝ)) = ∑ i ∈ C, ∑ z ∈ L, row B z i := by simp_rw [hcol]
      _ = ∑ z ∈ L, ∑ i ∈ C, row B z i := sum_comm
      _ = ∑ z ∈ L, ∑ i ∈ Z, row B z i := sum_congr rfl hrow
      _ = ∑ i ∈ Z, ∑ z ∈ L, row B z i := sum_comm
      _ = ∑ i ∈ Z, ((B i ∩ L).card : ℝ) := by simp_rw [hcol]
  have hhigh : (highPoints B 6).card ≤ 40 :=
    square_high_bound _ _ (high_card_add_excess B h)
  have hCu (i) (hi : i ∈ C) : ((B i ∩ L).card : ℝ) ≤ 6 := by
    have hd : Disjoint F (B i ∩ L) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (regular_mem_high B hz)).2 ((mem_inter.mp hz').2)
    have hs : F ∪ (B i ∩ L) ⊆ B i := union_subset (hcommon i hi) inter_subset_left
    have hh := card_le_card hs
    rw [card_union_of_disjoint hd,h.size] at hh
    exact Nat.cast_le.mpr (square_upper_cap _ _ hfmin hh)
  have hZl (i) (hi : i ∈ Z) : (10 : ℝ) ≤ (B i ∩ L).card := by
    have hd : Disjoint F (B i \ L) :=
      (hzeroF i hi).mono_right sdiff_subset
    have hs : F ∪ (B i \ L) ⊆ highPoints B 6 := by
      apply union_subset (regular_mem_high B)
      intro z hz
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
    have hh := (card_le_card hs).trans hhigh
    rw [card_union_of_disjoint hd] at hh
    have hBpart : (B i \ L).card + (B i ∩ L).card = 28 := by
      rw [show B i \ L = B i \ (B i ∩ L) by
          ext z
          simp only [mem_sdiff,mem_inter,not_and]
          tauto,
        card_sdiff_add_card_eq_card inter_subset_left,h.size]
    exact Nat.cast_le.mpr (square_lower_cap _ _ _ hfmin hh hBpart)
  have hCu' := sum_le_sum hCu
  have hZl' := sum_le_sum hZl
  simp only [sum_const, nsmul_eq_mul] at hCu' hZl'
  have hl : (Z.card : ℝ) * 10 ≤ ∑ i ∈ C, ((B i ∩ L).card : ℝ) := hinc.symm ▸ hZl'
  exact square_incidence_impossible _ _ _ hCZ hC3
    (by simpa only [mul_comm] using hCu') (by simpa only [mul_comm] using hl)


open CoveringDesigns.BoundaryRank CoveringDesigns.SupportDimension

theorem regular_difference (B : Blocks) {r s : Fin 13 → ℝ}
    (hr : r ∈ (regular B).image (row B)) (hs : s ∈ (regular B).image (row B)) :
    r-s ∈ zeroSumKernel (centered (incidence B 6) 6) := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  apply sub_mem_zeroSumKernel
  · exact (regular_centered_image B 6 3 hx).trans (regular_centered_image B 6 3 hy).symm
  · rw [row_sum, row_sum, regular_degree B 6 3 hx, regular_degree B 6 3 hy]

theorem regular_difference_dimension (B : Blocks) (h : CoverData B) :
    finrank ℝ (zeroSumKernel (centered (incidence B 6) 6)) = corank B - 1 := by
  obtain ⟨ht,h1,_,_⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  norm_num at ht
  have hd := zeroSumKernel_finrank (centered (incidence B 6) (6 : ℝ)) (by decide) h1
  simpa only [Fintype.card_fin,corank,ht] using hd

theorem indexed_fibre_card_sum (B : Blocks) {m : ℕ}
    (e : Fin m ≃ ↥((regular B).image (row B))) :
    (∑ i, (regularFibre B (e i).val).card) = (regular B).card := by
  classical
  rw [Equiv.sum_comp e (fun r => (regularFibre B r.val).card)]
  exact (sum_coe_sort ((regular B).image (row B)) (fun r => (regularFibre B r).card)).trans
    (card_eq_sum_card_image (row B) (regular B)).symm

/-- Extend an ordering of distinct representatives to all positions. -/
theorem exists_perm_extending {m n : ℕ} (hmn : m ≤ n)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π (Fin.castLE hmn i) = f i := by
  classical
  let a : Fin m → Fin n := Fin.castLE hmn
  have ha : Function.Injective a := fun i j h =>
    Fin.ext (show i.val = j.val from congrArg (fun z : Fin n => z.val) h)
  let e₁ := Equiv.ofInjective a ha
  let e₂ := Equiv.ofInjective f hf
  let e := e₁.symm.trans e₂
  refine ⟨e.extendSubtype, ?_⟩
  intro i
  change e.extendSubtype (a i) = f i
  rw [e.extendSubtype_apply_of_mem (a i) (Set.mem_range_self i)]
  change ((e₂ (e₁.symm (e₁ i))).val : Fin n) = f i
  rw [Equiv.symm_apply_apply]
  rfl

/-- Assemble the low and regular rows in the order of an exact Gram profile. -/
theorem GramProfile.no_low_high_gram (p : GramProfile) (B : Blocks)
    {m n : ℕ} (hwidth : m+n=13) (hm : p.lowCount=m)
    (L : Fin m → LowSix B) (H : Fin n → Pt) (hH : ∀ j, H j ∈ regular B)
    (hL : ∀ i j : Fin m, i ≠ j →
      (indexedSubsetDegree B {(L i).val,(L j).val} : ℤ) = 3 +
        p.excess (Fin.cast hwidth (i.castAdd n)) (Fin.cast hwidth (j.castAdd n)))
    (hV : ∀ i j : Fin n, i ≠ j →
      (indexedSubsetDegree B {H i,H j} : ℤ) = 3 +
        p.excess (Fin.cast hwidth (i.natAdd m)) (Fin.cast hwidth (j.natAdd m)))
    (hCross₁ : ∀ (i : Fin m) (j : Fin n),
      p.excess (Fin.cast hwidth (i.castAdd n)) (Fin.cast hwidth (j.natAdd m)) = 0)
    (hCross₂ : ∀ (i : Fin m) (j : Fin n),
      p.excess (Fin.cast hwidth (j.natAdd m)) (Fin.cast hwidth (i.castAdd n)) = 0) : False := by
  let rep (i : Fin 13) : Pt :=
    Fin.addCases (motive := fun _ => Pt) (fun j : Fin m => (L j).val) H
      (Fin.cast hwidth.symm i)
  have hleft (i : Fin m) : rep (Fin.cast hwidth (i.castAdd n)) = (L i).val := by simp [rep]
  have hright (i : Fin n) : rep (Fin.cast hwidth (i.natAdd m)) = H i := by simp [rep]
  have hidx (i : Fin 13) :
      (∃ j : Fin m, i = Fin.cast hwidth (j.castAdd n)) ∨
      (∃ j : Fin n, i = Fin.cast hwidth (j.natAdd m)) := by
    have hh := Fin.addCases (motive := fun k : Fin (m+n) =>
      (∃ j : Fin m, k = j.castAdd n) ∨ (∃ j : Fin n, k = j.natAdd m))
      (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) (Fin.cast hwidth.symm i)
    have he : Fin.cast hwidth (Fin.cast hwidth.symm i) = i := Fin.ext rfl
    rcases hh with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨j, he.symm.trans (congrArg (Fin.cast hwidth) hj)⟩
    · exact Or.inr ⟨j, he.symm.trans (congrArg (Fin.cast hwidth) hj)⟩
  apply p.no_incidence_gram B rep
  · intro i
    rcases hidx i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [hleft, low_degree, hm]
      simp [j.isLt]
    · rw [hright, regular_degree B 6 3 (hH j), hm]
      have hn : ¬ m + j.val < m := not_lt_of_ge (Nat.le_add_right _ _)
      simp [Fin.natAdd,Fin.cast,hn]
  · intro i j hne
    rcases hidx i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hidx j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [hleft,hleft]
      exact hL a b (fun e => hne (congrArg (fun j => Fin.cast hwidth (j.castAdd n)) e))
    · rw [hleft,hright,hCross₁,(mem_filter.mp (hH b)).2.2 (L a)]
      norm_num
    · rw [hright,hleft,hCross₂,BoundaryIncidence.pair_comm, (mem_filter.mp (hH a)).2.2 (L b)]
      norm_num
    · rw [hright,hright]
      exact hV a b (fun e => hne (congrArg (fun j => Fin.cast hwidth (j.natAdd m)) e))

private theorem square_three_cases (e p f n : ℕ) (hc : CorankThreeCases e p f)
    (hc' : f ≤ n*8) (hn : n ≤ 4) :
    22 ≤ f ∧ (n = 4 ∨ n = 3 ∧ 14+e+p=20 ∧ f+2*e+3*p≤42) := by
  unfold CorankThreeCases at hc
  omega

private theorem low_charge_three_scalar (f e p d m : ℕ)
    (ha : f+2*e+3*p≤42) (hb : 40≤f+2*e+d) (hm : 2*m+d≤3*p) : m≤1 := by omega

private theorem high_pair_three_scalar (a b f c mu : ℕ)
    (cB : c ≤ 8) (hF : a+b+c=f) (hf : 22 ≤ f) (hm : 3 ≤ mu)
    (h1 : 4*a + b*(mu-3) ≤ 34) (h2 : 4*b + a*(mu-3) ≤ 34) : mu=3 := by
  by_contra hne
  have hge : 1 ≤ mu-3 := by omega
  have hb : b ≤ b*(mu-3) := by simpa using Nat.mul_le_mul_left b hge
  have ha : a ≤ a*(mu-3) := by simpa using Nat.mul_le_mul_left a hge
  omega

private theorem succ_le_one (w : ℕ) (h : 1+w ≤ 1) : w=0 := by omega

private theorem one_edge_pairs {α : Type*} [LinearOrder α] [Fintype α]
    (w : α → α → ℕ) (hsym : ∀ i j, w i j = w j i)
    (h : (∑ i, ∑ j, if i < j then w i j else 0) ≤ 1) :
    (∀ i j, i ≠ j → w i j = 0) ∨
    ∃ a b, a < b ∧ ∀ i j, i ≠ j →
      w i j = if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0 := by
  classical
  let E := (univ : Finset (α × α)).filter fun p => p.1 < p.2
  let v (p : α × α) := w p.1 p.2
  have hE : (∑ p ∈ E, v p) ≤ 1 := by
    simpa [E,v,sum_filter,Fintype.sum_prod_type] using h
  have hpair (p : α × α) (hp : p ∈ E) : v p ≤ 1 :=
    (single_le_sum (fun _ _ => Nat.zero_le _) hp).trans hE
  have hdistinct (p q : α × α) (hp : p ∈ E) (hq : q ∈ E) (hne : p ≠ q)
      (hw : v p = 1) : v q = 0 := by
    have hs : {p,q} ⊆ E := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hp
      · exact (mem_singleton.mp ht).symm ▸ hq
    have hh := (sum_le_sum_of_subset_of_nonneg (f := v) hs
      (fun _ _ _ => Nat.zero_le _)).trans hE
    rw [sum_insert (not_mem_singleton.mpr hne), sum_singleton, hw] at hh
    exact succ_le_one _ hh
  by_cases he : ∃ p ∈ E, 0 < v p
  · obtain ⟨⟨a,b⟩,hab,hv⟩ := he
    have hab' := (mem_filter.mp hab).2
    have hweight : v (a,b) = 1 := le_antisymm (hpair _ hab) hv
    have hs (i j : α) (hij : i < j) :
        w i j = if i = a ∧ j = b then 1 else 0 := by
      have hmem : (i,j) ∈ E := mem_filter.mpr ⟨mem_univ _,hij⟩
      by_cases hp : (i,j) = (a,b)
      · have hi := congrArg Prod.fst hp
        have hj := congrArg Prod.snd hp
        change i=a at hi
        change j=b at hj
        simpa [hi,hj,v] using hweight
      · have hne : ¬ (i = a ∧ j = b) := fun e => hp (Prod.ext e.1 e.2)
        rw [if_neg hne]
        exact hdistinct _ _ hab hmem (Ne.symm hp) hweight
    refine Or.inr ⟨a,b,hab',?_⟩
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hn : ¬ (i = b ∧ j = a) := by
        rintro ⟨rfl,rfl⟩
        exact (not_lt_of_ge hab'.le) hij
      simpa only [hn, or_false] using hs i j hij
    · have hn : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl,rfl⟩
        exact (not_lt_of_ge hab'.le) hji
      rw [hsym i j]
      simpa only [hn,false_or,and_comm] using hs j i hji
  · refine Or.inl ?_
    have hh (i j : α) (hij : i < j) : w i j = 0 :=
      Nat.eq_zero_of_not_pos (fun hw => he ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,hw⟩)
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hh _ _ hij
    · exact (hsym i j).trans (hh _ _ hji)

private theorem three_fin_pair {i j : Fin 3} (hne : i ≠ j) :
    ∃ k : Fin 3, ∀ g : Fin 3 → ℕ, g i + g j + g k = ∑ r, g r := by
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  · refine ⟨2,fun g => ?_⟩
    change g 0 + g 1 + g 2 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl
  · refine ⟨1,fun g => ?_⟩
    change g 0 + g 2 + g 1 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl
  · refine ⟨2,fun g => ?_⟩
    change g 1 + g 0 + g 2 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl
  · refine ⟨0,fun g => ?_⟩
    change g 1 + g 2 + g 0 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl
  · refine ⟨1,fun g => ?_⟩
    change g 2 + g 0 + g 1 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl
  · refine ⟨0,fun g => ?_⟩
    change g 2 + g 1 + g 0 = ∑ r, g r
    rw [Fin.sum_univ_three] <;> ac_rfl


private theorem corank_three_rank (r : ℕ) (h : 13-r=3) : r=10 := by omega

theorem pair_cast_from_excess (m e : ℕ) (hm : 3≤m) (he : m-3=e) :
    (m : ℤ) = 3 + e := by
  have h : m = 3 + e := by omega
  exact_mod_cast h


private theorem no_three_regular_supports (B : Blocks) (h : CoverData B)
    (hu : corank B = 3) (hf : 22 ≤ (regular B).card)
    (hs : ((regular B).image (row B)).card = 3)
    (hr : 14 + eta B 6 + positiveCount B 6 3 = 20)
    (hc : (regular B).card + 2*eta B 6 + 3*positiveCount B 6 3 ≤ 42) : False := by
  classical
  let F := regular B
  let S := F.image (row B)
  have htight := tight_rank_eq B h hu (by simpa using hr)
  have hLc : 10 ≤ (lowSupports B).card :=
    (corank_three_rank _ hu).symm.le.trans (low_supports_rank B)
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hLc
  let eL : Fin 10 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hTc)).symm
  let eH : Fin 3 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  have chooseLow (i : Fin 10) : ∃ x : LowSix B, lowRow B x = (eL i).val := by
    obtain ⟨x,_,hh⟩ := mem_image.mp (hT (eL i).property)
    exact ⟨x,hh⟩
  have chooseHigh (i : Fin 3) : ∃ x ∈ F, row B x = (eH i).val :=
    mem_image.mp (eH i).property
  choose L hL using chooseLow
  choose H hH hR using chooseHigh
  have hinj : Function.Injective (lowRow B ∘ L) := by
    intro i j hij
    exact eL.injective (Subtype.ext ((hL i).symm.trans (hij.trans (hL j))))
  have hv (i j : Fin 3) (hne : i ≠ j) : row B (H i) ≠ row B (H j) := by
    intro hh
    exact hne (eH.injective (Subtype.ext ((hR i).symm.trans (hh.trans (hR j)))))
  let g (i : Fin 3) := (regularFibre B (row B (H i))).card
  have hg (i : Fin 3) : g i ≤ 8 := by
    dsimp only [g]
    rw [hR i]
    exact regular_fibre_le B h _ (eH i).property
  have hgSum : (∑ i, g i) = F.card := by
    simpa only [g,hR] using indexed_fibre_card_sum B eH
  have hPair (i j : Fin 3) (hne : i ≠ j) : indexedSubsetDegree B {H i,H j} = 3 := by
    obtain ⟨k,hk⟩ := three_fin_pair hne
    have hij := h.pair (H i) (H j) (fun he => hv i j hne (congrArg (row B) he))
    have ha := regular_fibre_pair_charge B h (hH i) (hv i j hne)
    have hb := regular_fibre_pair_charge B h (hH j) (Ne.symm (hv i j hne))
    rw [BoundaryIncidence.pair_comm B (H j) (H i)] at hb
    exact high_pair_three_scalar _ _ _ _ _ (hg k) ((hk g).trans hgSum) hf hij ha hb
  let w (i j : Fin 10) := excess B 3 (L i).val (L j).val
  have hw : (∑ i, ∑ j, if i < j then w i j else 0) ≤ 1 :=
    low_charge_three_scalar _ _ _ _ _ hc (deficit_charge B h)
      (low_representative_weight_bound B h htight L hinj)
  have hsym (i j : Fin 10) : w i j = w j i := by
    simp [w,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hmu (i j : Fin 10) (hne : i ≠ j) :
      (indexedSubsetDegree B {(L i).val,(L j).val} : ℤ) = 3 + (w i j : ℤ) := by
    have hne' : (L i).val ≠ (L j).val :=
      fun he => hne (hinj (congrArg (lowRow B) (Subtype.ext he)))
    exact pair_cast_from_excess _ _ (h.pair _ _ hne') (if_neg hne').symm
  rcases one_edge_pairs w hsym hw with hzero | ⟨a,b,hab,hedge⟩
  · apply GramProfile.no_low_high_gram .corankThree B (by decide : 10+3=13) rfl L H hH
    · intro i j hne
      simpa [GramProfile.excess, hzero i j hne] using hmu i j hne
    · intro i j hne
      simp [GramProfile.excess,hPair i j hne]
    · intros; rfl
    · intros; rfl
  · let f : Fin 2 → Fin 10 := ![a,b]
    have hfinj : Function.Injective f := by
      intro i j hEq
      fin_cases i <;> fin_cases j <;> simp_all [f,ne_of_lt hab,ne_of_gt hab]
    obtain ⟨π,hπ⟩ := exists_perm_extending (by decide : 2≤10) f hfinj
    have hπ₀ : π 0 = a := hπ 0
    have hπ₁ : π 1 = b := hπ 1
    have hπa (i : Fin 10) : π i = a ↔ i = 0 := by rw [← hπ₀]; exact π.injective.eq_iff
    have hπb (i : Fin 10) : π i = b ↔ i = 1 := by rw [← hπ₁]; exact π.injective.eq_iff
    have left_zero : ∀ i : Fin 10, i.castAdd 3 = (0 : Fin 13) ↔ i = 0 := by decide
    have left_one : ∀ i : Fin 10, i.castAdd 3 = (1 : Fin 13) ↔ i = 1 := by decide
    have right_zero : ∀ i : Fin 3, i.natAdd 10 ≠ (0 : Fin 13) := by decide
    have right_one : ∀ i : Fin 3, i.natAdd 10 ≠ (1 : Fin 13) := by decide
    apply GramProfile.no_low_high_gram .corankThreeEdge B (by decide : 10+3=13) rfl (L ∘ π) H hH
    · intro i j hne
      have hne' : π i ≠ π j := fun he => hne (π.injective he)
      have hh := hmu (π i) (π j) hne'
      rw [hedge (π i) (π j) hne'] at hh
      simp only [hπa,hπb] at hh
      simpa only [Function.comp_apply,GramProfile.excess,GramProfile.edgeAt,Fin.cast_refl,
        id_eq,left_zero,left_one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh
    · intro i j hne
      simp [GramProfile.excess,GramProfile.edgeAt,Fin.cast_refl,right_zero,right_one,hPair i j hne]
    · intro i j
      simp [GramProfile.excess,GramProfile.edgeAt,Fin.cast_refl,right_zero,right_one]
    · intro i j
      simp [GramProfile.excess,GramProfile.edgeAt,Fin.cast_refl,right_zero,right_one]

/-- Close both support counts allowed by the corank-three table. -/
theorem no_corank_three (B : Blocks) (h : CoverData B) (hu : corank B = 3)
    (hc : CorankThreeCases (eta B 6) (positiveCount B 6 3) (regular B).card) : False := by
  classical
  let S := (regular B).image (row B)
  let W := zeroSumKernel (centered (incidence B 6) 6)
  have hW : finrank ℝ W = 2 := by
    change finrank ℝ (zeroSumKernel (centered (incidence B 6) 6)) = 2
    rw [regular_difference_dimension B h,hu]
  have h4 : S.card ≤ 4 := by simpa [hu] using regular_support_card_le B h
  obtain ⟨hf,hs | ⟨hs,hr,hc'⟩⟩ :=
    square_three_cases _ _ _ _ hc (regular_bound_from_fibres B h) h4
  · exact square_supports_impossible B h hf W hW.le hs
      (fun _ hx _ hy => regular_difference B hx hy)
  · exact no_three_regular_supports B h hu hf hs hr hc'

end Cover54
