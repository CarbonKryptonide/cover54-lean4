import Cover54Corank3
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Cover54

open Finset Matrix Module
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank CoveringDesigns.SupportDimension

private theorem four_case_numbers (e p f : ℕ) (h : CorankFourCases e p f) :
    28 ≤ f ∧ (e+p=3 ∨ e+p=4) ∧ (f=28 → e=0 ∧ p=4) := by
  unfold CorankFourCases at h
  omega

private theorem corank_four_rank (r : ℕ) (h : 13-r=4) : r=9 := by omega

private theorem corank_four_tight_arithmetic (e p : ℕ) (h : e+p=4) :
    14+e+p=2*(13-4) := by omega

private theorem corank_four_slack_arithmetic (l e p : ℕ) (hl : l=14+e) (h : e+p=3) :
    l+p+1=2*9 := by omega

private theorem corank_four_slack_impossible (e p f d : ℕ) (h : CorankFourCases e p f)
    (hs : e+p=3) (hc : 40≤f+2*e+d) (hd : 3+d≤3*p) : False := by
  unfold CorankFourCases at h
  omega

private theorem tight_low_four_cap (e p f d k : ℕ) (h : CorankFourCases e p f)
    (ht : e+p=4) (hc : 40≤f+2*e+d) (hd : 2*k+d≤3*p) :
    k≤2 ∧ (f≤29 → k=0) := by
  unfold CorankFourCases at h
  omega

private theorem contained_four_card (f : ℕ) (h₁ : 28≤f) (h₂ : f≤28) : f=28 := by omega

private def weightIf {α : Type*} [DecidableEq α] (a b i j : α) : ℕ :=
  if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1 else 0

private theorem weightIf_symm {α : Type*} [DecidableEq α] (a b i j : α) :
    weightIf a b i j = weightIf a b j i := by
  unfold weightIf
  simp only [show (i=a ∧ j=b ∨ i=b ∧ j=a) ↔ (j=a ∧ i=b ∨ j=b ∧ i=a) by tauto]

private theorem weightIf_swap {α : Type*} [DecidableEq α] (a b i j : α) :
    weightIf a b i j = weightIf b a i j := by simp [weightIf,or_comm]

private theorem weightIf_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (a b i j : Fin n) :
    weightIf (π a) (π b) (π i) (π j) = weightIf a b i j := by
  simp [weightIf,π.injective.eq_iff]

private def positivePairs {n : ℕ} (w : Fin n → Fin n → ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun x => x.1<x.2 ∧ 0<w x.1 x.2)

private theorem weight_reconstruct {n : ℕ} (w : Fin n → Fin n → ℕ)
    (hw : ∀ i j, w i j = w j i) (i j : Fin n) (hne : i≠j) :
    w i j = ∑ p ∈ positivePairs w, w p.1 p.2 * weightIf p.1 p.2 i j := by
  classical
  have upper (a b : Fin n) (hab : a<b) :
      w a b = ∑ p ∈ positivePairs w, w p.1 p.2 * weightIf p.1 p.2 a b := by
    by_cases hpos : 0 < w a b
    · have hmem : (a,b) ∈ positivePairs w := mem_filter.mpr ⟨mem_univ _,hab,hpos⟩
      rw [sum_eq_single_of_mem (a,b) hmem]
      · simp [weightIf]
      · intro p hp hne
        have hp' : p.1 < p.2 := (mem_filter.mp hp).2.1
        have hn : ¬ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
          rintro (⟨he,hf⟩ | ⟨he,hf⟩)
          · exact hne (Prod.ext he.symm hf.symm)
          · exact (not_lt_of_ge hp'.le) (by simpa only [he,hf] using hab)
        simp [weightIf,hn]
    · have hz : w a b = 0 := Nat.eq_zero_of_not_pos hpos
      rw [hz]
      symm
      apply sum_eq_zero
      intro p hp
      have hp' : p.1 < p.2 := (mem_filter.mp hp).2.1
      have hn : ¬ ((a=p.1 ∧ b=p.2) ∨ (a=p.2 ∧ b=p.1)) := by
        rintro (⟨he,hf⟩ | ⟨he,hf⟩)
        · apply hpos
          rw [he,hf]
          exact (mem_filter.mp hp).2.2
        · exact (not_lt_of_ge hp'.le) (by simpa only [he,hf] using hab)
      simp [weightIf,hn]
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact upper _ _ hl
  · rw [hw i j, upper _ _ hl]
    exact sum_congr rfl (fun p _ => by rw [weightIf_symm p.1 p.2 j i])

private theorem positivePairs_budget {n : ℕ} (w : Fin n → Fin n → ℕ)
    (h : (∑ i, ∑ j, if i<j then w i j else 0) ≤ 2) :
    (positivePairs w).card ≤ 2 ∧
      (∑ p ∈ positivePairs w, w p.1 p.2) ≤ 2 := by
  let T := positivePairs w
  let U := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have hs : (∑ p ∈ U, w p.1 p.2) ≤ 2 := by
    simpa [U,sum_filter,Fintype.sum_prod_type] using h
  have he : T ⊆ U := fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  have hc : (∑ p ∈ T, w p.1 p.2) ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => Nat.zero_le _)).trans hs
  have hcount := sum_le_sum (s := T) (f := fun _ => (1 : ℕ))
    (fun p hp => (mem_filter.mp hp).2.2)
  exact ⟨(by simpa using hcount.trans hc),hc⟩

private theorem split_count_two (n : ℕ) (h : n≤2) :
    n=0 ∨ n=1 ∨ n=2 := by omega

private theorem weight_one_or_two (w : ℕ) (ha : 0<w) (hb : w≤2) :
    w=1 ∨ w=2 := by omega

private theorem weights_both_one (w v : ℕ) (ha : 0<w) (hb : 0<v) (hc : w+v≤2) :
    w=1 ∧ v=1 := by omega

private theorem perm_two_fin {n : ℕ} (hm : 2≤n) (a b : Fin n) (hne : a≠b) :
    ∃ π : Equiv.Perm (Fin n),
      π (Fin.castLE hm (0 : Fin 2))=a ∧ π (Fin.castLE hm (1 : Fin 2))=b := by
  let f : Fin 2 → Fin n := ![a,b]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm hne]
  obtain ⟨π,hπ⟩ := exists_perm_extending hm f hi
  exact ⟨π,hπ 0,hπ 1⟩

private theorem perm_three_fin {n : ℕ} (hm : 3≤n) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ π : Equiv.Perm (Fin n), π (Fin.castLE hm (0 : Fin 3))=a ∧
      π (Fin.castLE hm (1 : Fin 3))=b ∧ π (Fin.castLE hm (2 : Fin 3))=c := by
  let f : Fin 3 → Fin n := ![a,b,c]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  obtain ⟨π,hπ⟩ := exists_perm_extending hm f hi
  exact ⟨π,hπ 0,hπ 1,hπ 2⟩

private theorem perm_four_fin {n : ℕ} (hm : 4≤n) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    ∃ π : Equiv.Perm (Fin n), π (Fin.castLE hm (0 : Fin 4))=a ∧
      π (Fin.castLE hm (1 : Fin 4))=b ∧ π (Fin.castLE hm (2 : Fin 4))=c ∧
      π (Fin.castLE hm (3 : Fin 4))=d := by
  let f : Fin 4 → Fin n := ![a,b,c,d]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [f,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
  obtain ⟨π,hπ⟩ := exists_perm_extending hm f hi
  exact ⟨π,hπ 0,hπ 1,hπ 2,hπ 3⟩

private def lowFourProfile : GramProfile → Prop
  | .corankFour | .corankFourEdge | .corankFourDouble | .corankFourAdjacent
  | .corankFourDisjoint => True
  | _ => False

private theorem four_low_cast_inj {i j : Fin 9} :
    i.castAdd 4 = j.castAdd 4 ↔ i=j := by
  constructor
  · intro h
    exact Fin.ext (show i.val=j.val from congrArg (fun k : Fin 13 => k.val) h)
  · exact congrArg (Fin.castAdd 4)

private theorem four_weight_cast (a b i j : Fin 9) :
    (weightIf a b i j : ℤ) =
      GramProfile.edgeAt (a.castAdd 4) (b.castAdd 4) (i.castAdd 4) (j.castAdd 4) := by
  simp only [weightIf,GramProfile.edgeAt,four_low_cast_inj,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem low_four_relabel (w : Fin 9 → Fin 9 → ℕ) (hsym : ∀ i j, w i j=w j i)
    (h : (∑ i, ∑ j, if i<j then w i j else 0) ≤ 2) :
    ∃ p : GramProfile, lowFourProfile p ∧ ∃ π : Equiv.Perm (Fin 9),
      ∀ i j, i≠j → (w (π i) (π j) : ℤ) = p.excess (i.castAdd 4) (j.castAdd 4) := by
  classical
  let T := positivePairs w
  have ⟨hT,hTot⟩ := positivePairs_budget w h
  change T.card ≤ 2 at hT
  change (∑ p ∈ T, w p.1 p.2) ≤ 2 at hTot
  have hW (i j : Fin 9) (hne : i≠j) :
      w i j = ∑ p ∈ T, w p.1 p.2 * weightIf p.1 p.2 i j :=
    weight_reconstruct w hsym i j hne
  have adjacent (a b c : Fin 9) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
      (hw : ∀ i j, i≠j → w i j=weightIf a b i j + weightIf a c i j) :
      ∃ p : GramProfile, lowFourProfile p ∧ ∃ π : Equiv.Perm (Fin 9),
        ∀ i j, i≠j → (w (π i) (π j) : ℤ)=p.excess (i.castAdd 4) (j.castAdd 4) := by
    obtain ⟨π,h₀,h₁,h₂⟩ := perm_three_fin (by decide : 3≤9) a b c hab hac hbc
    have h₀' : π 0 = a := h₀
    have h₁' : π 1 = b := h₁
    have h₂' : π 2 = c := h₂
    refine ⟨.corankFourAdjacent, trivial, π, ?_⟩
    intro i j hne
    rw [hw _ _ (fun e => hne (π.injective e)), ← h₀', ← h₁', ← h₂',
      weightIf_comp,weightIf_comp,Nat.cast_add,four_weight_cast,four_weight_cast]
    rfl
  rcases split_count_two _ hT with h0 | h1 | h2
  · refine ⟨.corankFour,trivial,Equiv.refl _,?_⟩
    intro i j hij
    rw [Equiv.refl_apply,Equiv.refl_apply,hW i j hij,card_eq_zero.mp h0,sum_empty]
    rfl
  · obtain ⟨⟨a,b⟩,hT'⟩ := card_eq_one.mp h1
    have he : (a,b) ∈ T := hT'.symm ▸ mem_singleton_self (a,b)
    have hab : a<b := (mem_filter.mp he).2.1
    have hv : 0<w a b := (mem_filter.mp he).2.2
    rw [hT',sum_singleton] at hTot
    have hw (i j : Fin 9) (hne : i≠j) :
        w i j = w a b * weightIf a b i j := by rw [hW i j hne,hT',sum_singleton]
    obtain ⟨π,ha,hb⟩ := perm_two_fin (by decide : 2≤9) a b (ne_of_lt hab)
    have ha' : π 0 = a := ha
    have hb' : π 1 = b := hb
    rcases weight_one_or_two _ hv hTot with heq | heq
    · refine ⟨.corankFourEdge,trivial,π,?_⟩
      intro i j hne
      rw [hw _ _ (fun e => hne (π.injective e)),heq,one_mul,← ha',← hb',weightIf_comp,four_weight_cast]
      rfl
    · refine ⟨.corankFourDouble,trivial,π,?_⟩
      intro i j hne
      rw [hw _ _ (fun e => hne (π.injective e)),heq,← ha',← hb',weightIf_comp,Nat.cast_mul,
        four_weight_cast]
      rfl
  · obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,hT'⟩ := card_eq_two.mp h2
    have ha : (a,b) ∈ T := hT'.symm ▸ mem_insert_self (a,b) {(c,d)}
    have hc : (c,d) ∈ T := hT'.symm ▸ mem_insert_of_mem (mem_singleton_self (c,d))
    have hab : a<b := (mem_filter.mp ha).2.1
    have hcd : c<d := (mem_filter.mp hc).2.1
    rw [hT',sum_insert (not_mem_singleton.mpr hne),sum_singleton] at hTot
    obtain ⟨h₁,h₂⟩ := weights_both_one _ _ (mem_filter.mp ha).2.2 (mem_filter.mp hc).2.2 hTot
    have hex (i j : Fin 9) (hij : i≠j) :
        w i j = weightIf a b i j + weightIf c d i j := by
      rw [hW i j hij,hT',sum_insert (not_mem_singleton.mpr hne),sum_singleton]
      simp [h₁,h₂]
    by_cases hac : a=c
    · subst c
      exact adjacent a b d (ne_of_lt hab) (ne_of_lt hcd)
        (fun he => hne (Prod.ext rfl he)) hex
    by_cases had : a=d
    · subst d
      apply adjacent a b c (ne_of_lt hab) (ne_of_gt hcd) (ne_of_gt (hcd.trans hab))
      intro i j hij
      rw [hex i j hij,weightIf_swap c a i j]
    by_cases hbc : b=c
    · subst c
      apply adjacent b a d (ne_of_gt hab) (ne_of_lt hcd) (ne_of_lt (hab.trans hcd))
      intro i j hij
      rw [hex i j hij,weightIf_swap a b i j]
    by_cases hbd : b=d
    · subst d
      apply adjacent b a c (ne_of_gt hab) (ne_of_gt hcd) hac
      intro i j hij
      rw [hex i j hij,weightIf_swap a b i j,weightIf_swap c b i j]
    obtain ⟨π,h₀,h₁,h₂,h₃⟩ := perm_four_fin (by decide : 4≤9) a b c d
      (ne_of_lt hab) hac had hbc hbd (ne_of_lt hcd)
    have h₀' : π 0=a := h₀
    have h₁' : π 1=b := h₁
    have h₂' : π 2=c := h₂
    have h₃' : π 3=d := h₃
    refine ⟨.corankFourDisjoint,trivial,π,?_⟩
    intro i j hij
    rw [hex _ _ (fun e => hij (π.injective e)),← h₀',← h₁',← h₂',← h₃',
      weightIf_comp,weightIf_comp,Nat.cast_add,four_weight_cast,four_weight_cast]
    rfl

private theorem four_complement_cap (g : Fin 4 → ℕ) (hg : ∀ i, g i≤8)
    (T : Finset (Fin 4)) :
    (∑ i, g i) ≤ (∑ i ∈ T, g i) + (4-T.card)*8 := by
  classical
  have hs : ((univ : Finset (Fin 4)) \ T).card = 4 - T.card := by
    have hc := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ,Fintype.card_fin] at hc
    exact Nat.eq_sub_of_add_eq hc
  have hsum := sum_le_sum (s := (univ : Finset (Fin 4)) \ T)
    (g := fun _ => (8 : ℕ)) (fun i _ => hg i)
  rw [sum_const,Nat.nsmul_eq_mul,hs] at hsum
  rw [← sum_sdiff (f := g) (subset_univ T)]
  exact add_le_add_right hsum _ |>.trans_eq (Nat.add_comm _ _)

private theorem four_pair_budget (g : Fin 4 → ℕ) (w : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i, (∑ j, g j*w i j)≤34) (hdiag : ∀ i, w i i=4)
    {i j : Fin 4} (hne : i≠j) : 4*g i + g j*w i j≤34 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun k => g k*w i k)
    (subset_univ ({i,j} : Finset (Fin 4))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (not_mem_singleton.mpr hne),sum_singleton,hdiag,Nat.mul_comm (g i) 4] at h
  exact h.trans (hrow i)

private theorem four_trip_budget (g : Fin 4 → ℕ) (w : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i, (∑ j, g j*w i j)≤34) (hdiag : ∀ i, w i i=4)
    {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    4*g i + g j*w i j + g k*w i k≤34 := by
  have hni : i ∉ ({j,k} : Finset (Fin 4)) := by simp [hij,hik]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => g j*w i j)
    (subset_univ ({i,j,k} : Finset (Fin 4))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hni,sum_insert (not_mem_singleton.mpr hjk),sum_singleton,hdiag,
    Nat.mul_comm (g i) 4,← Nat.add_assoc] at h
  exact h.trans (hrow i)

private theorem high_pair_scalar (a b f w : ℕ)
    (hf : 28≤f) (ht : f≤a+b+16) (hp : 0<w)
    (ha : 4*a+b*w≤34) (hb : 4*b+a*w≤34) :
    w=1 ∧ a+b≤13 ∧ f≤29 := by
  have hp1 : 1≤w := hp
  have ha1 : a≤a*w := by simpa using Nat.mul_le_mul_left a hp1
  have hb1 : b≤b*w := by simpa using Nat.mul_le_mul_left b hp1
  have hw : w=1 := by
    by_contra hn
    have hw2 : 2≤w := by omega
    have ha2 : a*2≤a*w := Nat.mul_le_mul_left a hw2
    have hb2 : b*2≤b*w := Nat.mul_le_mul_left b hw2
    omega
  exact ⟨hw,by omega,by omega⟩

private theorem high_adjacent_scalar (a b c f w v : ℕ)
    (_hb : b≤8) (hc : c≤8) (hf : 28≤f) (ht : f≤a+b+c+8)
    (hw : w=1) (hv : v=1) (hs : 4*a+b*w+c*v≤34) (hr : 4*b+a*w≤34) :
    False := by simp only [hw,hv,Nat.mul_one] at hs hr; omega

private theorem high_disjoint_scalar (a b c d f : ℕ)
    (hab : a+b≤13) (hcd : c+d≤13) (hf : 28≤f) (hF : f≤a+b+(c+d)) :
    False := by omega

private theorem high_profiles (g : Fin 4 → ℕ) (w : Fin 4 → Fin 4 → ℕ)
    (hg : ∀ i, g i≤8) (hf : 28 ≤ ∑ i, g i) (hdiag : ∀ i, w i i=4)
    (hsym : ∀ i j, w i j=w j i) (hrow : ∀ i, (∑ j, g j*w i j)≤34) :
    (∀ i j, i≠j → w i j=0) ∨
      ((∑ i, g i)≤29 ∧ ∃ a b, a≠b ∧ ∀ i j, i≠j → w i j=weightIf a b i j) := by
  classical
  have hup (i j : Fin 4) (hij : i≠j) (hp : 0<w i j) :
      w i j=1 ∧ g i+g j≤13 ∧ (∑ k, g k)≤29 := by
    have hc := four_complement_cap g hg {i,j}
    rw [card_pair hij,sum_insert (not_mem_singleton.mpr hij),sum_singleton] at hc
    have h₁ := four_pair_budget g w hrow hdiag hij
    have h₂ := four_pair_budget g w hrow hdiag (Ne.symm hij)
    rw [hsym j i] at h₂
    exact high_pair_scalar _ _ _ _ hf hc hp h₁ h₂
  have hnotAdj (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
      (h₁ : 0<w i j) (h₂ : 0<w i k) : False := by
    have hni : i ∉ ({j,k} : Finset (Fin 4)) := by simp [hij,hik]
    have hcap := four_complement_cap g hg {i,j,k}
    rw [card_insert_of_not_mem hni,card_pair hjk,sum_insert hni,
      sum_insert (not_mem_singleton.mpr hjk),sum_singleton,← Nat.add_assoc] at hcap
    have hp := four_pair_budget g w hrow hdiag (Ne.symm hij)
    rw [hsym j i] at hp
    exact high_adjacent_scalar _ _ _ _ _ _ (hg j) (hg k) hf hcap
      (hup i j hij h₁).1 (hup i k hik h₂).1 (four_trip_budget g w hrow hdiag hij hik hjk) hp
  have hnotDis (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l)
      (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (h₁ : 0<w i j) (h₂ : 0<w k l) : False := by
    have hd : Disjoint ({i,j} : Finset (Fin 4)) {k,l} := by
      simp [Finset.disjoint_left,hik,hil,hjk,hjl]
    have hc : ({i,j} : Finset (Fin 4)) ∪ {k,l} = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint hd,card_pair hij,card_pair hkl,Fintype.card_fin]
    have hsum : (∑ x, g x) = g i+g j+(g k+g l) := by
      rw [← hc,sum_union hd,sum_insert (not_mem_singleton.mpr hij),sum_singleton,
        sum_insert (not_mem_singleton.mpr hkl),sum_singleton]
    exact high_disjoint_scalar _ _ _ _ _ (hup i j hij h₁).2.1
      (hup k l hkl h₂).2.1 hf hsum.le
  by_cases he : ∃ i j, i≠j ∧ 0<w i j
  · obtain ⟨a,b,hab,hpos⟩ := he
    have h' := hup a b hab hpos
    refine Or.inr ⟨h'.2.2,a,b,hab,?_⟩
    intro i j hij
    by_cases h₁ : i=a ∧ j=b
    · rcases h₁ with ⟨rfl,rfl⟩
      simpa [weightIf,hab] using h'.1
    by_cases h₂ : i=b ∧ j=a
    · rcases h₂ with ⟨rfl,rfl⟩
      simpa [weightIf,Ne.symm hij] using (hsym i j).trans h'.1
    rw [weightIf,if_neg (not_or.mpr ⟨h₁,h₂⟩)]
    apply Nat.eq_zero_of_not_pos
    intro hp
    by_cases hia : i=a
    · subst i
      exact hnotAdj a b j hab hij (fun e => h₁ ⟨rfl,e.symm⟩) hpos hp
    by_cases hib : i=b
    · subst i
      exact hnotAdj b a j (Ne.symm hab) hij (fun e => h₂ ⟨rfl,e.symm⟩)
        (by simpa only [hsym b a] using hpos) hp
    by_cases hja : j=a
    · subst j
      exact hnotAdj a b i hab (Ne.symm hij) (Ne.symm hib) hpos (by rwa [hsym a i])
    by_cases hjb : j=b
    · subst j
      exact hnotAdj b a i (Ne.symm hab) (Ne.symm hij) (Ne.symm hia)
        (by rwa [hsym b a]) (by rwa [hsym b i])
    exact hnotDis a b i j hab (Ne.symm hia) (Ne.symm hja) (Ne.symm hib) (Ne.symm hjb) hij hpos hp
  · exact Or.inl fun i j hij => Nat.eq_zero_of_not_pos (fun hp => he ⟨i,j,hij,hp⟩)

private theorem lowFour_metadata (p : GramProfile) (hp : lowFourProfile p) :
    p.lowCount=9 ∧ (∀ i j : Fin 4, p.excess (i.natAdd 9) (j.natAdd 9)=0) ∧
      (∀ (i : Fin 9) (j : Fin 4), p.excess (i.castAdd 4) (j.natAdd 9)=0 ∧
        p.excess (j.natAdd 9) (i.castAdd 4)=0) := by
  cases p <;> simp [lowFourProfile] at hp <;> decide

private theorem zero_total_weights {n : ℕ} (w : Fin n → Fin n → ℕ)
    (hs : ∀ i j, w i j=w j i) (h : (∑ i,∑ j, if i<j then w i j else 0)=0)
    (i j : Fin n) (hne : i≠j) : w i j=0 := by
  have hu (i j : Fin n) (hij : i<j) : w i j=0 := by
    have h₁ := single_le_sum (s := (univ : Finset (Fin n)))
      (f := fun j => if i<j then w i j else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h₂ := single_le_sum (s := (univ : Finset (Fin n)))
      (f := fun i => ∑ j, if i<j then w i j else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [if_pos hij] at h₁
    change (∑ j, if i<j then w i j else 0) ≤ (∑ i,∑ j,if i<j then w i j else 0) at h₂
    rw [h] at h₂
    exact Nat.eq_zero_of_le_zero (h₁.trans h₂)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact hu i j hl
  · exact (hs i j).trans (hu j i hl)

/-- The no-common-block branch has four regular supports. The exact
excess budgets allow at most two low edges, or a single high edge. -/
private theorem no_corank_four_separate (B : Blocks) (h : CoverData B) (hu : corank B=4)
    (hc : CorankFourCases (eta B 6) (positiveCount B 6 3) (regular B).card)
    (hf : 28≤(regular B).card) (ht : eta B 6+positiveCount B 6 3=4)
    (hn : ¬ ∃ i, regular B ⊆ B i) : False := by
  classical
  let F := regular B
  let S := F.image (row B)
  have hdim := regular_dimension B h
  rw [hu] at hdim
  have hnF : F.Nonempty := card_pos.mp ((by decide : 0<28).trans_le hf)
  have hS : S.card=4 :=
    (boundary_supports B F hnF (by decide : 1≤3) (by decide) h.covers hdim hn).1
  have hr := tight_rank_eq B h hu (corank_four_tight_arithmetic _ _ ht)
  have hLc : 9≤(lowSupports B).card :=
    (corank_four_rank _ hu).symm.le.trans (low_supports_rank B)
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hLc
  let eL : Fin 9 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hTc)).symm
  let eH : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  have chooseLow (i : Fin 9) : ∃ x : LowSix B, lowRow B x=(eL i).val := by
    obtain ⟨x,_,he⟩ := mem_image.mp (hT (eL i).property)
    exact ⟨x,he⟩
  have chooseHigh (i : Fin 4) : ∃ x ∈ F, row B x=(eH i).val := mem_image.mp (eH i).property
  choose L hL using chooseLow
  choose H hH hHrow using chooseHigh
  have hLinj : Function.Injective (lowRow B ∘ L) := fun a b he =>
    eL.injective (Subtype.ext ((hL a).symm.trans (he.trans (hL b))))
  have hLne (i j : Fin 9) (hne : i≠j) : (L i).val ≠ (L j).val :=
    fun e => hne (hLinj (congrArg (lowRow B) (Subtype.ext e)))
  have hHne (i j : Fin 4) (hne : i≠j) : H i ≠ H j :=
    fun e => hne (eH.injective (Subtype.ext ((hHrow i).symm.trans
      ((congrArg (row B) e).trans (hHrow j)))))
  let wL (i j : Fin 9) := excess B 3 (L i).val (L j).val
  let wH (i j : Fin 4) := indexedSubsetDegree B {H i,H j}-3
  let g (i : Fin 4) := (regularFibre B (eH i).val).card
  have hgs : (∑ i, g i)=F.card := indexed_fibre_card_sum B eH
  have hg (i : Fin 4) : g i≤8 := regular_fibre_le B h _ (eH i).property
  have hLsym (i j : Fin 9) : wL i j=wL j i := by
    simp [wL,excess,eq_comm,BoundaryIncidence.pair_comm]
  have hHsym (i j : Fin 4) : wH i j=wH j i := by
    simp only [wH,BoundaryIncidence.pair_comm B (H i) (H j)]
  have hHdiag (i : Fin 4) : wH i i=4 := by
    simp [wH,pair_self,regular_degree B 6 3 (hH i)]
  have hHbudget (i : Fin 4) : (∑ j, g j*wH i j)≤34 := by
    let rep (r : Fin 13 → ℝ) := if hmem : r ∈ S then H (eH.symm ⟨r,hmem⟩) else 0
    have rep_row (r) (hmem : r∈S) : row B (rep r)=r := by
      simp only [rep,dif_pos hmem,hHrow,Equiv.apply_symm_apply]
    have hc' := regular_fibre_charge B h (hH i) S rep rep_row
    let f (r : Fin 13 → ℝ) := (regularFibre B r).card * (indexedSubsetDegree B {H i,rep r}-3)
    have hs' : (∑ r ∈ S, f r)≤34 := hc'
    have hh := Equiv.sum_comp eH (fun y => f y.val)
    rw [show (∑ y : ↥S, f y.val) = ∑ r ∈ S, f r from sum_coe_sort S f] at hh
    rw [← hh] at hs'
    have rep_H (j : Fin 4) : rep (eH j).val=H j := by
      simp only [rep,dif_pos (eH j).property,Subtype.coe_eta,Equiv.symm_apply_apply]
    simpa only [f,g,wH,rep_H] using hs'
  have hLbudget := tight_low_four_cap _ _ _ _ _ hc ht (deficit_charge B h)
    (low_representative_weight_bound B h hr L hLinj)
  have hLmul (i j : Fin 9) (hne : i≠j) :
      (indexedSubsetDegree B {(L i).val,(L j).val} : ℤ) = 3 + (wL i j : ℤ) :=
    pair_cast_from_excess _ _ (h.pair _ _ (hLne i j hne)) (if_neg (hLne i j hne)).symm
  have hHmul (i j : Fin 4) (hne : i≠j) :
      (indexedSubsetDegree B {H i,H j} : ℤ) = 3 + (wH i j : ℤ) :=
    pair_cast_from_excess _ _ (h.pair _ _ (hHne i j hne)) rfl
  have hf' : 28≤∑ i, g i := hgs.symm ▸ hf
  rcases high_profiles g wH hg hf' hHdiag hHsym hHbudget with hzero | ⟨hcap,a,b,hab,hw⟩
  · obtain ⟨p,hp,π,hπ⟩ := low_four_relabel wL hLsym hLbudget.1
    obtain ⟨hm,hh,hcross⟩ := lowFour_metadata p hp
    apply GramProfile.no_low_high_gram p B (by decide : 9+4=13) hm (L ∘ π) H hH
    · intro i j hne
      exact (hLmul (π i) (π j) (fun he => hne (π.injective he))).trans
        (congrArg (fun z : ℤ => 3+z) (hπ i j hne))
    · intro i j hne
      simpa [hzero i j hne,hh] using hHmul i j hne
    · exact fun i j => (hcross i j).1
    · exact fun i j => (hcross i j).2
  · have hLtot : (∑ i,∑ j,if i<j then wL i j else 0)=0 :=
      hLbudget.2 (hgs ▸ hcap)
    obtain ⟨π,hπ₀,hπ₁⟩ := perm_two_fin (by decide : 2≤4) a b hab
    have ha : π 0=a := hπ₀
    have hb : π 1=b := hπ₁
    have h9 : ∀ i : Fin 4, i.natAdd 9 = (9 : Fin 13) ↔ i=0 := by decide
    have h10 : ∀ i : Fin 4, i.natAdd 9 = (10 : Fin 13) ↔ i=1 := by decide
    have hL9 : ∀ i : Fin 9, i.castAdd 4 ≠ (9 : Fin 13) := by decide
    have hL10 : ∀ i : Fin 9, i.castAdd 4 ≠ (10 : Fin 13) := by decide
    apply GramProfile.no_low_high_gram .corankFourHigh B (by decide : 9+4=13) rfl
      L (H ∘ π) (fun i => hH (π i))
    · intro i j hne
      simpa [GramProfile.excess,GramProfile.edgeAt,hL9,hL10,
        zero_total_weights wL hLsym hLtot i j hne] using hLmul i j hne
    · intro i j hne
      have hne' : π i≠π j := fun he => hne (π.injective he)
      have hh := hHmul (π i) (π j) hne'
      rw [hw _ _ hne',← ha,← hb,weightIf_comp] at hh
      simpa only [Function.comp_apply,GramProfile.excess,GramProfile.edgeAt,Fin.cast_refl,id_eq,
        h9,h10,weightIf,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hh
    · intro i j
      simp [GramProfile.excess,GramProfile.edgeAt,hL9,hL10]
    · intro i j
      simp [GramProfile.excess,GramProfile.edgeAt,hL9,hL10]

private theorem no_corank_four_slack (B : Blocks) (h : CoverData B) (hu : corank B=4)
    (hc : CorankFourCases (eta B 6) (positiveCount B 6 3) (regular B).card)
    (he : eta B 6+positiveCount B 6 3=3) : False := by
  have hs := corank_four_slack_arithmetic _ _ _ (low_card B h) he
  have hr : (incidence B 6).rank=9 := corank_four_rank _ hu
  rw [← hr] at hs
  exact corank_four_slack_impossible _ _ _ _ hc he (deficit_charge B h)
    (deficit_sum_le_of_slack_one B h hs)

open scoped Matrix

section CommonBlockTrace

private theorem trace_pair_inequality (a b : ℝ) : 2 * a * b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b)]

private theorem trace_double_le (a b : ℝ) (h : 2*a ≤ b+b) : a ≤ b := by
  linarith

private theorem trace_drop_dimension (n : ℕ) (h : n < 3) : n ≤ 2 := by omega

private theorem trace_center_dot_arith (m : ℝ) :
    ((m+13)/2)*0 - ((m+1)/2)*6 + (3*m+3) = 0 := by ring

private theorem trace_center_sum_arith (m : ℝ) :
    ((m+13)/2)*1 - ((m+1)/2)*13 + m*6 = 0 := by ring

private theorem trace_center_value_arith (m : ℝ) :
    ((m+13)/2)*1 - ((m+1)/2)*1 + 0 = 6 := by ring

private theorem trace_diag_sub_arith (d : ℝ) : d-4+1=d-3 := by ring

private theorem trace_centered_bilinear (a b c d : ℝ) (hb : b=4) (hc : c=4) (hd : d=4) :
    a-b-(c-d)=a-4 := by linarith

private theorem trace_dot_const_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ ((Matrix.of (fun _ _ => (1 : ℝ))) *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
  rw [← sum_mul]
  exact mul_self_nonneg _

private theorem trace_row_sum_bound {n : Type*} [Fintype n] (K : Matrix n n ℝ) (a : ℝ)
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
  have hright : (∑ i, ∑ j, K i j * (x i)^2) ≤ a * (x ⬝ᵥ x) := by
    simp only [dotProduct, ← sum_mul, mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (x i))
  have hsym : (∑ i, ∑ j, K i j * (x j)^2) = ∑ i, ∑ j, K i j * (x i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have hbound : (∑ i, ∑ j, K i j * (2 * x i * x j)) ≤
      ∑ i, ∑ j, K i j * ((x i)^2 + (x j)^2) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (trace_pair_inequality _ _) (hn i j)
  simp_rw [mul_add, sum_add_distrib] at hbound
  rw [← hleft, hsym] at hbound
  exact trace_double_le _ _ (hbound.trans (add_le_add hright hright))

private theorem trace_le_rank_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (herm : A.IsHermitian) (c : ℝ)
    (hq : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    A.trace ≤ (A.rank : ℝ) * c := by
  classical
  let U : Matrix n n ℝ := herm.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal (RCLike.ofReal ∘ herm.eigenvalues)
  have hU : star U * U = 1 := unitary.coe_star_mul_self (herm.eigenvectorUnitary)
  have htr : A.trace = ∑ i, herm.eigenvalues i := calc
    A.trace = (U * D * star U).trace := congrArg Matrix.trace herm.spectral_theorem
    _ = D.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
    _ = ∑ i, herm.eigenvalues i := by simp [D, Matrix.trace_diagonal]
  have he (i : n) : herm.eigenvalues i ≤ c := by
    let x : n → ℝ := ⇑(herm.eigenvectorBasis i)
    have hx : x ⬝ᵥ x = 1 := by
      have hi := herm.eigenvectorBasis.orthonormal.1 i
      have hn := EuclideanSpace.inner_eq_star_dotProduct
        (herm.eigenvectorBasis i) (herm.eigenvectorBasis i)
      rw [inner_self_eq_norm_sq_to_K, hi] at hn
      simpa [x, star_trivial] using hn.symm
    have hh := hq x
    rw [hx] at hh
    have hval := herm.eigenvalues_eq i
    have hs : herm.eigenvalues i = x ⬝ᵥ (A *ᵥ x) := by
      simpa [x, star_trivial] using hval
    rw [← hs, mul_one] at hh
    exact hh
  have hsum : (∑ i, herm.eigenvalues i) =
      ∑ i ∈ (univ.filter fun i => herm.eigenvalues i ≠ 0), herm.eigenvalues i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : herm.eigenvalues i = 0 <;> simp [hi]
  rw [htr, hsum]
  calc
    _ ≤ ∑ _i ∈ (univ.filter fun i => herm.eigenvalues i ≠ 0), c :=
      sum_le_sum fun i _ => he i
    _ = (A.rank : ℝ) * c := by
      rw [herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      simp [nsmul_eq_mul]

private theorem trace_dot_sum (s : Finset (Fin 13 → ℝ)) (x : Fin 13 → ℝ) :
    x ⬝ᵥ (∑ y ∈ s, y) = ∑ y ∈ s, x ⬝ᵥ y := by
  simp only [dotProduct,Finset.sum_apply,mul_sum]
  exact sum_comm

private theorem trace_low_pair (B : Blocks) (h : CoverData B)
    (ht : (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank)
    (hδ : ∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3)
    (x y : LowSix B) (hd : lowRow B x ≠ lowRow B y) :
    indexedSubsetDegree B {x.val,y.val} = 3 := by
  have hne : x ≠ y := fun e => hd (congrArg (lowRow B) e)
  have hpts : x.val ≠ y.val := fun e => hne (Subtype.ext e)
  rcases hδ x with hz | hfull
  · obtain ⟨z,_,hzr,_,hrest⟩ := tight_low_twins B h ht x hz
    exact hrest y (Ne.symm hne) (fun e => hd (by rw [e,hzr]))
  · have hb := low_weight_balance B h x
    rw [hfull,add_eq_right] at hb
    have hm := (single_le_sum (s := (univ : Finset (LowSix B)))
      (f := fun z => excess B 3 x.val z.val) (fun _ _ => Nat.zero_le _) (mem_univ y))
    rw [hb] at hm
    have hz := Nat.eq_zero_of_le_zero hm
    simp only [excess,if_neg hpts] at hz
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) (h.pair _ _ hpts)

private theorem trace_dot_unit (x : Fin 13 → ℝ) (j : Fin 13) :
    x ⬝ᵥ (Pi.single j (1 : ℝ)) = x j := by
  simp [dotProduct, Pi.single_apply, mul_ite]

private theorem trace_low_witness (B : Blocks) (h : CoverData B)
    (ht : (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank)
    (hδ : ∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3)
    (j : Fin 13) (hj : ∀ x : LowSix B, lowRow B x j=0) :
    ∃ w ∈ zeroSumKernel (centered (incidence B 6) 6), w j = 6 := by
  classical
  let S := lowSupports B
  let m : ℝ := S.card
  let s := ∑ y ∈ S, y
  let e : Fin 13 → ℝ := Pi.single j 1
  let w := ((m+13)/2) • e - ((m+1)/2) • (1 : Fin 13 → ℝ) + s
  have hscol : s j = 0 := by
    change (∑ y ∈ S, y) j = 0
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hj x
  have hsum : ∑ i, w i = 0 := by
    have hs : ∑ i, s i = m * 6 := calc
      _ = ∑ i : Fin 13, ∑ y ∈ S, y i := by simp only [s,Finset.sum_apply]
      _ = ∑ y ∈ S, ∑ i : Fin 13, y i := sum_comm
      _ = _ := by
        have h : ∀ y ∈ S, (∑ i, y i) = 6 := by
          intro y hy
          obtain ⟨x,_,rfl⟩ := mem_image.mp hy
          simpa [lowRow,low_degree] using row_sum B x.val
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      sum_add_distrib, sum_sub_distrib, mul_sum, hs]
    have hs₁ : (∑ _i : Fin 13, (1 : ℝ)) = 13 := by simp
    have hsₑ : (∑ i, e i) = (1 : ℝ) := by simp [e,Pi.single_apply]
    rw [← mul_sum, ← mul_sum, hsₑ, hs₁]
    exact trace_center_sum_arith _
  have hdot (x : LowSix B) : lowRow B x ⬝ᵥ w = 0 := by
    let r := lowRow B x
    have hr : r ∈ S := mem_image_of_mem _ (mem_univ x)
    have hsum₁ : r ⬝ᵥ (1 : Fin 13 → ℝ) = 6 := by
      simpa [r,lowRow,dotProduct,low_degree] using row_sum B x.val
    have he : r ⬝ᵥ e = 0 := (trace_dot_unit r j).trans (hj x)
    have hs : r ⬝ᵥ s = 3*m+3 := by
      have hpt (y : Fin 13 → ℝ) (hy : y ∈ S) :
          r ⬝ᵥ y = 3 + (if y = r then 3 else 0) := by
        by_cases he : y = r
        · subst y
          rw [if_pos rfl]
          change (∑ i, row B x.val i * row B x.val i) = _
          rw [row_dot,pair_self,low_degree]
          norm_num
        · obtain ⟨z,_,rfl⟩ := mem_image.mp hy
          have hp := trace_low_pair B h ht hδ x z (Ne.symm he)
          change (∑ i, row B x.val i * row B z.val i) = _
          rw [row_dot,hp,if_neg he]
          norm_num
      change r ⬝ᵥ (∑ y ∈ S, y) = _
      rw [trace_dot_sum, sum_congr rfl hpt, sum_add_distrib]
      simp [hr,m,nsmul_eq_mul,mul_comm]
    change r ⬝ᵥ w = _
    rw [show w = ((m+13)/2) • e - ((m+1)/2) • (1 : Fin 13 → ℝ) + s from rfl,
      dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,he,hsum₁,hs]
    exact trace_center_dot_arith _
  refine ⟨w, ?_, ?_⟩
  · constructor
    · change centered (incidence B 6) 6 *ᵥ w = 0
      ext x
      change (∑ i, (lowRow B x i - 6 / 13) * w i) = 0
      simp only [sub_mul,sum_sub_distrib]
      rw [← mul_sum,hsum,mul_zero,sub_zero]
      exact hdot x
    · exact hsum
  · change ((m+13)/2)*e j - ((m+1)/2)*1 + s j = 6
    rw [hscol,show e j = 1 by simp [e]]
    exact trace_center_value_arith _

private theorem trace_fixed_center_sum (j : Fin 13) :
    (∑ i, (((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) : Fin 13 → ℝ) i) = 7 := by
  classical
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← mul_sum]
  simp [Pi.add_apply,Pi.one_apply,sum_add_distrib,Pi.single_apply]
  norm_num

private theorem trace_fixed_center_eval (j : Fin 13) :
    (((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) : Fin 13 → ℝ) j = 1 := by
  norm_num [Pi.smul_apply,Pi.add_apply,Pi.one_apply,Pi.single_apply]

private theorem trace_fixed_center_dot (j : Fin 13) (x : Fin 13 → ℝ) :
    x ⬝ᵥ ((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) =
      (1/2) * ((∑ i, x i) + x j) := by
  rw [dotProduct_smul,dotProduct_add,trace_dot_unit]
  simp [dotProduct]

private theorem trace_basis_cap (B : Blocks) (h : CoverData B) (x : ↥(regular B)) :
    (∑ y : ↥(regular B), ((indexedSubsetDegree B {x.val,y.val} : ℝ) - 3)) ≤ 34 := by
  classical
  have hl (y : Pt) : 3 ≤ indexedSubsetDegree B {x.val,y} := by
    by_cases he : x.val=y
    · subst y
      rw [pair_self,regular_degree B 6 3 x.property]
      decide
    · exact h.pair _ _ he
  have hb : (∑ y ∈ regular B, (indexedSubsetDegree B {x.val,y} - 3)) ≤ 34 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (regular_pair_weight_budget B h x.property)
  rw [sum_coe_sort (regular B) (fun y => ((indexedSubsetDegree B {x.val,y} : ℝ) - 3))]
  simpa only [Nat.cast_sum,Nat.cast_sub (hl _),Nat.cast_ofNat] using
    (Nat.cast_le.mpr hb : ((∑ y ∈ regular B, (indexedSubsetDegree B {x.val,y} - 3) : ℕ) : ℝ) ≤ 34)

/-- A block covering all 28 regular rows fixes one coordinate of the
three-dimensional direction space. The centered trace is 84, above the
rank-two maximum of 68 under the row-sum bound. -/
theorem cover54_common_block_impossible (B : Blocks) (h : CoverData B)
    (hu : corank B = 4) (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 4)
    (hf : (regular B).card = 28) (j : Fin 13) (hj : regular B ⊆ B j) : False := by
  classical
  let T := centered (incidence B 6) 6
  let W := zeroSumKernel T
  let W' := W ⊓ LinearMap.ker (LinearMap.proj j)
  let g : Fin 13 → ℝ := (1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)
  let X := ↥(regular B)
  let Z : Matrix X (Fin 13) ℝ := fun x => row B x.val - g
  let A := Z * Zᵀ
  let J : Matrix X X ℝ := Matrix.of fun _ _ => 1
  let K := A + J
  have hEq : regular B = B j := eq_of_subset_of_card_le hj (by rw [hf,h.size])
  have hL (x : LowSix B) : lowRow B x j = 0 := by
    have hn : x.val ∉ regular B := by
      intro hx
      have hd := regular_degree B 6 3 hx
      rw [low_degree B 6 x] at hd
      contradiction
    have hmem : x.val ∉ B j := by rwa [← hEq]
    simp [lowRow,AffineCapacity.row,hmem]
  have ht := tight_rank_eq B h hu (by rw [he,hp])
  have hδ := deficit_tight_of_charge B h (by rw [he,hp,hf])
  obtain ⟨w,hw,hwj⟩ := trace_low_witness B h ht hδ j hL
  have hlt : W' < W := lt_of_le_of_ne inf_le_left fun hEq => by
    have hm : w ∈ W' := hEq.symm ▸ hw
    have hz : w j = 0 := hm.2
    rw [hwj] at hz
    norm_num at hz
  have hdimW : finrank ℝ W = 3 := by
    change finrank ℝ (zeroSumKernel (centered (incidence B 6) 6)) = 3
    rw [regular_difference_dimension B h,hu]
  have hdim : finrank ℝ W' ≤ 2 :=
    trace_drop_dimension _ (hdimW ▸ Submodule.finrank_lt_finrank_of_lt hlt)
  have hsumg : ∑ i, g i = 7 := trace_fixed_center_sum j
  have hgj : g j = 1 := trace_fixed_center_eval j
  have hrowj (x : X) : row B x.val j = 1 := by
    simp [AffineCapacity.row,hj x.property]
  have himg : incidence B 6 *ᵥ g = fun _ => 3 := by
    ext x
    change lowRow B x ⬝ᵥ g = 3
    change lowRow B x ⬝ᵥ ((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) = 3
    rw [trace_fixed_center_dot,hL x]
    change (1/2 : ℝ) * ((∑ i, row B x.val i) + 0) = 3
    rw [row_sum,low_degree]
    norm_num
  have hZ (x : X) : Z x ∈ W' := by
    refine ⟨?_, ?_⟩
    · apply sub_mem_zeroSumKernel T
      · change centered (incidence B 6) 6 *ᵥ row B x.val =
          centered (incidence B 6) 6 *ᵥ g
        rw [centered,sub_mulVec,sub_mulVec,regular_image B 6 3 x.property,himg]
        congr 1
        ext z
        simp only [mulVec,dotProduct,Matrix.of_apply]
        rw [← mul_sum,← mul_sum,row_sum,regular_degree B 6 3 x.property,hsumg]
        norm_num
      · rw [row_sum,regular_degree B 6 3 x.property,hsumg]
        norm_num
    · show row B x.val j - g j = 0
      rw [hrowj,hgj,sub_self]
  have hra : A.rank ≤ 2 := by
    change (Z * Zᵀ).rank ≤ 2
    rw [Matrix.rank_self_mul_transpose,Matrix.rank_eq_finrank_span_row]
    have hs : Submodule.span ℝ (Set.range Z) ≤ W' := by
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨x,rfl⟩ := hz
      exact hZ x
    exact (Submodule.finrank_mono hs).trans hdim
  have hGG : g ⬝ᵥ g = 4 := by
    change g ⬝ᵥ ((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) = 4
    rw [trace_fixed_center_dot,hsumg,hgj]
    norm_num
  have hRG (x : X) : row B x.val ⬝ᵥ g = 4 := by
    change row B x.val ⬝ᵥ ((1/2 : ℝ) • ((1 : Fin 13 → ℝ) + Pi.single j 1)) = 4
    rw [trace_fixed_center_dot,hrowj x,row_sum,regular_degree B 6 3 x.property]
    norm_num
  have hA (x y : X) : A x y = (indexedSubsetDegree B {x.val,y.val} : ℝ)-4 := by
    change (row B x.val - g) ⬝ᵥ (row B y.val - g) = _
    rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm g (row B y.val)]
    have hd : row B x.val ⬝ᵥ row B y.val = (indexedSubsetDegree B {x.val,y.val} : ℝ) :=
      row_dot B x.val y.val
    rw [hd]
    exact trace_centered_bilinear _ _ _ _ (hRG y) (hRG x) hGG
  have htr : A.trace = 84 := by
    simp only [Matrix.trace,Matrix.diag,hA,pair_self]
    simp_rw [regular_degree B 6 3 (Subtype.property _)]
    have hcard : Fintype.card X = 28 := by
      change Fintype.card (↥(regular B)) = 28
      rw [Fintype.card_coe,hf]
    norm_num [hcard,nsmul_eq_mul]
  have hK (x y : X) : K x y = (indexedSubsetDegree B {x.val,y.val} : ℝ)-3 := by
    change A x y + 1 = _
    rw [hA]
    exact trace_diag_sub_arith _
  have hnn (x y : X) : 0 ≤ K x y := by
    rw [hK]
    apply sub_nonneg.mpr
    have hm : (3 : ℕ) ≤ indexedSubsetDegree B {x.val,y.val} := by
      by_cases he : x = y
      · subst y
        rw [pair_self,regular_degree B 6 3 x.property]
        decide
      · exact h.pair _ _ (fun hp => he (Subtype.ext hp))
    exact Nat.cast_le.mpr hm
  have hsym (x y : X) : K x y = K y x := by
    rw [hK,hK,BoundaryIncidence.pair_comm]
  have hsum (x : X) : (∑ y, K x y) ≤ 34 := by
    simp only [hK]
    exact trace_basis_cap B h x
  have hq (v : X → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ 34 * (v ⬝ᵥ v) := by
    have hKv := trace_row_sum_bound K 34 hnn hsym hsum v
    change v ⬝ᵥ ((A+J) *ᵥ v) ≤ 34 * (v ⬝ᵥ v) at hKv
    rw [add_mulVec,dotProduct_add] at hKv
    exact (le_add_of_nonneg_right (trace_dot_const_nonneg v)).trans hKv
  have herm : A.IsHermitian := by
    change (Z * Zᵀ)ᴴ = Z * Zᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hb := trace_le_rank_mul A herm 34 hq
  have hr : (A.rank : ℝ) ≤ 2 := Nat.cast_le.mpr hra
  have ha := hb.trans (mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 34))
  rw [htr] at ha
  norm_num at ha

end CommonBlockTrace

/-- Close every branch of the exact corank-four table. -/
theorem no_corank_four (B : Blocks) (h : CoverData B) (hu : corank B=4)
    (hc : CorankFourCases (eta B 6) (positiveCount B 6 3) (regular B).card) : False := by
  obtain ⟨hf,hs,hboundary⟩ := four_case_numbers _ _ _ hc
  rcases hs with hs | ht
  · exact no_corank_four_slack B h hu hc hs
  · by_cases hcommon : ∃ j, regular B ⊆ B j
    · obtain ⟨j,hj⟩ := hcommon
      have hle := (card_le_card hj).trans_eq (h.size j)
      have hcard := contained_four_card _ hf hle
      obtain ⟨he,hp⟩ := hboundary hcard
      exact cover54_common_block_impossible B h hu he hp hcard j hj
    · exact no_corank_four_separate B h hu hc hf ht hcommon

end Cover54
