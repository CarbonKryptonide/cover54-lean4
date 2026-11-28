import Cover54Low
import Cover54Gram

namespace Cover54

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank CoveringDesigns.SupportDimension

theorem regular_support_card_le (B : Blocks) (h : CoverData B) :
    ((regular B).image (row B)).card ≤ 2 ^ (corank B - 1) := by
  classical
  obtain ⟨ht,h1,_,_⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  have hsv := binary_support_card_le (centered (incidence B 6) 6) (by decide)
    h1 (regular B) (row B) (fun x _ i => row_binary B x i) _ (7 : ℝ)
    (fun _ hy => regular_centered_image B 6 3 hy) (fun y hy => by
      rw [row_sum, regular_degree B 6 3 hy]
      norm_num)
  norm_num at ht
  simpa only [ht,Fintype.card_fin,corank] using hsv

theorem pair_eq_of_row_eq_right (B : Blocks) {x y z : Pt}
    (he : row B y = row B z) :
    indexedSubsetDegree B {x,y} = indexedSubsetDegree B {x,z} := by
  have hh := row_dot B x y
  rw [he,row_dot] at hh
  exact Nat.cast_injective hh.symm

noncomputable def regularFibre (B : Blocks) (r : Fin 13 → ℝ) : Finset Pt :=
  (regular B).filter fun x => row B x = r

theorem regular_pair_weight_budget (B : Blocks) (h : CoverData B) {x : Pt}
    (hx : x ∈ regular B) : (∑ y : Pt, (indexedSubsetDegree B {x,y} - 3)) = 34 := by
  have hl (y : Pt) : 3 ≤ indexedSubsetDegree B {x,y} := by
    by_cases he : x=y
    · subst y
      rw [pair_self,regular_degree B 6 3 hx]
      decide
    · exact h.pair _ _ he
  have hsum := sum_congr (show (univ : Finset Pt) = univ from rfl)
    (fun y _ => Nat.sub_add_cancel (hl y))
  rw [sum_add_distrib, indexed_pair_sum_of_uniform B h.size, regular_degree B 6 3 hx] at hsum
  have clear_budget (s : ℕ) (he : s+162=196) : s=34 := by omega
  apply clear_budget
  simpa using hsum

theorem regular_fibre_charge (B : Blocks) (h : CoverData B) {x : Pt}
    (hx : x ∈ regular B) (S : Finset (Fin 13 → ℝ)) (rep : (Fin 13 → ℝ) → Pt)
    (hr : ∀ r ∈ S, row B (rep r) = r) :
    (∑ r ∈ S, (regularFibre B r).card * (indexedSubsetDegree B {x,rep r} - 3)) ≤ 34 := by
  classical
  let w (y : Pt) := indexedSubsetDegree B {x,y} - 3
  have hval (r) (hmem : r ∈ S) :
      (∑ y ∈ regularFibre B r, w y) = (regularFibre B r).card * w (rep r) := by
    rw [sum_congr rfl (g := fun _ => w (rep r)) (fun y hy => by
      have he : row B y = row B (rep r) := (mem_filter.mp hy).2.trans (hr r hmem).symm
      exact congrArg (fun n : ℕ => n-3) (pair_eq_of_row_eq_right B he)),sum_const,Nat.nsmul_eq_mul]
  have hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Disjoint (regularFibre B a) (regularFibre B b) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun y hy hz => hne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  calc
    _ = ∑ r ∈ S, ∑ y ∈ regularFibre B r, w y := sum_congr rfl (fun r hr => (hval r hr).symm)
    _ = ∑ y ∈ S.biUnion (regularFibre B), w y := (sum_biUnion hd).symm
    _ ≤ ∑ y, w y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 34 := regular_pair_weight_budget B h hx

theorem regular_fibre_pair_charge (B : Blocks) (h : CoverData B) {x y : Pt}
    (hx : x ∈ regular B) (hne : row B x ≠ row B y) :
    4 * (regularFibre B (row B x)).card +
      (regularFibre B (row B y)).card * (indexedSubsetDegree B {x,y} - 3) ≤ 34 := by
  classical
  let rep (r : Fin 13 → ℝ) := if r = row B x then x else y
  have hr : ∀ r ∈ ({row B x,row B y} : Finset (Fin 13 → ℝ)), row B (rep r) = r := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hy
    · simp [rep]
    · rw [mem_singleton.mp hy]
      simp [rep, Ne.symm hne]
  have hc := regular_fibre_charge B h hx {row B x,row B y} rep hr
  rw [sum_insert (not_mem_singleton.mpr hne),sum_singleton] at hc
  simpa [rep,Ne.symm hne,pair_self,regular_degree B 6 3 hx,Nat.mul_comm] using hc

theorem regular_fibre_eq_eight (B : Blocks) (h : CoverData B) {m : ℕ}
    (hm : ((regular B).image (row B)).card = m) (hf : (regular B).card = 8*m)
    (r : Fin 13 → ℝ) (hr : r ∈ (regular B).image (row B)) :
    (regularFibre B r).card = 8 := by
  classical
  let S := (regular B).image (row B)
  have hle := regular_fibre_le B h r hr
  apply le_antisymm hle
  by_contra hnot
  have hs := sum_lt_sum (s := S) (g := fun _ => (8 : ℕ))
    (fun r hr => regular_fibre_le B h r hr)
    ⟨r, hr, lt_of_not_ge hnot⟩
  have hcard := card_eq_sum_card_image (row B) (regular B)
  change (regular B).card = (∑ r ∈ S, (regularFibre B r).card) at hcard
  change S.card = m at hm
  change (∑ r ∈ S, (regularFibre B r).card) < ∑ _r ∈ S, (8 : ℕ) at hs
  rw [← hcard,sum_const,Nat.nsmul_eq_mul,hm,Nat.mul_comm,hf] at hs
  exact (Nat.lt_irrefl _) hs

private theorem rank_eq_of_corank (r c : ℕ) (h : 13-r=c) (hc : 0<c) :
    r = 13-c := by omega

private theorem two_supports (f s : ℕ) (hf : f=16) (hs : s≤2) (h : f≤s*8) : s=2 := by omega

private theorem eight_fibre_pair (m : ℕ) (hm : 3≤m) (h : 4*8+8*(m-3)≤34) :
    m=3 := by omega

theorem no_corank_two (B : Blocks) (h : CoverData B) (hu : corank B = 2)
    (he : eta B 6 = 0) (hp : positiveCount B 6 3 = 8)
    (hf : (regular B).card = 16) : False := by
  classical
  let S := (regular B).image (row B)
  have hS : S.card = 2 := two_supports _ _ hf (by simpa [hu] using regular_support_card_le B h)
    (regular_bound_from_fibres B h)
  have hLc : 11 ≤ (lowSupports B).card :=
    (rank_eq_of_corank _ 2 hu (by decide)).symm.le.trans (low_supports_rank B)
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hLc
  let eL : Fin 11 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hTc)).symm
  let eH : Fin 2 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  have chooseLow (i : Fin 11) : ∃ x : LowSix B, lowRow B x = (eL i).val := by
    obtain ⟨x,_,hh⟩ := mem_image.mp (hT (eL i).property)
    exact ⟨x,hh⟩
  have chooseHigh (i : Fin 2) : ∃ x ∈ regular B, row B x = (eH i).val :=
    mem_image.mp (eH i).property
  choose L hL using chooseLow
  choose H hH hHr using chooseHigh
  have ht := tight_rank_eq B h hu (by rw [he,hp])
  have hδ := deficit_tight_of_charge B h (by rw [he,hp,hf])
  have hLp (i j : Fin 11) (hne : i ≠ j) :
      indexedSubsetDegree B {(L i).val,(L j).val} = 3 := by
    have hd : lowRow B (L i) ≠ lowRow B (L j) := fun e =>
      hne (eL.injective (Subtype.ext ((hL i).symm.trans (e.trans (hL j)))))
    have hneL : L i ≠ L j := fun e => hd (congrArg (lowRow B) e)
    have hpts : (L i).val ≠ (L j).val := fun e => hneL (Subtype.ext e)
    rcases hδ (L i) with hz | hfull
    · obtain ⟨y,_,hy,_,hrest⟩ := tight_low_twins B h ht (L i) hz
      exact hrest (L j) (Ne.symm hneL) (fun e => hd (by rw [e,hy]))
    · have hb := low_weight_balance B h (L i)
      rw [hfull,add_eq_right] at hb
      have hm := (single_le_sum (s := (univ : Finset (LowSix B)))
        (f := fun z => excess B 3 (L i).val z.val) (fun _ _ => Nat.zero_le _) (mem_univ (L j)))
      rw [hb] at hm
      have hz := Nat.eq_zero_of_le_zero hm
      simp only [excess,if_neg hpts] at hz
      exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) (h.pair _ _ hpts)
  have hHp (i j : Fin 2) (hne : i ≠ j) : indexedSubsetDegree B {H i,H j} = 3 := by
    have hrows : row B (H i) ≠ row B (H j) := fun e =>
      hne (eH.injective (Subtype.ext ((hHr i).symm.trans (e.trans (hHr j)))))
    have hsize (k : Fin 2) : (regularFibre B (row B (H k))).card = 8 := by
      rw [hHr k]
      exact regular_fibre_eq_eight B h hS hf _ (eH k).property
    have hbudget := regular_fibre_pair_charge B h (hH i) hrows
    rw [hsize i,hsize j] at hbudget
    exact eight_fibre_pair _ (h.pair _ _ (fun e => hrows (congrArg (row B) e))) hbudget
  let rep : Fin 13 → Pt := Fin.addCases (motive := fun _ => Pt) (fun i : Fin 11 => (L i).val) H
  have hleft (i : Fin 11) : rep (i.castAdd 2) = (L i).val := by simp [rep]
  have hright (i : Fin 2) : rep (i.natAdd 11) = H i := by simp [rep]
  have hidx (i : Fin 13) : (∃ j : Fin 11, i=j.castAdd 2) ∨ (∃ j : Fin 2, i=j.natAdd 11) :=
    Fin.addCases (motive := fun i : Fin (11+2) =>
      (∃ j : Fin 11, i=j.castAdd 2) ∨ (∃ j : Fin 2, i=j.natAdd 11))
      (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) i
  apply GramProfile.corankTwo.no_incidence_gram B rep
  · intro i
    rcases hidx i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rw [hleft,low_degree]
      simp [GramProfile.lowCount,a.isLt]
    · rw [hright,regular_degree B 6 3 (hH a)]
      simp [GramProfile.lowCount]
  · intro i j hij
    have hpair : indexedSubsetDegree B {rep i,rep j} = 3 := by
      rcases hidx i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hidx j with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · rw [hleft,hleft]
        exact hLp _ _ (fun e => hij (congrArg (Fin.castAdd 2) e))
      · rw [hleft,hright]
        exact (mem_filter.mp (hH b)).2.2 (L a)
      · rw [hright,hleft,BoundaryIncidence.pair_comm]
        exact (mem_filter.mp (hH a)).2.2 (L b)
      · rw [hright,hright]
        exact hHp _ _ (fun e => hij (congrArg (Fin.natAdd 11) e))
    simp [GramProfile.excess,hpair]

end Cover54
