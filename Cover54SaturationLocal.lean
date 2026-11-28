import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Cover54

open Finset
open scoped BigOperators

private def endpointLoss (a : ℕ) := 182 - (27-a)*a
private def neitherLoss (a : ℕ) := 196 - (28-a)*a
private def endpointSlack (a : ℕ) := endpointLoss a + 58 - 4*a
private def neitherSlack (a : ℕ) := neitherLoss a + 60 - 4*a
private def endpointSlack3 (a : ℕ) := endpointLoss a + 43 - 3*a
private def neitherSlack3 (a : ℕ) := neitherLoss a + 44 - 3*a

private theorem endpoint_eq4 : ∀ a : Fin 27,
    endpointLoss a.val + 58 = 4*a.val + endpointSlack a.val := by decide

private theorem neither_eq4 : ∀ a : Fin 27,
    neitherLoss a.val + 60 = 4*a.val + neitherSlack a.val := by decide

private theorem endpoint_eq3 : ∀ a : Fin 27,
    endpointLoss a.val + 43 = 3*a.val + endpointSlack3 a.val := by decide

private theorem neither_eq3 : ∀ a : Fin 27,
    neitherLoss a.val + 44 = 3*a.val + neitherSlack3 a.val := by decide

private theorem endpoint_range : ∀ a : Fin 27,
    endpointSlack a.val ≤ 4 → 14 ≤ a.val ∧ a.val ≤ 17 := by decide

private theorem neither_range : ∀ a : Fin 27,
    neitherSlack3 a.val ≤ 4 → 14 ≤ a.val ∧ a.val ≤ 17 := by decide

private theorem sum_trace_identity {α : Type*} (S : Finset α)
    (a loss slack : α → ℕ) (rate base : ℕ)
    (h : ∀ i ∈ S, loss i + base = rate * a i + slack i) :
    (∑ i ∈ S, loss i) + S.card*base =
      rate * (∑ i ∈ S, a i) + ∑ i ∈ S, slack i := by
  calc
    _ = ∑ i ∈ S, (loss i + base) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      simp
    _ = ∑ i ∈ S, (rate*a i + slack i) := sum_congr rfl h
    _ = _ := by rw [sum_add_distrib, ← mul_sum]

private theorem loss_lower_numbers (e n x y l m s t : ℕ)
    (hcard : e+n=5) (htrace : 78 ≤ x+y)
    (he : l+e*58 = 4*x+s) (hn : m+n*60 = 4*y+t) :
    22 ≤ (l+m)+2*n := by omega

private theorem slack_four_numbers (e n x y l m s t : ℕ)
    (hcard : e+n=5) (htrace : 78 ≤ x+y) (hcardn : n≤3) (hloss : l+m≤20)
    (he : l+e*58 = 4*x+s) (hn : m+n*60 = 4*y+t) : s≤4 ∧ t≤4 := by omega

private theorem slack_three_numbers (e n x y l m s t : ℕ)
    (hcard : e+n=5) (htrace : 78 ≤ x+y) (hcardn : n≤3) (hloss : l+m≤20)
    (he : l+e*43 = 3*x+s) (hn : m+n*44 = 3*y+t) : t≤4 := by omega

private theorem zero_budget (z s : ℕ) (hz : 4*z≤s) (hs : s≤4) : z≤1 := by omega

/-- Lower bound for the loss carried by the five residual blocks of one
degree-six point with no saturated partner. -/
theorem local_loss_floor {α : Type*} [DecidableEq α] (E N : Finset α) (a : α → ℕ)
    (hcard : E.card+N.card=5) (ha : ∀ i ∈ E∪N, a i≤26)
    (htrace : 78 ≤ (∑ i ∈ E, a i)+(∑ i ∈ N, a i)) :
    22 ≤ ((∑ i ∈ E, endpointLoss (a i))+(∑ i ∈ N, neitherLoss (a i)))+2*N.card := by
  have he := sum_trace_identity E a (fun i => endpointLoss (a i))
    (fun i => endpointSlack (a i)) 4 58
    (fun i hi => endpoint_eq4 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_left N hi))⟩)
  have hn := sum_trace_identity N a (fun i => neitherLoss (a i))
    (fun i => neitherSlack (a i)) 4 60
    (fun i hi => neither_eq4 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_right E hi))⟩)
  exact loss_lower_numbers _ _ _ _ _ _ _ _ hcard htrace he hn

/-- All traces of a tight point lie between fourteen and seventeen.
At most one neither block uses a trace of fourteen. -/
theorem local_trace_bounds {α : Type*} [DecidableEq α] (E N : Finset α) (a : α → ℕ)
    (hcard : E.card+N.card=5) (ha : ∀ i ∈ E∪N, a i≤26)
    (htrace : 78 ≤ (∑ i ∈ E, a i)+(∑ i ∈ N, a i))
    (hN : N.card≤3)
    (hloss : (∑ i ∈ E, endpointLoss (a i))+(∑ i ∈ N, neitherLoss (a i))≤20) :
    (∀ i ∈ E∪N, 14≤a i ∧ a i≤17) ∧ (N.filter (fun i => a i=14)).card≤1 := by
  have he4 := sum_trace_identity E a (fun i => endpointLoss (a i))
    (fun i => endpointSlack (a i)) 4 58
    (fun i hi => endpoint_eq4 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_left N hi))⟩)
  have hn4 := sum_trace_identity N a (fun i => neitherLoss (a i))
    (fun i => neitherSlack (a i)) 4 60
    (fun i hi => neither_eq4 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_right E hi))⟩)
  have he3 := sum_trace_identity E a (fun i => endpointLoss (a i))
    (fun i => endpointSlack3 (a i)) 3 43
    (fun i hi => endpoint_eq3 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_left N hi))⟩)
  have hn3 := sum_trace_identity N a (fun i => neitherLoss (a i))
    (fun i => neitherSlack3 (a i)) 3 44
    (fun i hi => neither_eq3 ⟨a i, Nat.lt_succ_of_le (ha i (mem_union_right E hi))⟩)
  obtain ⟨hbE,hbN⟩ := slack_four_numbers _ _ _ _ _ _ _ _ hcard htrace hN hloss he4 hn4
  have hbN3 := slack_three_numbers _ _ _ _ _ _ _ _ hcard htrace hN hloss he3 hn3
  constructor
  · intro i hi
    rcases mem_union.mp hi with hiE | hiN
    · have he := single_le_sum (f := fun j => endpointSlack (a j)) (fun _ _ => Nat.zero_le _) hiE
      exact endpoint_range ⟨a i, Nat.lt_succ_of_le (ha i hi)⟩ (he.trans hbE)
    · have hn := single_le_sum (f := fun j => neitherSlack3 (a j)) (fun _ _ => Nat.zero_le _) hiN
      exact neither_range ⟨a i, Nat.lt_succ_of_le (ha i hi)⟩ (hn.trans hbN3)
  · let Z := N.filter (fun i => a i=14)
    have hsum : (∑ i ∈ Z, neitherSlack (a i)) = 4*Z.card := by
      calc
        _ = ∑ _i ∈ Z, (4 : ℕ) := by
          apply sum_congr rfl
          intro i hi
          have h14 := (mem_filter.mp hi).2
          rw [h14]
          decide
        _ = _ := by
          rw [sum_const, nsmul_eq_mul]
          simp [Nat.mul_comm]
    have hs : (∑ i ∈ Z, neitherSlack (a i)) ≤ ∑ i ∈ N, neitherSlack (a i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [hsum] at hs
    exact zero_budget _ _ hs hbN

/-- Swap the sum of weighted incidences between a set of points and blocks. -/
theorem weighted_degree_sum {α : Type*} [DecidableEq α]
    (T : Finset α) (R : Finset (Finset α)) (d : Finset α → ℕ) :
    (∑ A ∈ R, (T.filter (fun z => z ∈ A)).card * d A) =
      ∑ z ∈ T, ∑ A ∈ R.filter (fun A => z ∈ A), d A := by
  symm
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp

private theorem card_filter_incidence {α : Type*}
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp

/-- Double count ordered pairs of points that share a residual block. -/
theorem square_degree_sum {α : Type*} [DecidableEq α]
    (T : Finset α) (R : Finset (Finset α)) :
    (∑ A ∈ R, ((T.filter (fun z => z ∈ A)).card)^2) =
      ∑ z ∈ T, ∑ y ∈ T,
        (((R.filter fun A => z ∈ A) ∩ (R.filter fun A => y ∈ A)).card) := by
  simp only [pow_two]
  rw [weighted_degree_sum T R (fun A => (T.filter (fun z => z ∈ A)).card)]
  apply sum_congr rfl
  intro z _
  let S := R.filter (fun A => z ∈ A)
  change (∑ A ∈ S, (T.filter fun y => y ∈ A).card) =
    ∑ y ∈ T, (S ∩ R.filter (fun A => y ∈ A)).card
  have hcard : (∑ A ∈ S, (T.filter fun y => y ∈ A).card) =
      ∑ A ∈ S, ∑ y ∈ T, if y ∈ A then (1 : ℕ) else 0 :=
    sum_congr rfl (fun A _ => card_filter_incidence T (fun y => y ∈ A))
  rw [hcard, sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter_incidence S (fun A => y ∈ A)]
  congr 1
  ext A
  simp only [S, mem_filter, mem_inter]
  tauto

end Cover54
