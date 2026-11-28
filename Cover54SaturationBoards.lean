import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

namespace Cover54

private structure ShiftCounts where
  one : ℕ
  two : ℕ
  three : ℕ

private def ShiftCounts.size (c : ShiftCounts) : ℕ :=
  c.one + c.two + c.three

private def ShiftCounts.weight (c : ShiftCounts) : ℕ :=
  c.one + 2 * c.two + 3 * c.three

private def ShiftCounts.square (c : ShiftCounts) : ℕ :=
  c.one + 4 * c.two + 9 * c.three

private def shiftCountsUpTo (k : ℕ) : List ShiftCounts :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (k+1-a)).flatMap fun b =>
      (List.range (k+1-a-b)).map fun c => ⟨a,b,c⟩

private theorem mem_shiftCountsUpTo (c : ShiftCounts) {k : ℕ} (hc : c.size ≤ k) :
    c ∈ shiftCountsUpTo k := by
  rcases c with ⟨a,b,c⟩
  change a+b+c ≤ k at hc
  unfold shiftCountsUpTo
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩⟩

private def traceBoards : List (ShiftCounts × ShiftCounts) :=
  (shiftCountsUpTo 8).flatMap fun e =>
    ((shiftCountsUpTo 3).filter fun n => decide (e.square + n.square + e.weight ≤ 20)).map
      (fun n => (e,n))

private def excludesBoard (e n : ShiftCounts) : Bool :=
  decide (56 * (e.square + n.square) < 1024 ∨ 4 * (e.weight + n.weight) < 32)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem traceBoards_checked :
    (decide (traceBoards.length = 228) &&
      traceBoards.all (fun board => excludesBoard board.1 board.2)) = true := by
  decide

private theorem count_board_bound (e n : ShiftCounts) (he : e.size ≤ 8)
    (hn : n.size ≤ 3) (hloss : e.square + n.square + e.weight ≤ 20) :
    56 * (e.square + n.square) < 1024 ∨ 4 * (e.weight + n.weight) < 32 := by
  have hmem : (e,n) ∈ traceBoards := by
    unfold traceBoards
    exact List.mem_flatMap.mpr ⟨e, mem_shiftCountsUpTo e he, List.mem_map.mpr
      ⟨n, List.mem_filter.mpr ⟨mem_shiftCountsUpTo n hn, decide_eq_true hloss⟩, rfl⟩⟩
  have hall := (Bool.and_eq_true_iff.mp traceBoards_checked).2
  have hin := List.all_eq_true.mp hall (e,n) hmem
  exact of_decide_eq_true hin

private def countShifts {α : Type*} (s : Finset α) (d : α → ℕ) : ShiftCounts :=
  ⟨(s.filter fun A => d A = 1).card,
   (s.filter fun A => d A = 2).card,
   (s.filter fun A => d A = 3).card⟩

private theorem sum_by_shifts {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ A ∈ s, d A ≤ 3) (f : ℕ → ℕ) (hzero : f 0 = 0) :
    (∑ A ∈ s, f (d A)) =
      (countShifts s d).one * f 1 + (countShifts s d).two * f 2 + (countShifts s d).three * f 3 := by
  calc
    (∑ A ∈ s, f (d A)) = ∑ A ∈ s,
        ((if d A = 1 then f 1 else 0) + (if d A = 2 then f 2 else 0) +
          (if d A = 3 then f 3 else 0)) := by
      apply Finset.sum_congr rfl
      intro A hA
      have h := hd A hA
      interval_cases hval : d A <;> simp [hval, hzero]
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_filter, countShifts,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem countShifts_size_le {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ A ∈ s, d A ≤ 3) : (countShifts s d).size ≤ s.card := by
  have h := Finset.sum_le_sum (s := s) (fun A _ =>
    show (if d A = 0 then (0 : ℕ) else 1) ≤ 1 from by split <;> decide)
  rw [sum_by_shifts s d hd (fun n => if n = 0 then 0 else 1) (by decide)] at h
  simpa [ShiftCounts.size] using h

private theorem countShifts_weight {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ A ∈ s, d A ≤ 3) : (countShifts s d).weight = ∑ A ∈ s, d A := by
  simpa [ShiftCounts.weight, Nat.mul_comm] using (sum_by_shifts s d hd id rfl).symm

private theorem countShifts_square {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ A ∈ s, d A ≤ 3) : (countShifts s d).square = ∑ A ∈ s, d A ^ 2 := by
  have h := (sum_by_shifts s d hd (fun n => n ^ 2) (by decide)).symm
  change (countShifts s d).one * 1 + (countShifts s d).two * 4 +
    (countShifts s d).three * 9 = ∑ A ∈ s, d A ^ 2 at h
  simpa only [ShiftCounts.square, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using h

/-- The displacement and occupancy sums of four degree-six points cannot fit a board. -/
theorem board_impossible {α : Type*} [DecidableEq α] (ep ne : Finset α) (d r : α → ℕ)
    (hep : ep.card = 8) (hne : ne.card = 3) (hdis : Disjoint ep ne)
    (hd : ∀ A ∈ ep ∪ ne, d A ≤ 3) (hr : ∀ A ∈ ep ∪ ne, r A ≤ 4)
    (hloss : (∑ A ∈ ep, (d A ^ 2 + d A)) + (∑ A ∈ ne, d A ^ 2) ≤ 20)
    (hweighted : 32 ≤ ∑ A ∈ ep ∪ ne, r A * d A)
    (hsquare : (∑ A ∈ ep ∪ ne, r A ^ 2) ≤ 56) : False := by
  have hdE : ∀ A ∈ ep, d A ≤ 3 := fun A hA => hd A (Finset.mem_union_left _ hA)
  have hdN : ∀ A ∈ ne, d A ≤ 3 := fun A hA => hd A (Finset.mem_union_right _ hA)
  have hE := (countShifts_size_le ep d hdE).trans hep.le
  have hN := (countShifts_size_le ne d hdN).trans hne.le
  have hl : (countShifts ep d).square + (countShifts ne d).square +
      (countShifts ep d).weight ≤ 20 := by
    rw [countShifts_square ep d hdE, countShifts_square ne d hdN, countShifts_weight ep d hdE]
    simpa only [Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm] using hloss
  rcases count_board_bound (countShifts ep d) (countShifts ne d) hE hN hl with hQ | hS
  · rw [countShifts_square ep d hdE, countShifts_square ne d hdN, ← Finset.sum_union hdis] at hQ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ep ∪ ne) r d
    apply (not_le_of_gt hQ)
    calc
      1024 = (32 : ℕ) ^ 2 := rfl
      _ ≤ (∑ A ∈ ep ∪ ne, r A * d A) ^ 2 := Nat.pow_le_pow_left hweighted 2
      _ ≤ (∑ A ∈ ep ∪ ne, r A ^ 2) * ∑ A ∈ ep ∪ ne, d A ^ 2 := hcs
      _ ≤ _ := Nat.mul_le_mul_right _ hsquare
  · rw [countShifts_weight ep d hdE, countShifts_weight ne d hdN, ← Finset.sum_union hdis] at hS
    have hterm : (∑ A ∈ ep ∪ ne, r A * d A) ≤ ∑ A ∈ ep ∪ ne, 4 * d A :=
      Finset.sum_le_sum (fun A hA => Nat.mul_le_mul_right (d A) (hr A hA))
    rw [← Finset.mul_sum] at hterm
    exact (not_le_of_gt hS) (hweighted.trans hterm)

end Cover54
