import Cover54Upper
import Cover54Corank2
import Cover54Corank3
import Cover54Corank4
import Cover54Corank5
import Cover54Corank6

open Cover54

theorem cover_54_28_3_le_14 :
    ∃ B : Fin 14 → Finset (Fin 54),
      (∀ i, (B i).card = 28) ∧
      (∀ a b c : Fin 54, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i) :=
  upper_bound

theorem cover_54_28_3_gt_13 :
    ¬ ∃ B : Fin 13 → Finset (Fin 54),
      (∀ i, (B i).card = 28) ∧
      (∀ a b c : Fin 54, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i) := by
  rintro ⟨B,hsize,hcover⟩
  have h := cover_data B hsize hcover
  rcases regular_case_split B h with
    ⟨hu,he,hp,hf⟩ | ⟨hu,hcase⟩ | ⟨hu,hcase⟩ | ⟨hu,hcase⟩ | ⟨hu,he,hp,hf⟩
  · exact no_corank_two B h hu he hp hf
  · exact no_corank_three B h hu hcase
  · exact no_corank_four B h hu hcase
  · exact no_corank_five B h hu hcase
  · exact no_corank_six B h hu he hp hf

#print axioms cover_54_28_3_le_14
#print axioms cover_54_28_3_gt_13
