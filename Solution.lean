module

public import Unbalanced

public section

namespace Unbalanced

theorem main_result :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          let y := Real.logb 2 (Real.logb 2 (n : ℝ))
          y - 2 * Real.logb 2 y - C ≤ imbalance S p q := by
  exact main_of_drawings (A := 192) (by decide) construction

end Unbalanced
