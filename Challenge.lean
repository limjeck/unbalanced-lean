module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Unbalanced

/-- Signed double area of the triangle with vertices p, q and r.
For distinct p and q, its sign distinguishes the two open half-planes
bounded by the line through p and q, with zero exactly on the line. -/
def orient (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Absolute difference of the two strict side counts for the line through
distinct p and q. Both counts are cast before subtraction. -/
noncomputable def imbalance (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : ℝ :=
  |((S.filter fun r => 0 < orient p q r).card : ℝ) -
    ((S.filter fun r => orient p q r < 0).card : ℝ)|

/-- Theorem 1.1 of *Everywhere unbalanced point sets in the plane*.
A single constant C works for every sufficiently large size n and every
spanned line of the chosen n-point lattice set. Here y is log₂(log₂ n). -/
theorem main_result :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          let y := Real.logb 2 (Real.logb 2 (n : ℝ))
          y - 2 * Real.logb 2 y - C ≤ imbalance S p q := by
  sorry

end Unbalanced
