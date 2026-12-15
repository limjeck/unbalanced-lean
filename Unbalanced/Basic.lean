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

end Unbalanced
