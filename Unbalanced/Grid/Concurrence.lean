module

public import Unbalanced.Grid.Affine
public import Unbalanced.Grid.Concavity

/-!
# Incidence for the common affine maps

Each pair of grid parameters defines one map, independent of the wire.
We check the two simultaneous pencil conditions by substitution.
-/

@[expose] public section

namespace Unbalanced.Grid

variable {ω a b ε r : ℚ} {w : Wire} {Q : Point}

def west (hω : 0 < ω) : Side where
  T := 1
  c := 1 + 1 / ω
  h := 1/3 - (1 + 1/ω)/2
  σ := 1
  positive := by norm_num
  unit := by norm_num
  orientation := by linarith [one_div_pos.mpr hω]

def east (ω : ℚ) : Side where
  T := 2
  c := 1/3
  h := 1 + 1/ω - 2/3
  σ := -1
  positive := by norm_num
  unit := by norm_num
  orientation := by norm_num

@[simp] theorem west_slope (hω : 0 < ω) : 1 / (west hω).along = -ω := by
  dsimp only [Side.along, west]
  rw [one_mul, show 1 - (1 + 1/ω) = -(1/ω) by ring, div_neg, one_div_one_div]

@[simp] theorem east_slope (ω : ℚ) : 1 / (east ω).along = 3 := by
  norm_num [Side.along, east]

theorem west_other (hω : 0 < ω) (Q : Point) : (west hω).I Q = (east ω).H Q := by
  dsimp only [Side.I, Side.r, Side.H, west, east]
  ring

theorem east_other (hω : 0 < ω) (Q : Point) : (east ω).I Q = (west hω).H Q := by
  dsimp only [Side.I, Side.r, Side.H, west, east]
  ring

/-- Solve X = a − ε a² Y/4 and Y = b − ε b² X/4. -/
def grid (a b ε : ℚ) : Lin2 := ⟨1, ε * (a^2/4), ε * (b^2/4), 1, a, b⟩

@[simp] theorem grid_zero (a b : ℚ) : (grid a b 0).det = 1 := by simp [grid, Lin2.det]

def affine (ω a b ε : ℚ) : Map :=
  let X := (grid a b ε).X
  let Y := (grid a b ε).Y
  ⟨X + Y/2, X/ω - Y/6, ε * (X-Y), X+Y⟩

@[simp] theorem affine_zero (ω a b : ℚ) :
    affine ω a b 0 = ⟨a + b/2, a/ω - b/6, 0, a+b⟩ := by
  simp [affine, grid, Lin2.X, Lin2.Y, Lin2.det]

theorem incident_iff (hω : 0 < ω) (hm : w.slope < 1)
    (ht : 0 < (affine ω a b ε).time w.slope) (r : ℚ) (Q : Point) :
    height Q.x ((affine ω a b ε).line r w) = Q.z ↔
      Q.z - tilt w.slope * (Q.x - Q.z) - r * offset w +
      (grid a b ε).X * ((west hω).H Q + ε * tilt w.slope * Q.z) +
      (grid a b ε).Y * ((east ω).H Q - ε * tilt w.slope * Q.z) = 0 := by
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_left ht.ne', Map.residual ht.ne']
  let f := affine ω a b ε
  have he : (f.inv Q).z - w.slope * (f.inv Q).x - r * w.intercept =
      (1 - w.slope) * (Q.z - tilt w.slope * (Q.x - Q.z) - r * offset w +
      (grid a b ε).X * ((west hω).H Q + ε * tilt w.slope * Q.z) +
      (grid a b ε).Y * ((east ω).H Q - ε * tilt w.slope * Q.z)) := by
    have hu : (1 - w.slope) * tilt w.slope = w.slope :=
      mul_div_cancel₀ _ (sub_pos.mpr hm).ne'
    have hv : (1 - w.slope) * offset w = w.intercept :=
      mul_div_cancel₀ _ (sub_pos.mpr hm).ne'
    dsimp only [f, affine, Map.inv, west, east, Side.H]
    generalize (grid a b ε).X = X, (grid a b ε).Y = Y
    linear_combination (Q.x - Q.z - ε * X * Q.z + ε * Y * Q.z) * hu + r * hv
  rw [he, mul_eq_zero_iff_left (sub_pos.mpr hm).ne']

theorem column (hω : 0 < ω) (hm : w.slope < 1) (ht : 0 < (affine ω a b ε).time w.slope)
    (hg : (grid a b ε).det ≠ 0)
    (hp : (west hω).Meets b (tilt w.slope) (r * offset w) ε Q) :
    height Q.x ((affine ω a b ε).line r w) = Q.z := by
  apply (incident_iff hω hm ht r Q).mpr
  obtain ⟨h₁, h₂⟩ := hp
  rw [west_other, show (west hω).σ = 1 from rfl, one_mul] at h₁ h₂
  have hy := ((grid a b ε).solve hg).2
  generalize (grid a b ε).X = X, (grid a b ε).Y = Y at *
  dsimp only [grid] at hy
  linear_combination h₁ + X * h₂ + ((east ω).H Q - ε * tilt w.slope * Q.z) * hy

theorem row (hω : 0 < ω) (hm : w.slope < 1) (ht : 0 < (affine ω a b ε).time w.slope)
    (hg : (grid a b ε).det ≠ 0)
    (hp : (east ω).Meets a (tilt w.slope) (r * offset w) ε Q) :
    height Q.x ((affine ω a b ε).line r w) = Q.z := by
  apply (incident_iff hω hm ht r Q).mpr
  obtain ⟨h₁, h₂⟩ := hp
  rw [east_other hω, show (east ω).σ = -1 from rfl] at h₁ h₂
  have hx := ((grid a b ε).solve hg).1
  generalize (grid a b ε).X = X, (grid a b ε).Y = Y at *
  dsimp only [grid] at hx
  linear_combination h₁ + Y * h₂ + ((west hω).H Q + ε * tilt w.slope * Q.z) * hx

end Unbalanced.Grid
