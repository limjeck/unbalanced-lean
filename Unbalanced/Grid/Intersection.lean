module

public import Unbalanced.Grid.Spacing

/-!
# Rational coordinates of the concurrence points

The two unknowns in the system are the height and the transverse
displacement divided by ε. This system stays regular at ε = 0.
-/

@[expose] public section

namespace Unbalanced.Grid

/-- Two affine equations in two unknowns, with right hand sides e,f. -/
structure Lin2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ

namespace Lin2

variable (M : Lin2)

def det := M.a * M.d - M.b * M.c
def X := (M.e * M.d - M.b * M.f) / M.det
def Y := (M.a * M.f - M.e * M.c) / M.det

theorem solve (h : M.det ≠ 0) :
    M.a * M.X + M.b * M.Y = M.e ∧ M.c * M.X + M.d * M.Y = M.f := by
  unfold X Y
  constructor <;> field_simp <;> unfold det <;> ring

end Lin2

namespace Side

variable (s : Side)

def H (P : Point) := (P.x - P.z) / s.T + s.c * P.z - 1
def I (P : Point) := s.r + s.h * P.z + (1 + s.r) * s.H P

/-- The two equations for a concurrence point, written in the coordinates
of the paper after dividing the wire equation by 1 − m. -/
def Meets (p u v ε : ℚ) (P : Point) : Prop :=
  P.z - u * (P.x - P.z) - v + p * (s.I P - s.σ * ε * u * P.z) = 0 ∧
  s.H P + s.σ * ε * u * P.z = ε * (p^2/4) * (s.I P - s.σ * ε * u * P.z)

def sys (p u v ε : ℚ) : Lin2 :=
  ⟨s.den p u - p * s.σ * ε * u, ε * (p * (1 + s.r) - u * s.T),
    s.σ * u - (p^2/4) * (s.h - s.σ * ε * u), 1 - ε * (p^2/4) * (1+s.r),
    u * s.T + v - p * s.r, (p^2/4) * s.r⟩

def point (p u v ε : ℚ) : Point :=
  let M := s.sys p u v ε
  ⟨s.T + s.along * M.X + s.T * ε * M.Y, M.X⟩

def disp (p u v ε : ℚ) : ℚ := s.σ * (s.sys p u v ε).Y

variable {s} {p q u v ε : ℚ}

theorem point_H : s.H (s.point p u v ε) = ε * (s.sys p u v ε).Y := by
  have ht := s.positive.ne'
  dsimp only [point, H, along]
  field_simp
  ring

theorem meets (hd : (s.sys p u v ε).det ≠ 0) :
    s.Meets p u v ε (s.point p u v ε) := by
  obtain ⟨h₁, h₂⟩ := (s.sys p u v ε).solve hd
  rw [Meets, I, point_H]
  simp only [point, along]
  generalize (s.sys p u v ε).X = x, (s.sys p u v ε).Y = y at *
  dsimp only [sys, den] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination ε * h₂

@[simp] theorem det_zero : (s.sys p u v 0).det = s.den p u := by
  simp [sys, Lin2.det]

@[simp] theorem X_zero : (s.sys p u 0 0).X = s.z p u := by
  rw [Lin2.X, det_zero]
  simp [sys, z]

theorem disp_zero (h : s.Regular p u) : s.disp p u 0 0 = s.val p u := by
  have hh : (s.sys p u 0 0).det ≠ 0 := by rw [det_zero]; exact h.1.ne'
  have he := ((s.sys p u 0 0).solve hh).2
  rw [X_zero] at he
  unfold disp val
  generalize (s.sys p u 0 0).Y = y at *
  dsimp only [sys] at he
  linear_combination s.σ * he - u * s.z p u * s.unit

@[simp] theorem point_zero :
    s.point p u 0 0 = ⟨s.T + s.along * s.z p u, s.z p u⟩ := by
  simp [point]

/-- In time-height coordinates the support slope is reciprocal to this. -/
def axis (s : Side) (p u ε : ℚ) := s.along + s.T * ε * s.σ * s.tangent p u

@[simp] theorem axis_zero : s.axis p u 0 = s.along := by simp [axis]

theorem support {w b : ℚ} (hε : 0 < ε) (ha : s.σ * s.axis p u ε < 0)
    (hg : s.disp q w b ε < s.disp p u v ε + s.tangent p u *
      ((s.point q w b ε).z - (s.point p u v ε).z)) :
    (s.point q w b ε).z < height (s.point q w b ε).x
      (through (s.point p u v ε) (1 / s.axis p u ε)) := by
  have hx : s.axis p u ε ≠ 0 := right_ne_zero_of_mul ha.ne
  have hn := mul_neg_of_neg_of_pos ha (mul_pos s.positive hε)
  have he := mul_lt_mul_of_neg_left hg hn
  rw [height_through]
  rw [← sub_lt_iff_lt_add', one_div, inv_mul_eq_div]
  rw [← mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hx)]
  rw [sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hx]
  have coord (a t c : ℚ) : (s.point a t c ε).x =
      s.T + s.along * (s.point a t c ε).z + s.T * ε * s.σ * s.disp a t c ε := by
    dsimp only [point, disp]
    rw [← mul_assoc, mul_assoc (_ * ε), s.unit, mul_one]
  rw [coord, coord]
  unfold axis at he ⊢
  linear_combination he

end Side
end Unbalanced.Grid
