module

public import Unbalanced.Sites

/-!
# Curvature in the affine array

Use coordinates `t = x - z`, `z`. At each of W and D we take the
transverse coordinate `H = t/T + c z - 1`. The other reference form is
`r + h z + (1+r) H`. We handle the column and row calculations together
by using the signed transverse displacement `σ H / ε`.

At zero intercept and in the limit ε → 0, the displacement is a rational
function of z within each group. An exact identity for the gap to a
supporting line replaces the second-derivative test. In particular it is
strict for arbitrarily close distinct slopes.
-/

@[expose] public section

namespace Unbalanced.Grid

open Filter Finset
open scoped Topology

/-- Common parameters of a list of column or row points. -/
structure Side where
  T : ℚ
  c : ℚ
  h : ℚ
  σ : ℚ
  positive : 0 < T
  unit : σ * σ = 1
  orientation : σ * (1 - T * c) < 0

namespace Side

variable (s : Side)

def r := -s.σ * s.T / 2

def along := 1 - s.T * s.c

def den (p u : ℚ) := 1 + u * s.T * s.c + p * s.h

/-- Height in the limit of zero intercept and zero perturbation. -/
def z (p u : ℚ) := (u * s.T - p * s.r) / s.den p u

/-- Signed limiting displacement. -/
def val (p u : ℚ) :=
  s.σ * (p ^ 2 / 4) * (s.r + s.h * s.z p u) - u * s.z p u

/-- Slope in the (height, displacement) coordinates of a supporting
line for the group with parameter `p`. -/
def tangent (p u : ℚ) :=
  s.σ * (p ^ 2 / 4) * s.h - u -
    s.z p u * s.den p u / (s.T * (1 - s.c * s.z p u))

/-- The gap to the supporting line of the first point. -/
def gap (p u q v : ℚ) :=
  s.val p u + s.tangent p u * (s.z q v - s.z p u) - s.val q v

def Regular (p u : ℚ) := 0 < s.den p u ∧ 0 < 1 - s.c * s.z p u

variable {s} {p q u v : ℚ}

theorem z_mul (h : s.Regular p u) :
    s.z p u * s.den p u = u * s.T - p * s.r :=
  div_mul_cancel₀ _ h.1.ne'

theorem z_diff (hu : s.Regular p u) (hv : s.Regular p v) :
    (s.z p v - s.z p u) * s.den p u =
      (v - u) * (s.T * (1 - s.c * s.z p v)) := by
  have h₁ := z_mul hu
  have h₂ := z_mul hv
  unfold den at h₁ h₂ ⊢
  linarith

theorem z_inj (hu : s.Regular p u) (hv : s.Regular p v) (hne : v ≠ u) :
    s.z p v ≠ s.z p u := by
  have h := z_diff hu hv
  have hn := mul_ne_zero (sub_ne_zero.mpr hne) (mul_pos s.positive hv.2).ne'
  rw [← h] at hn
  exact sub_ne_zero.mp (left_ne_zero_of_mul hn)

/-- Exact support gap for two distinct parameters within one group. -/
theorem gap_same (hu : s.Regular p u) (hv : s.Regular p v) (hne : v ≠ u) :
    0 < s.gap p u p v := by
  have h₁ := mul_pos s.positive hu.2
  have h₂ := mul_pos s.positive hv.2
  have he : v - u = (s.z p v - s.z p u) * s.den p u / (s.T * (1 - s.c * s.z p v)) :=
    (eq_div_iff h₂.ne').mpr (z_diff hu hv).symm
  have hid : s.gap p u p v =
      (s.z p v - s.z p u) ^ 2 * s.den p u /
        (s.T * (1 - s.c * s.z p u) * (1 - s.c * s.z p v)) := by
    calc
      _ = (v - u) * s.z p v -
          s.z p u * s.den p u / (s.T * (1 - s.c * s.z p u)) * (s.z p v - s.z p u) := by
            unfold gap val tangent
            ring
      _ = _ := by
        rw [he]
        have ht := s.positive.ne'
        have ha := hu.2.ne'
        have hb := hv.2.ne'
        have aux : ∀ a b t d c : ℚ, t ≠ 0 → 1 - c * a ≠ 0 → 1 - c * b ≠ 0 →
            (b-a)*d / (t*(1-c*b)) * b - a*d / (t*(1-c*a)) * (b-a) =
              (b-a)^2*d/(t*(1-c*a)*(1-c*b)) := by
          intro a b t d c h₀ h₁' h₂'
          generalize he₁ : 1 - c * a = A at *
          generalize he₂ : 1 - c * b = B at *
          field_simp
          rw [← he₁, ← he₂]
          ring
        exact aux _ _ _ _ _ ht ha hb
  rw [hid]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (z_inj hu hv hne))) hu.1)
    (mul_pos h₁ hv.2)

variable (s)

/-- Group centres, divided by δ, and their displacements, divided by δ². -/
def Z (a δ : ℚ) := -a * s.r / (1 + δ * a * s.h)
def V (a δ : ℚ) := s.σ * (a ^ 2 / 4) * (s.r + δ * s.h * s.Z a δ)
def D (a δ : ℚ) := s.σ * δ * (a ^ 2 / 4) * s.h -
  s.Z a δ * (1 + δ * a * s.h) / (s.T * (1 - δ * s.c * s.Z a δ))

def centreGap (a b δ : ℚ) :=
  s.V a δ + s.D a δ * (s.Z b δ - s.Z a δ) - s.V b δ

theorem z_scale (a δ : ℚ) : s.z (δ*a) 0 = δ * s.Z a δ := by
  simp only [z, den, Z, zero_mul, add_zero, zero_sub]
  ring

theorem val_scale (a δ : ℚ) : s.val (δ*a) 0 = δ ^ 2 * s.V a δ := by
  rw [val, z_scale, V]
  ring

theorem tangent_scale (a δ : ℚ) : s.tangent (δ*a) 0 = δ * s.D a δ := by
  rw [tangent, z_scale, D, den]
  simp only [zero_mul, add_zero, sub_zero, show s.c * (δ * s.Z a δ) = δ * s.c * s.Z a δ by ring]
  ring

theorem gap_scale (a b δ : ℚ) :
    s.gap (δ*a) 0 (δ*b) 0 = δ ^ 2 * s.centreGap a b δ := by
  rw [gap, val_scale, val_scale, tangent_scale, z_scale, z_scale, centreGap]
  ring

theorem Z_zero (a : ℚ) : s.Z a 0 = a * s.σ * s.T / 2 := by simp [Z, r]; ring

theorem V_zero (a : ℚ) : s.V a 0 = -a ^ 2 * s.T / 8 := by
  simp only [V, r, zero_mul, add_zero]
  linear_combination -(a ^ 2 * s.T / 8) * s.unit

theorem D_zero (a : ℚ) : s.D a 0 = -a * s.σ / 2 := by
  have h := s.positive.ne'
  simp only [D, zero_mul, mul_zero, add_zero, sub_zero, mul_one, zero_sub, Z_zero]
  field_simp

theorem centreGap_zero (a b : ℚ) : s.centreGap a b 0 = s.T * (a - b) ^ 2 / 8 := by
  rw [centreGap, V_zero, V_zero, D_zero, Z_zero, Z_zero]
  linear_combination (a * (a - b) * s.T / 4) * s.unit

end Side
end Unbalanced.Grid
