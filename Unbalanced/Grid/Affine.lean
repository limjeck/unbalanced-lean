module

public import Unbalanced.Grid.Intersection

/-!
# The affine maps of the array

The inverse linear part has rows (1+P, R−d) and (P,1+R). The
translation is (−c,−c). The input homothety of ratio r is accounted for
separately, so that all formulas are defined also at r = 0.
-/

@[expose] public section

namespace Unbalanced.Grid

structure Map where
  P : ℚ
  R : ℚ
  d : ℚ
  c : ℚ

namespace Map

variable (f : Map)

def det := 1 + f.P + f.R + f.P * f.d

def inv (Q : Point) : Point :=
  ⟨(1 + f.P) * Q.x + (f.R - f.d) * Q.z - f.c,
   f.P * Q.x + (1 + f.R) * Q.z - f.c⟩

def mat (r : ℚ) (Q : Point) : Lin2 :=
  ⟨1 + f.P, f.R - f.d, f.P, 1 + f.R, r * Q.x + f.c, r * Q.z + f.c⟩

def pt (r : ℚ) (Q : Point) : Point := ⟨(f.mat r Q).X, (f.mat r Q).Y⟩

def time (m : ℚ) := 1 + f.R - m * (f.R - f.d)
def rise (m : ℚ) := m * (1 + f.P) - f.P
def slope (m : ℚ) := f.rise m / f.time m

def line (r : ℚ) (w : Wire) : Wire :=
  ⟨f.slope w.slope, (r * w.intercept + (1 - w.slope) * f.c) / f.time w.slope⟩

@[simp] theorem slope_line (r : ℚ) (w : Wire) : (f.line r w).slope = f.slope w.slope := rfl

@[simp] theorem mat_det (r : ℚ) (Q : Point) : (f.mat r Q).det = f.det := by
  dsimp only [mat, Lin2.det, det]
  ring

variable {f} {r a b : ℚ} {w : Wire} {Q R : Point}

theorem inv_pt (hf : f.det ≠ 0) (r : ℚ) (Q : Point) :
    f.inv (f.pt r Q) = ⟨r * Q.x, r * Q.z⟩ := by
  obtain ⟨h₁, h₂⟩ := (f.mat r Q).solve (by rw [mat_det]; exact hf)
  apply Point.ext <;> dsimp only [inv, pt]
  · exact sub_eq_of_eq_add h₁
  · exact sub_eq_of_eq_add h₂

theorem residual (ht : f.time w.slope ≠ 0) (r : ℚ) (Q : Point) :
    f.time w.slope * (Q.z - height Q.x (f.line r w)) =
      (f.inv Q).z - w.slope * (f.inv Q).x - r * w.intercept := by
  dsimp only [height, line, slope]
  rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht]
  dsimp only [inv, rise, time]
  ring

theorem residual_pt (hf : f.det ≠ 0) (ht : f.time w.slope ≠ 0) (r : ℚ) (Q : Point) :
    f.time w.slope * ((f.pt r Q).z - height (f.pt r Q).x (f.line r w)) =
      r * (Q.z - height Q.x w) := by
  rw [residual ht, inv_pt hf]
  dsimp only [height]
  ring

theorem incidence (hf : f.det ≠ 0) (ht : f.time w.slope ≠ 0) (r : ℚ)
    (h : height Q.x w = Q.z) :
    height (f.pt r Q).x (f.line r w) = (f.pt r Q).z := by
  have he := residual_pt hf ht r Q
  rw [h, sub_self, mul_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht)).symm

theorem compare (hf : f.det ≠ 0) (ht : 0 < f.time w.slope) (hr : 0 < r)
    (Q : Point) :
    (height (f.pt r Q).x (f.line r w) < (f.pt r Q).z ↔ height Q.x w < Q.z) ∧
    ((f.pt r Q).z < height (f.pt r Q).x (f.line r w) ↔ Q.z < height Q.x w) := by
  have he := residual_pt hf ht.ne' r Q
  constructor <;> conv =>
    lhs
    rw [← mul_lt_mul_iff_right₀ ht]
  all_goals
    conv =>
      rhs
      rw [← mul_lt_mul_iff_right₀ hr]
    constructor <;> intro <;> linarith

theorem slope_lt (hf : 0 < f.det) (ha : 0 < f.time a) (hb : 0 < f.time b) (hab : a < b) :
    f.slope a < f.slope b := by
  apply (div_lt_div_iff₀ ha hb).mpr
  have he := mul_pos (sub_pos.mpr hab) hf
  unfold time rise det at *
  linarith

theorem time_eq (hf : f.det ≠ 0) (r : ℚ) (h : Q.x < R.x) :
    ((f.pt r R).x - (f.pt r Q).x) * f.det =
      r * ((R.x - Q.x) * f.time (secant Q R)) := by
  have he : (R.x - Q.x) * secant Q R = R.z - Q.z := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  simp only [pt, Lin2.X, mat_det]
  rw [sub_mul, div_mul_cancel₀ _ hf, div_mul_cancel₀ _ hf]
  dsimp only [mat, time]
  linear_combination r * (f.R - f.d) * he

theorem forward (hf : 0 < f.det) (hr : 0 < r) (ht : 0 < f.time (secant Q R))
    (h : Q.x < R.x) : (f.pt r Q).x < (f.pt r R).x := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_right hf, time_eq hf.ne' r h]
  exact mul_pos hr (mul_pos (sub_pos.mpr h) ht)

theorem secant_pt (hf : 0 < f.det) (hr : 0 < r) (ht : 0 < f.time (secant Q R))
    (h : Q.x < R.x) : secant (f.pt r Q) (f.pt r R) = f.slope (secant Q R) := by
  exact secant_eq (forward hf hr ht h).ne (w := f.line r (chord Q R))
    (incidence hf.ne' ht.ne' _ (chord_left Q R))
    (incidence hf.ne' ht.ne' _ (chord_right h.ne))

theorem diagonal (hf : f.det ≠ 0) (hd : f.d = 0) (r : ℚ) (Q : Point) :
    (f.pt r Q).x - (f.pt r Q).z = r * (Q.x - Q.z) := by
  have he := congrArg (fun A : Point => A.x - A.z) (inv_pt hf r Q)
  dsimp only [inv] at he
  rw [hd] at he
  linarith

theorem centre (hd : f.d = 0) (Q : Point) :
    f.pt 0 Q = ⟨f.c / f.det, f.c / f.det⟩ := by
  simp only [pt, Lin2.X, Lin2.Y, mat_det]
  simp only [mat, zero_mul, zero_add, hd]
  apply Point.ext <;> dsimp <;> congr 1 <;> ring

/-- Conditions that control the whole unbounded interval of slopes. -/
structure Good (L L' : ℚ) (f : Map) : Prop where
  pos : 0 < f.det
  growth : f.R < f.d
  base : 0 < f.time (-1)
  steep : L < f.slope L'

namespace Good

variable {L L' : ℚ} (hg : f.Good L L')

include hg

theorem time_pos (ha : -1 ≤ a) : 0 < f.time a := by
  have h := hg.base
  unfold time at *
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hg.growth.le)]

theorem strict (ha : -1 ≤ a) (hab : a < b) : f.slope a < f.slope b :=
  slope_lt hg.pos (hg.time_pos ha) (hg.time_pos (ha.trans hab.le)) hab

theorem large (hl : -1 ≤ L') (ha : L' < a) : L < f.slope a :=
  hg.steep.trans (hg.strict hl ha)

end Good
end Map
end Unbalanced.Grid
