module

public import Unbalanced.Compensation

/-!
# Rational wire geometry

Finite vertices and the two ideal endpoints use the same endpoint test.
The value of a wire at the left ideal endpoint is minus its slope. At
the right ideal endpoint it is the slope itself. No limit in ℝ is needed.
-/

@[expose] public section

namespace Unbalanced

/-- A finite point in the sweep plane. -/
@[ext]
structure Point where
  x : ℚ
  z : ℚ
  deriving DecidableEq

/-- The line of slope `m` through the point `P`. -/
def through (P : Point) (m : ℚ) : Wire := ⟨m, P.z - m * P.x⟩

@[simp] theorem slope_through (P : Point) (m : ℚ) : (through P m).slope = m := rfl

theorem height_through (P : Point) (m t : ℚ) :
    height t (through P m) = P.z + m * (t - P.x) := by
  dsimp [height, through]
  ring

@[simp] theorem height_through_self (P : Point) (m : ℚ) : height P.x (through P m) = P.z := by
  simp [height_through]

theorem through_eq {P : Point} {w : Wire} (h : height P.x w = P.z) :
    through P w.slope = w := by
  refine Wire.ext rfl ?_
  dsimp [through]
  unfold height at h
  linarith

/-- Slope between two vertices, intended for distinct times. -/
def secant (P Q : Point) := (Q.z - P.z) / (Q.x - P.x)

def chord (P Q : Point) := through P (secant P Q)

@[simp] theorem chord_left (P Q : Point) : height P.x (chord P Q) = P.z :=
  height_through_self _ _

theorem chord_right {P Q : Point} (h : P.x ≠ Q.x) :
    height Q.x (chord P Q) = Q.z := by
  rw [chord, height_through, secant, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem secant_eq {P Q : Point} {w : Wire} (h : P.x ≠ Q.x)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) : secant P Q = w.slope := by
  apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
  unfold height at hp hq
  linarith

theorem secant_comm (P Q : Point) : secant P Q = secant Q P := by
  unfold secant
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Reflection in the horizontal axis lets us work in a common order
for upper and lower blocks. The signed slopes always decrease. -/
inductive Bend where
  | upper
  | lower
  deriving DecidableEq

namespace Bend

def sign : Bend → ℚ → ℚ
  | upper, z => z
  | lower, z => -z

@[simp] theorem sign_upper (z : ℚ) : upper.sign z = z := rfl
@[simp] theorem sign_lower (z : ℚ) : lower.sign z = -z := rfl
@[simp] theorem sign_sign (d : Bend) (z : ℚ) : d.sign (d.sign z) = z := by cases d <;> simp
@[simp] theorem sign_eq_sign {d : Bend} {a b : ℚ} : d.sign a = d.sign b ↔ a = b := by
  cases d <;> simp

theorem sign_neg (d : Bend) (z : ℚ) : d.sign (-z) = -d.sign z := by cases d <;> rfl

theorem sign_height (d : Bend) (x : ℚ) (w : Wire) :
    d.sign (height x w) = d.sign w.slope * x + d.sign w.intercept := by
  cases d <;> simp [height]
  ring

end Bend

/-- Endpoint of a block. The two ideal endpoints specify a slope. -/
inductive Tip where
  | left (s : ℚ)
  | pt (P : Point)
  | right (s : ℚ)
  deriving DecidableEq

namespace Tip

def Before : Tip → ℚ → Prop
  | left _, _ => True
  | pt P, x => P.x < x
  | right _, _ => False

def After : Tip → ℚ → Prop
  | left _, _ => False
  | pt P, x => x < P.x
  | right _, _ => True

/-- Projection used for incidence and side tests at a vertex. -/
def eval : Tip → Wire → ℚ
  | left _, w => -w.slope
  | pt P, w => height P.x w
  | right _, w => w.slope

def level : Tip → ℚ
  | left s => -s
  | pt P => P.z
  | right s => s

@[simp] theorem before_pt {P : Point} {x : ℚ} : (pt P).Before x ↔ P.x < x := Iff.rfl
@[simp] theorem after_pt {P : Point} {x : ℚ} : (pt P).After x ↔ x < P.x := Iff.rfl
@[simp] theorem eval_pt (P : Point) (w : Wire) : (pt P).eval w = height P.x w := rfl
@[simp] theorem level_pt (P : Point) : (pt P).level = P.z := rfl

variable {A B : Tip} {x y : ℚ}

theorem Before.mono (h : A.Before x) (hxy : x ≤ y) : A.Before y := by
  cases A <;> simp [Before] at *
  linarith

theorem After.mono (h : B.After y) (hxy : x ≤ y) : B.After x := by
  cases B <;> simp [After] at *
  linarith

end Tip

/-- Time lies in the open interval of the two tips. -/
def Inside (A B : Tip) (x : ℚ) := A.Before x ∧ B.After x

variable {A B : Tip} {x y : ℚ} {u v : Wire} {d : Bend}

theorem signed_earlier (hxy : x < y) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height y v) ≤ d.sign (height y u)) :
    d.sign (height x v) < d.sign (height x u) := by
  simp only [Bend.sign_height] at he ⊢
  linarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)]

theorem signed_later (hxy : x < y) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x u) ≤ d.sign (height x v)) :
    d.sign (height y u) < d.sign (height y v) := by
  simp only [Bend.sign_height] at he ⊢
  linarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)]

theorem tip_earlier (ha : A.Before x) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x v) ≤ d.sign (height x u)) :
    d.sign (A.eval v) < d.sign (A.eval u) := by
  cases A with
  | left s => simpa [Tip.eval, Bend.sign_neg] using hs
  | pt P => exact signed_earlier ha hs he
  | right => exact ha.elim

theorem tip_later (hb : B.After x) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x u) ≤ d.sign (height x v)) :
    d.sign (B.eval u) < d.sign (B.eval v) := by
  cases B with
  | left => exact hb.elim
  | pt P => exact signed_later hb hs he
  | right s => exact hs

/-- Weak inequalities at the tips are strict inside for distinct wires.
Parallelism at an ideal tip is allowed. -/
theorem endpoint_test (hx : Inside A B x) (hf : ∃ P, A = .pt P ∨ B = .pt P) (hne : u ≠ v)
    (ha : d.sign (A.eval u) ≤ d.sign (A.eval v))
    (hb : d.sign (B.eval u) ≤ d.sign (B.eval v)) :
    d.sign (height x u) < d.sign (height x v) := by
  by_contra! h
  rcases lt_trichotomy (d.sign u.slope) (d.sign v.slope) with hs | hs | hs
  · exact ha.not_gt (tip_earlier hx.1 hs h)
  · have hen : u.slope = v.slope := Bend.sign_eq_sign.mp hs
    have hc : u.intercept ≠ v.intercept := fun he => hne (Wire.ext hen he)
    have hl : d.sign u.intercept ≤ d.sign v.intercept := by
      obtain ⟨P, rfl | rfl⟩ := hf
      · simpa only [Tip.eval_pt, Bend.sign_height, hs, add_le_add_iff_left] using ha
      · simpa only [Tip.eval_pt, Bend.sign_height, hs, add_le_add_iff_left] using hb
    simp only [Bend.sign_height, hs] at h
    exact hc (Bend.sign_eq_sign.mp (le_antisymm hl (by linarith)))
  · exact hb.not_gt (tip_later hx.2 hs h)

end Unbalanced
