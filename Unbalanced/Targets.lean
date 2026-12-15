module

public import Unbalanced.Split

/-!
# Targets in the backwards construction

Use a strip of fixed vertical half-width around the line of slope `ρ`.
Only the distance from the sources to the drawing is used to bound
slopes. No minimum gap between two sources is required.
-/

@[expose] public section

namespace Unbalanced

variable {P Q C U V : Point} {w : Wire} {x : ℚ}

theorem secant_mul (h : P.x ≠ Q.x) :
    secant P Q * (Q.x - P.x) = Q.z - P.z :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

/-- The target comparison identity from Section 2, with denominators
cleared. -/
theorem target_identity (hu : U.x ≠ Q.x) (hv : V.x ≠ Q.x) (h : U.x ≠ V.x) :
    (secant V Q - secant U Q) * (V.x - Q.x) =
      (V.x - U.x) * (secant U V - secant U Q) := by
  linarith [secant_mul hu, secant_mul hv, secant_mul h]

theorem target_order (h : U.x < V.x) (hv : V.x < Q.x) (hs : secant U Q < secant U V) :
    secant V Q < secant U Q := by
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr hs)
  rw [← target_identity (h.trans hv).ne hv.ne h.ne] at hp
  exact sub_neg.mp (neg_of_mul_pos_left hp (sub_neg.mpr hv).le)

/-- A wire aimed at a source cuts all earlier and later vertices of
the source set on opposite sides. -/
theorem target_sign (h : U.x < V.x) (hs : w.slope < secant U V) :
    (height U.x w = U.z → height V.x w < V.z) ∧
    (height V.x w = V.z → U.z < height U.x w) := by
  have := mul_lt_mul_of_pos_right hs (sub_pos.mpr h)
  rw [secant_mul h.ne] at this
  unfold height
  constructor <;> intro he <;> linarith

/-- A line stays between its endpoint values on a segment. -/
theorem height_between (h₁ : P.x ≤ x) (h₂ : x ≤ Q.x)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    min P.z Q.z ≤ height x w ∧ height x w ≤ max P.z Q.z := by
  unfold height at *
  rcases le_total 0 w.slope with h | h
  · exact ⟨le_trans (min_le_left _ _) (by linarith [mul_le_mul_of_nonneg_left h₁ h]),
      le_trans (by linarith [mul_le_mul_of_nonneg_left h₂ h]) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by linarith [mul_le_mul_of_nonpos_left h₂ h]),
      le_trans (by linarith [mul_le_mul_of_nonpos_left h₁ h]) (le_max_left _ _)⟩

/-- Strip about the line through the origin of slope `ρ`. -/
structure Strip where
  ρ : ℚ
  τ : ℚ

namespace Strip

def Has (s : Strip) (P : Point) := |P.z - s.ρ * P.x| ≤ s.τ

/-- Region in which the chords are split. -/
def Region (s : Strip) (P : Point) := 1 / 2 ≤ P.x ∧ s.Has P

/-- Sources near the origin. -/
def Source (s : Strip) (P : Point) := P.x ≤ 1 / 4 ∧ s.Has P

variable {s : Strip}

theorem Source.left (hu : s.Source U) (hq : s.Region Q) : U.x < Q.x := by
  linarith [hu.1, hq.1]

theorem slope_bound (hu : s.Source U) (hq : s.Region Q) :
    |secant U Q - s.ρ| ≤ 8 * s.τ := by
  have h : 1 / 4 ≤ Q.x - U.x := by linarith [hu.1, hq.1]
  have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg (secant U Q - s.ρ))
  have he : |secant U Q - s.ρ| * (Q.x - U.x) ≤ 2 * s.τ := by
    rw [← abs_of_pos (sub_pos.mpr (hu.left hq)), ← abs_mul, sub_mul, secant_mul (hu.left hq).ne]
    rw [abs_le]
    have h₁ := abs_le.mp hu.2
    have h₂ := abs_le.mp hq.2
    constructor <;> linarith
  linarith

theorem segment (hu : s.Has U) (hq : s.Has Q) (h₁ : U.x ≤ C.x) (h₂ : C.x ≤ Q.x)
    (hp : height U.x w = U.z) (hr : height Q.x w = Q.z) (hc : height C.x w = C.z) :
    s.Has C := by
  let v : Wire := ⟨w.slope - s.ρ, w.intercept⟩
  have he (P : Point) (h : height P.x w = P.z) : height P.x v = P.z - s.ρ * P.x := by
    dsimp [height, v] at *
    linarith
  have hb := height_between (P := ⟨U.x, U.z - s.ρ * U.x⟩)
    (Q := ⟨Q.x, Q.z - s.ρ * Q.x⟩) (x := C.x) (w := v) h₁ h₂ (he U hp) (he Q hr)
  change |C.z - s.ρ * C.x| ≤ s.τ
  rw [← he C hc, abs_le]
  exact ⟨(le_min (abs_le.mp hu).1 (abs_le.mp hq).1).trans hb.1,
    hb.2.trans (max_le (abs_le.mp hu).2 (abs_le.mp hq).2)⟩

theorem ray_source (hu : s.Source U) (hq : s.Region Q) :
    height U.x (through Q (secant U Q)) = U.z := by
  rw [secant_comm]
  exact chord_right (hu.left hq).ne'

theorem ray_stays (hu : s.Source U) (hq : s.Region Q) (h₁ : 1 / 2 ≤ C.x) (h₂ : C.x ≤ Q.x)
    (hc : height C.x (through Q (secant U Q)) = C.z) : s.Region C :=
  ⟨h₁, segment hu.2 hq.2 (by linarith [hu.1]) h₂ (ray_source hu hq) (height_through_self _ _) hc⟩

theorem consistent (hu : s.Source U) (hp : s.Region P) (hq : s.Region Q)
    (hc : height Q.x (through P (secant U P)) = Q.z) : secant U P = secant U Q :=
  (secant_eq (hu.left hq).ne (ray_source hu hp) hc).symm

/-- A decreasing-time list of sources with the required slope gap. -/
structure Sources (s : Strip) (a : ℕ → Point) (i j : ℕ) : Prop where
  near : ∀ l, i ≤ l → l < j → s.Source (a l)
  order : ∀ l r, i ≤ l → l < r → r < j →
    (a r).x < (a l).x ∧ s.ρ + 8 * s.τ < secant (a r) (a l)

def aim (a : ℕ → Point) : Aim := fun i P => secant (a i) P

theorem Sources.plan {a : ℕ → Point} {i j : ℕ} (h : s.Sources a i j) :
    Plan .lower s.Region (aim a) i j where
  ordered P hp l r hl hlt hr := by
    obtain ⟨ht, hs⟩ := h.order l r hl hlt hr
    have hu := h.near r (by omega) hr
    have hv := h.near l hl (by omega)
    have hh := (abs_le.mp (slope_bound hu hp)).2
    exact neg_lt_neg (target_order ht (hv.left hp) (by linarith))
  consistent n hn hn' _ _ hp hq he := consistent (h.near n hn hn') hp hq he
  stays n hn hn' _ _ _ hp hq h₁ h₂ he :=
    ray_stays (h.near n hn hn') hq (hp.1.trans h₁.le) h₂.le he

/-- Every chord constructed with these indices passes through its
assigned source, with the same uniform slope bound. -/
theorem Sources.assigned {a : ℕ → Point} {i j : ℕ} {W : Finset Wire}
    (h : s.Sources a i j) (ha : Assigned s.Region (aim a) i j W) :
    ∃ idx : Wire → ℕ, Set.InjOn idx W ∧ ∀ w ∈ W, i ≤ idx w ∧ idx w < j ∧
      height (a (idx w)).x w = (a (idx w)).z ∧ |w.slope - s.ρ| ≤ 8 * s.τ := by
  obtain ⟨idx, hinj, hidx⟩ := ha
  refine ⟨idx, hinj, ?_⟩
  intro w hw
  obtain ⟨hl, hr, Q, hq, he⟩ := hidx w hw
  have hn := h.near _ hl hr
  refine ⟨hl, hr, ?_, ?_⟩
  · conv_lhs => arg 2; rw [he]
    exact ray_source hn hq
  · rw [he]
    exact slope_bound hn hq

end Strip
end Unbalanced
