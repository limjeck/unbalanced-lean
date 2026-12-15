module

public import Unbalanced.Reduction

/-!
# Point-line duality over the rationals

A wire of equation `z = m x + c` represents the point `(-m,c)`. Finite
intersections test nonvertical lines and slope classes test vertical ones.
The final map to the lattice uses a single positive common denominator.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A nonvertical rational line in the sweep plane. -/
@[ext]
structure Wire where
  slope : ℚ
  intercept : ℚ
  deriving DecidableEq

/-- The order on the wires at the sweep parameter `x` is by height. -/
def height (x : ℚ) (w : Wire) : ℚ := w.slope * x + w.intercept

/-- The three counts at a level of a projection, either height or slope. -/
def below (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => f w < z).card

def above (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => z < f w).card

def incident (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => f w = z).card

/-- The two strict counts differ by at least `k`. -/
def Gap (k a b : ℕ) : Prop := a + k ≤ b ∨ b + k ≤ a

/-- The two requirements for a sweep to give a k-unbalanced point set. -/
structure GoodSweep (S : Finset Wire) (k : ℕ) : Prop where
  finite : ∀ x z, 2 ≤ incident S (height x) z →
    Gap k (below S (height x) z) (above S (height x) z)
  parallel : ∀ s, 2 ≤ incident S Wire.slope s →
    Gap k (below S Wire.slope s) (above S Wire.slope s)

theorem incident_ge_two {S : Finset Wire} {f : Wire → ℚ} {z : ℚ} :
    2 ≤ incident S f z ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ f p = z ∧ f q = z := by
  change 1 < (S.filter fun w => f w = z).card ↔ _
  rw [one_lt_card]
  simp only [mem_filter]
  grind

theorem counts_sum (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) :
    below S f z + above S f z + incident S f z = S.card := by
  unfold below above incident
  simp only [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _w ∈ S, 1 := by
      refine sum_congr rfl fun w _ => ?_
      rcases lt_trichotomy (f w) z with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    _ = _ := by simp

private lemma integral_scale (a : ℚ) {d : ℕ} (h : a.den ∣ d) :
    ∃ b : ℤ, (b : ℚ) = d * a := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e * a.num, ?_⟩
  push_cast
  rw [mul_comm (a.den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- Simultaneous denominator clearing for all dual points. -/
theorem exists_lattice_map (S : Finset Wire) :
    ∃ (d : ℚ) (F : Wire → ℤ × ℤ), 0 < d ∧ Set.InjOn F S ∧
      ∀ p ∈ S, ((F p).1 : ℚ) = -(d * p.slope) ∧ ((F p).2 : ℚ) = d * p.intercept := by
  let D (p : Wire) := p.slope.den * p.intercept.den
  let d := ∏ p ∈ S, D p
  have hd : 0 < d := prod_pos fun p _ => Nat.mul_pos p.slope.den_pos p.intercept.den_pos
  have H (p : Wire) (hp : p ∈ S) :
      ∃ v : ℤ × ℤ, (v.1 : ℚ) = -((d : ℚ) * p.slope) ∧ (v.2 : ℚ) = d * p.intercept := by
    have hpd : D p ∣ d := dvd_prod_of_mem D hp
    obtain ⟨a, ha⟩ := integral_scale p.slope ((dvd_mul_right _ _).trans hpd)
    obtain ⟨b, hb⟩ := integral_scale p.intercept ((dvd_mul_left _ _).trans hpd)
    exact ⟨(-a, b), by simp [ha], hb⟩
  choose! F hF using H
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  refine ⟨d, F, hd', ?_, hF⟩
  intro p hp q hq he
  have h := hF p hp
  rw [he, (hF q hq).1, (hF q hq).2] at h
  exact Wire.ext (mul_left_cancel₀ hd'.ne' (neg_injective h.1.symm))
    (mul_left_cancel₀ hd'.ne' h.2.symm)

/-- A spanned lattice line is measured by a projection of the wires.
The scalar may have either sign, since reversing the orientation exchanges
the side counts. -/
private theorem orient_factor {S : Finset Wire} {k : ℕ} (h : GoodSweep S k)
    {d : ℚ} (hd : 0 < d) {F : Wire → ℤ × ℤ}
    (hF : ∀ p ∈ S, ((F p).1 : ℚ) = -(d * p.slope) ∧ ((F p).2 : ℚ) = d * p.intercept)
    {p q : Wire} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    ∃ (f : Wire → ℚ) (z a : ℚ), a ≠ 0 ∧ Gap k (below S f z) (above S f z) ∧
      ∀ r ∈ S, (orient (F p) (F q) (F r) : ℚ) = a * (f r - z) := by
  have hor (r : Wire) (hr : r ∈ S) :
      (orient (F p) (F q) (F r) : ℚ) = d ^ 2 *
        ((p.slope - q.slope) * (r.intercept - p.intercept) +
          (q.intercept - p.intercept) * (r.slope - p.slope)) := by
    unfold orient
    push_cast
    rw [(hF p hp).1, (hF p hp).2, (hF q hq).1, (hF q hq).2, (hF r hr).1, (hF r hr).2]
    ring
  by_cases hs : p.slope = q.slope
  · have hc : q.intercept ≠ p.intercept := fun he => hne (Wire.ext hs he.symm)
    refine ⟨Wire.slope, p.slope, d ^ 2 * (q.intercept - p.intercept),
      mul_ne_zero (pow_ne_zero _ hd.ne') (sub_ne_zero.mpr hc),
      h.parallel _ (incident_ge_two.mpr ⟨p, hp, q, hq, hne, rfl, hs.symm⟩), ?_⟩
    intro r hr
    rw [hor r hr, hs]
    ring
  · let x := (q.intercept - p.intercept) / (p.slope - q.slope)
    have hmul : (p.slope - q.slope) * x = q.intercept - p.intercept :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hs)
    have heq : height x q = height x p := by unfold height; linarith
    refine ⟨height x, height x p, d ^ 2 * (p.slope - q.slope),
      mul_ne_zero (pow_ne_zero _ hd.ne') (sub_ne_zero.mpr hs),
      h.finite _ _ (incident_ge_two.mpr ⟨p, hp, q, hq, hne, rfl, heq⟩), ?_⟩
    intro r hr
    rw [hor r hr, ← hmul]
    unfold height
    ring

private lemma Gap.abs_sub {a b k : ℕ} (h : Gap k a b) :
    (k : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rw [le_abs]
  rcases h with h | h
  · right
    have : (a : ℝ) + k ≤ b := by exact_mod_cast h
    linarith
  · left
    have : (b : ℝ) + k ≤ a := by exact_mod_cast h
    linarith

/-- Turn a rational sweep into an equally large integer point set.
Both crossing and parallel classes can contain more than two wires. -/
theorem GoodSweep.to_lattice {S : Finset Wire} {k : ℕ} (h : GoodSweep S k) :
    ∃ T : Finset (ℤ × ℤ), T.card = S.card ∧ IsUnbalanced T k := by
  obtain ⟨d, F, hd, hinj, hF⟩ := exists_lattice_map S
  refine ⟨S.image F, card_image_of_injOn hinj, ?_⟩
  intro u hu v hv huv
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  obtain ⟨f, z, a, ha, hgap, hdet⟩ :=
    orient_factor h hd hF hp hq (fun he => huv (congrArg F he))
  unfold imbalance
  rw [filter_image, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _)),
    card_image_of_injOn (hinj.mono (filter_subset _ _))]
  have pos (r) (hr : r ∈ S) : 0 < orient (F p) (F q) (F r) ↔ 0 < a * (f r - z) := by
    rw [← hdet r hr, Int.cast_pos]
  have neg (r) (hr : r ∈ S) : orient (F p) (F q) (F r) < 0 ↔ a * (f r - z) < 0 := by
    rw [← hdet r hr, Int.cast_lt_zero]
  rw [filter_congr pos, filter_congr neg]
  rcases ha.lt_or_gt with ha | ha
  · simp only [mul_pos_iff, mul_neg_iff, ha, ha.not_gt, false_and, true_and, false_or,
      sub_neg, sub_pos]
    exact hgap.abs_sub
  · simp only [mul_pos_iff, mul_neg_iff, ha, ha.not_gt, false_and, true_and, or_false,
      sub_neg, sub_pos]
    rw [abs_sub_comm]
    exact hgap.abs_sub

end Unbalanced
