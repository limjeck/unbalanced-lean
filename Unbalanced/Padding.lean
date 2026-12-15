module

public import Unbalanced.Duality

/-!
# Padding via the parallel class

The class of slope `s` in the paper's rank lemma has at most `(n-k)/2`
wires on either side. We use this class to add two new parallel wires.
Between the first and last crossing times they straddle all the old wires.
Farther out, the old wires are ordered by slope up to reversal. This is
enough to control every new crossing, without choosing a finite junction.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter

/-- A slope class with the strict side counts required for padding. -/
structure Central (S : Finset Wire) (k : ℕ) (s : ℚ) : Prop where
  left : 2 * below S Wire.slope s + k ≤ S.card
  right : 2 * above S Wire.slope s + k ≤ S.card
  gap : Gap k (below S Wire.slope s) (above S Wire.slope s)

variable {S T : Finset Wire} {s : ℚ} {k : ℕ}

/-- An intersection with sufficiently many wires strictly on one side
automatically has large imbalance. -/
theorem exterior_gap {f : Wire → ℚ} {z : ℚ} (hi : 2 ≤ incident S f z)
    (h : S.card + k ≤ 2 * below S f z + 2 ∨ S.card + k ≤ 2 * above S f z + 2) :
    Gap k (below S f z) (above S f z) := by
  have := counts_sum S f z
  unfold Gap
  omega

private lemma card_side {P Q : Wire → Prop} [DecidablePred P] [DecidablePred Q]
    (hst : S ⊆ T) (h : ∀ p ∈ S, ¬ P p → Q p) :
    S.card ≤ (S.filter P).card + (T.filter Q).card := by
  calc
    _ = (S.filter P).card + (S.filter fun p => ¬ P p).card :=
      (card_filter_add_card_filter_not P).symm
    _ ≤ _ := Nat.add_le_add_left (card_le_card fun p hp => by
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hst hp, h p hp hn⟩) _

/-- A central slope controls the vertical spanned lines, including any
parallel classes away from the centre. -/
theorem Central.parallel (h : Central S k s) (z : ℚ) (hi : 2 ≤ incident S Wire.slope z) :
    Gap k (below S Wire.slope z) (above S Wire.slope z) := by
  rcases lt_trichotomy z s with hz | rfl | hz
  · have hb : S.card ≤ below S Wire.slope s + above S Wire.slope z :=
      card_side (Subset.refl _) fun _ _ ht => hz.trans_le (le_of_not_gt ht)
    exact exterior_gap hi (.inr (by have := h.left; omega))
  · exact h.gap
  · have ha : S.card ≤ above S Wire.slope s + below S Wire.slope z :=
      card_side (Subset.refl _) fun _ _ ht => lt_of_le_of_lt (le_of_not_gt ht) hz
    exact exterior_gap hi (.inl (by have := h.right; omega))

/-- The order on different slopes agrees with the order at the right
end and is reversed at the left end. -/
theorem ends_ordered (S : Finset Wire) :
    ∃ R : ℚ, 0 < R ∧ ∀ x ≥ R, ∀ p ∈ S, ∀ q ∈ S, p.slope < q.slope →
      height x p < height x q ∧ height (-x) q < height (-x) p := by
  have h : ∀ᶠ x in (atTop : Filter ℚ), ∀ p ∈ S, ∀ q ∈ S, p.slope < q.slope →
      height x p < height x q ∧ height (-x) q < height (-x) p := by
    refine (eventually_all_finset S).mpr fun p _ => (eventually_all_finset S).mpr fun q _ => ?_
    by_cases hp : p.slope < q.slope
    · have hlim := tendsto_id.const_mul_atTop (sub_pos.mpr hp)
      filter_upwards [hlim.eventually_gt_atTop |p.intercept - q.intercept|] with x hx
      simp only [id_eq, abs_lt] at hx
      unfold height
      intro
      constructor <;> linarith
    · exact Eventually.of_forall fun _ h => (hp h).elim
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  exact ⟨R, (hR R le_rfl).2, fun x hx => (hR x hx).1⟩

private lemma extreme_pair (S : Finset Wire) (s : ℚ) {R : ℚ} (hR : 0 < R) :
    ∃ l u : Wire, l.slope = s ∧ u.slope = s ∧ l ≠ u ∧ l ∉ S ∧ u ∉ S ∧
      ∀ x : ℚ, |x| ≤ R → ∀ p ∈ S, height x l < height x p ∧ height x p < height x u := by
  have ev : ∀ᶠ b in (atTop : Filter ℚ), ∀ p ∈ S, |p.slope - s| * R + |p.intercept| < b :=
    (eventually_all_finset S).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨b, hb, hb'⟩ := (ev.and (eventually_gt_atTop 0)).exists
  let l : Wire := ⟨s, -b⟩
  let u : Wire := ⟨s, b⟩
  have sep (x : ℚ) (hx : |x| ≤ R) (p : Wire) (hp : p ∈ S) :
      height x l < height x p ∧ height x p < height x u := by
    have H : |(p.slope - s) * x + p.intercept| < b := calc
      _ ≤ |(p.slope - s) * x| + |p.intercept| := abs_add_le _ _
      _ ≤ |p.slope - s| * R + |p.intercept| := by
        rw [abs_mul]
        gcongr
      _ < _ := hb p hp
    rw [abs_lt] at H
    dsimp [l, u, height]
    constructor <;> linarith
  have hz : |(0 : ℚ)| ≤ R := by simpa using hR.le
  refine ⟨l, u, rfl, rfl, ?_, fun h => (sep 0 hz l h).1.false, fun h => (sep 0 hz u h).2.false, sep⟩
  intro he
  have he' : -b = b := congrArg Wire.intercept he
  linarith

private lemma outside_pair {l u : Wire} {f : Wire → ℚ} {z : ℚ}
    (hl : l ∉ S) (hu : u ∉ S) (hlu : f l ≠ f u)
    (sep : ∀ p ∈ S, f l < f p ∧ f p < f u)
    (hi : 2 ≤ incident (insert l (insert u S)) f z) :
    2 ≤ incident S f z ∧
    below (insert l (insert u S)) f z = below S f z + 1 ∧
    above (insert l (insert u S)) f z = above S f z + 1 := by
  have hz : f l < z ∧ z < f u := by
    obtain ⟨p, hp, q, hq, hpq, hpz, hqz⟩ := incident_ge_two.mp hi
    simp only [mem_insert] at hp hq
    have hm : (∃ w ∈ S, f w = z) ∨ f l = f u := by grind
    rcases hm with ⟨w, hw, rfl⟩ | he
    · exact sep w hw
    · exact (hlu he).elim
  have hll : l ∉ S.filter (fun p => f p < z) := fun h => hl (mem_filter.mp h).1
  have huu : u ∉ S.filter (fun p => z < f p) := fun h => hu (mem_filter.mp h).1
  unfold incident at hi ⊢
  simp only [filter_insert, hz.1.ne, hz.2.ne', ite_false] at hi
  refine ⟨hi, ?_, ?_⟩
  · simp [below, filter_insert, hz.1, hz.2.not_gt, card_insert_of_notMem hll]
  · simp [above, filter_insert, hz.2, hz.1.not_gt, card_insert_of_notMem huu]

theorem slope_ne_of_meet {p q : Wire} {x : ℚ} (hne : p ≠ q)
    (he : height x p = height x q) : p.slope ≠ q.slope := by
  intro hs
  unfold height at he
  rw [hs] at he
  exact hne (Wire.ext hs (add_left_cancel he))

private lemma far_gap (hc : Central S k s) {l u : Wire} (hl : l.slope = s)
    (hu : u.slope = s) (hcard : (insert l (insert u S)).card = S.card + 2)
    {x z : ℚ} (hi : 2 ≤ incident (insert l (insert u S)) (height x) z)
    (order : (∀ p ∈ S, ∀ q ∈ S, p.slope < q.slope → height x p < height x q) ∨
      (∀ p ∈ S, ∀ q ∈ S, p.slope < q.slope → height x q < height x p)) :
    Gap k (below (insert l (insert u S)) (height x) z)
      (above (insert l (insert u S)) (height x) z) := by
  let T := insert l (insert u S)
  have hst : S ⊆ T := (subset_insert u S).trans (subset_insert l _)
  have hex : ∃ w ∈ S, w.slope ≠ s ∧ height x w = z := by
    obtain ⟨p, hp, q, hq, hpq, hpz, hqz⟩ := incident_ge_two.mp hi
    have hn := slope_ne_of_meet hpq (hpz.trans hqz.symm)
    simp only [mem_insert] at hp hq
    grind
  obtain ⟨w, hw, hws, rfl⟩ := hex
  apply exterior_gap hi
  rcases hws.lt_or_gt with hs | hs
  · have := hc.left
    rcases order with ho | ho
    · have h : S.card ≤ below S Wire.slope s + above T (height x) (height x w) :=
        card_side hst fun p hp hn => ho w hw p hp (hs.trans_le (le_of_not_gt hn))
      right
      change T.card + k ≤ 2 * above T _ _ + 2
      change T.card = _ at hcard
      omega
    · have h : S.card ≤ below S Wire.slope s + below T (height x) (height x w) :=
        card_side hst fun p hp hn => ho w hw p hp (hs.trans_le (le_of_not_gt hn))
      left
      change T.card + k ≤ 2 * below T _ _ + 2
      change T.card = _ at hcard
      omega
  · have := hc.right
    rcases order with ho | ho
    · have h : S.card ≤ above S Wire.slope s + below T (height x) (height x w) :=
        card_side hst fun p hp hn => ho p hp w hw (lt_of_le_of_lt (le_of_not_gt hn) hs)
      left
      change T.card + k ≤ 2 * below T _ _ + 2
      change T.card = _ at hcard
      omega
    · have h : S.card ≤ above S Wire.slope s + above T (height x) (height x w) :=
        card_side hst fun p hp hn => ho p hp w hw (lt_of_le_of_lt (le_of_not_gt hn) hs)
      right
      change T.card + k ≤ 2 * above T _ _ + 2
      change T.card = _ at hcard
      omega

/-- Add one pair, retaining the central slope for subsequent additions. -/
theorem GoodSweep.pad_two (h : GoodSweep S k) (hc : Central S k s) :
    ∃ T : Finset Wire, T.card = S.card + 2 ∧ GoodSweep T k ∧ Central T k s := by
  obtain ⟨R, hR, hends⟩ := ends_ordered S
  obtain ⟨l, u, hl, hu, hlu, hls, hus, hsep⟩ := extreme_pair S s hR
  let T := insert l (insert u S)
  have hcard : T.card = S.card + 2 := by
    rw [show T = _ from rfl, card_insert_of_notMem (by simp [hlu, hls]),
      card_insert_of_notMem hus]
  have hc' : Central T k s := by
    have hb : below T Wire.slope s = below S Wire.slope s := by
      simp [below, T, filter_insert, hl, hu]
    have ha : above T Wire.slope s = above S Wire.slope s := by
      simp [above, T, filter_insert, hl, hu]
    constructor
    · rw [hb, hcard]
      exact hc.left.trans (by omega)
    · rw [ha, hcard]
      exact hc.right.trans (by omega)
    · rw [hb, ha]
      exact hc.gap
  refine ⟨T, hcard, ⟨?_, hc'.parallel⟩, hc'⟩
  intro x z hi
  by_cases hx : |x| ≤ R
  · have hne : height x l ≠ height x u :=
      fun he => slope_ne_of_meet hlu he (hl.trans hu.symm)
    obtain ⟨hold, hb, ha⟩ := outside_pair hls hus hne (hsep x hx) hi
    change Gap k (below (insert l (insert u S)) _ _) (above (insert l (insert u S)) _ _)
    rw [hb, ha]
    have := h.finite x z hold
    unfold Gap at *
    omega
  · apply far_gap hc hl hu hcard hi
    rw [abs_le, not_and_or] at hx
    rcases hx with hx | hx
    · right
      intro p hp q hq hlt
      simpa only [neg_neg] using (hends (-x) (by linarith) p hp q hq hlt).2
    · exact .inl fun p hp q hq hlt => (hends x (le_of_not_ge hx) p hp q hq hlt).1

theorem GoodSweep.pad (h : GoodSweep S k) (hc : Central S k s) (t : ℕ) :
    ∃ T : Finset Wire, T.card = S.card + 2 * t ∧ GoodSweep T k ∧ Central T k s := by
  induction t with
  | zero => exact ⟨S, by simp, h, hc⟩
  | succ t ih =>
    obtain ⟨U, hU, h₁, h₂⟩ := ih
    obtain ⟨T, hT, h₃, h₄⟩ := h₁.pad_two h₂
    exact ⟨T, by omega, h₃, h₄⟩

/-- It suffices to build one small sweep with a central parallel class
for each k. No cardinality or parity choices are needed in that construction. -/
theorem main_of_sweeps {A : ℕ} (hA : 2 ≤ A)
    (build : ∀ k : ℕ, 3 ≤ k → ∃ (S : Finset Wire) (s : ℚ),
      S.card ≤ sizeBound A k ∧ GoodSweep S k ∧ Central S k s) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          let y := Real.logb 2 (Real.logb 2 (n : ℝ))
          y - 2 * Real.logb 2 y - C ≤ imbalance S p q := by
  apply main_of_pairs hA
  intro k hk
  obtain ⟨S, s, hcard, h, hc⟩ := build k hk
  refine ⟨S.card, hcard, ?_⟩
  intro t
  obtain ⟨T, ht, hg, _⟩ := h.pad hc t
  obtain ⟨U, hu, hU⟩ := hg.to_lattice
  exact ⟨U, hu.trans ht, hU⟩

end Unbalanced
