module

public import Unbalanced.Grid.Curvature
public import Unbalanced.Small

/-!
# Spacing the groups of concurrence points

First separate the centres. Then choose a uniform neighbourhood of the
horizontal direction, before the actual input wires have been specified.
-/

@[expose] public section

namespace Unbalanced.Grid

open Filter Finset
open scoped Topology

/-- Slope in the coordinates (x − z, z). -/
def tilt (m : ℚ) := m / (1 - m)

@[simp] theorem tilt_zero : tilt 0 = 0 := by simp [tilt]

theorem tilt_inj {m n : ℚ} (hm : m < 1) (hn : n < 1) (hne : m ≠ n) : tilt m ≠ tilt n := by
  intro he
  have := (div_eq_div_iff (sub_pos.mpr hm).ne' (sub_pos.mpr hn).ne').mp he
  exact hne (by linarith)

namespace Side

variable (s : Side)

theorem separated {a b : ℚ} (hab : a ≠ b) :
    ∀ᶠ δ in smallPos, 0 < s.gap (δ*a) 0 (δ*b) 0 := by
  have h : ∀ᶠ δ in 𝓝 (0:ℚ), 0 < s.centreGap a b δ := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · have ht := s.positive.ne'
      unfold centreGap V D Z
      fun_prop (disch := simp [ht])
    · rw [centreGap_zero]
      exact div_pos (mul_pos s.positive (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))) (by norm_num)
  filter_upwards [eventually_pos, eventually_small h] with δ hδ hh
  rw [gap_scale]
  exact mul_pos (pow_pos hδ _) hh

/-- The limiting positions lie inside the prescribed box at either end. -/
def Close (τ p u : ℚ) : Prop :=
  s.Regular p u ∧ |s.z p u| < τ ∧ |s.along * s.z p u| < τ

variable {s} {τ p q : ℚ}

theorem close_zero (s : Side) (hτ : 0 < τ) : s.Close τ 0 0 := by
  simp [Close, Regular, z, den, hτ]

theorem eventually_close {α : Type*} [TopologicalSpace α] {a : α} {P U : α → ℚ}
    (hp : ContinuousAt P a) (hu : ContinuousAt U a) (h : s.Close τ (P a) (U a)) :
    ∀ᶠ x in 𝓝 a, s.Close τ (P x) (U x) := by
  have hd : ContinuousAt (fun x => s.den (P x) (U x)) a := by unfold den; fun_prop
  have hz : ContinuousAt (fun x => s.z (P x) (U x)) a := by
    unfold z
    fun_prop (disch := exact h.1.1.ne')
  unfold Close Regular
  simp only [eventually_and]
  exact ⟨⟨ContinuousAt.eventually_lt (by fun_prop) hd h.1.1,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.1.2⟩,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.2.1,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.2.2⟩

theorem gap_continuous {α : Type*} [TopologicalSpace α] {a : α} {U V : α → ℚ}
    (hu : ContinuousAt U a) (hv : ContinuousAt V a)
    (hp : s.Regular p (U a)) (hq : s.Regular q (V a)) :
    ContinuousAt (fun x => s.gap p (U x) q (V x)) a := by
  have ht := s.positive.ne'
  have h₁ : ContinuousAt (fun x => s.z p (U x)) a := by
    unfold z den
    fun_prop (disch := exact hp.1.ne')
  have h₂ : ContinuousAt (fun x => s.z q (V x)) a := by
    unfold z den
    fun_prop (disch := exact hq.1.ne')
  have h₃ : ContinuousAt (fun x => s.den p (U x)) a := by unfold den; fun_prop
  unfold gap val tangent
  fun_prop (disch := exact (mul_pos s.positive hp.2).ne')

variable (s)

def Spaced (G : Finset ℚ) (τ η : ℚ) : Prop :=
  (∀ p ∈ G, ∀ m : ℚ, |m| ≤ η → s.Close τ p (tilt m)) ∧
  ∀ p ∈ G, ∀ q ∈ G, ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
    p ≠ q ∨ m ≠ n → 0 < s.gap p (tilt m) q (tilt n)

theorem spacing (A : Finset ℚ) (hτ : 0 < τ) :
    ∀ᶠ δ in smallPos, ∀ᶠ η in smallPos, s.Spaced (A.image (δ * ·)) τ η := by
  have hclose : ∀ᶠ δ in smallPos, ∀ a ∈ A, s.Close τ (δ*a) 0 := by
    refine (eventually_all_finset _).mpr fun a _ => eventually_small ?_
    apply eventually_close (U := fun _ => 0) (by fun_prop) (by fun_prop)
    simpa using s.close_zero hτ
  have hsep : ∀ᶠ δ in smallPos, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < s.gap (δ*a) 0 (δ*b) 0 := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (s.separated h).mono fun _ hh _ => hh
  filter_upwards [hclose, hsep] with δ hc hg
  have hnear : ∀ᶠ η in smallPos, ∀ a ∈ A, ∀ m : ℚ, |m| ≤ η → s.Close τ (δ*a) (tilt m) := by
    refine (eventually_all_finset _).mpr fun a ha => eventually_abs ?_
    apply eventually_close (P := fun _ => δ*a) (by fun_prop) (by unfold tilt; fun_prop (disch := norm_num))
    simpa using hc a ha
  have hfar : ∀ᶠ η in smallPos, ∀ a ∈ A, ∀ b ∈ A, ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
      a ≠ b → 0 < s.gap (δ*a) (tilt m) (δ*b) (tilt n) := by
    refine (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun b hb =>
      eventually_box ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h' => (h' hab).elim
    have hh : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), 0 < s.gap (δ*a) (tilt t.1) (δ*b) (tilt t.2) := by
      apply ContinuousAt.eventually_lt
      · fun_prop
      · apply gap_continuous
        · unfold tilt; fun_prop (disch := norm_num)
        · unfold tilt; fun_prop (disch := norm_num)
        · simpa using (hc a ha).1
        · simpa using (hc b hb).1
      · simpa using hg a ha b hb hab
    exact hh.mono fun _ h _ => h
  filter_upwards [hnear, hfar, eventually_small (gt_mem_nhds (by norm_num : (0:ℚ) < 1))]
    with η hn hf (hη : η < 1)
  constructor
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hn a ha
  · intro p hp q hq m n hm hnn hor
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    by_cases hab : a = b
    · subst b
      exact gap_same (hn a ha m hm).1 (hn a ha n hnn).1
        (tilt_inj ((le_abs_self n).trans hnn |>.trans_lt hη)
          ((le_abs_self m).trans hm |>.trans_lt hη) (hor.resolve_left (by simp)).symm)
    · exact hf a ha b hb m n hm hnn hab

end Side
end Unbalanced.Grid
