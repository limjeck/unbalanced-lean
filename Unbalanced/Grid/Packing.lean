module

public import Unbalanced.Grid.Continuity

/-!
# Placing the array before choosing the input drawing

The scale δ first separates the centres and the horizontal directions.
The next parameter η gives a uniform bound on the incoming slopes.
-/

@[expose] public section

namespace Unbalanced.Grid

open Finset Filter
open scoped Topology

variable {ω τ β L L' η : ℚ} {A B : Finset ℚ} {i j : Index}

/-- Properties of the unperturbed maps for a fixed choice of δ. -/
structure Separated (ω τ β L L' : ℚ) (I : Finset Index) : Prop where
  good : ∀ i ∈ I, (copy ω 0 i).Good L L'
  close : ∀ i ∈ I, |centre ω i| < τ
  low : ∀ i ∈ I, |(copy ω 0 i).slope 0| < β
  distinct : Set.InjOn (centre ω) ↑I
  slopes : Set.InjOn (fun i => (copy ω 0 i).slope 0) ↑I

theorem scale_good (hL : L < L') (hR : drift ω i < 0) :
    ∀ᶠ δ in smallPos, (copy ω 0 (scale δ i)).Good L L' := by
  have hc := scale_varies ω i
  have hd : 0 < (copy ω 0 (scale 0 i)).det := by simp [copy_scale, Map.det]
  have ht (m) : 0 < (copy ω 0 (scale 0 i)).time m := by simp [copy_scale, Map.time]
  have hh : L < (copy ω 0 (scale 0 i)).slope L' := by
    simpa [copy_scale, Map.slope, Map.time, Map.rise] using hL
  filter_upwards [eventually_pos, eventually_small (hc.det.eventually_const_lt hd),
    eventually_small ((hc.time continuousAt_const).eventually_const_lt (ht (-1))),
    eventually_small ((hc.slope continuousAt_const (ht L').ne').eventually_const_lt hh)]
    with δ hδ h₁ h₂ h₃
  refine ⟨h₁, ?_, h₂, h₃⟩
  rw [copy_scale]
  exact mul_neg_of_pos_of_neg hδ hR

theorem scale_near (ω : ℚ) (hτ : 0 < τ) (hβ : 0 < β) (i : Index) :
    ∀ᶠ δ in smallPos, |centre ω (scale δ i)| < τ ∧ |(copy ω 0 (scale δ i)).slope 0| < β := by
  simp only [centre_scale, slope_scale]
  apply eventually_small
  rw [eventually_and]
  constructor <;> apply ContinuousAt.eventually_lt <;>
    first | fun_prop (disch := simp) | simp [hτ, hβ]

theorem eventually_distinct {α : Type*} [TopologicalSpace α] {a : α} {f g : α → ℚ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hne : f a ≠ g a) :
    ∀ᶠ x in 𝓝 a, f x ≠ g x :=
  ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ h => sub_ne_zero.mp h

theorem scale_ne (ω : ℚ) (hs : sum i ≠ sum j) (hh : shear i ≠ shear j) :
    ∀ᶠ δ in smallPos, centre ω (scale δ i) ≠ centre ω (scale δ j) ∧
      (copy ω 0 (scale δ i)).slope 0 ≠ (copy ω 0 (scale δ j)).slope 0 := by
  have h₁ : ∀ᶠ δ in 𝓝 (0:ℚ),
      sum i / (1 + δ * shear i + δ * drift ω i) ≠ sum j / (1 + δ * shear j + δ * drift ω j) := by
    apply eventually_distinct
    all_goals first | fun_prop (disch := simp) | simp [hs]
  have h₂ : ∀ᶠ δ in 𝓝 (0:ℚ),
      -shear i / (1 + δ * drift ω i) ≠ -shear j / (1 + δ * drift ω j) := by
    apply eventually_distinct
    all_goals first | fun_prop (disch := simp) | simp [hh]
  filter_upwards [eventually_pos, eventually_small h₁, eventually_small h₂] with δ hd ha hb
  simp only [centre_scale, slope_scale, ne_eq, mul_right_inj' hd.ne']
  exact ⟨ha,hb⟩

theorem Coords.separated (hc : Coords A B) (hω : 0 < ω) (hτ : 0 < τ)
    (hβ : 0 < β) (hL : L < L') :
    ∀ᶠ δ in smallPos, Separated ω τ β L L' (A.image (δ * ·) ×ˢ B.image (δ * ·)) := by
  let I := A ×ˢ B
  have hg : ∀ᶠ δ in smallPos, ∀ i ∈ I, (copy ω 0 (scale δ i)).Good L L' :=
    (eventually_all_finset _).mpr fun _ hi => scale_good hL (hc.drift_neg hω hi)
  have hn : ∀ᶠ δ in smallPos, ∀ i ∈ I,
      |centre ω (scale δ i)| < τ ∧ |(copy ω 0 (scale δ i)).slope 0| < β :=
    (eventually_all_finset _).mpr fun i _ => scale_near ω hτ hβ i
  have he : ∀ᶠ δ in smallPos, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      centre ω (scale δ i) ≠ centre ω (scale δ j) ∧
      (copy ω 0 (scale δ i)).slope 0 ≠ (copy ω 0 (scale δ j)).slope 0 := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (scale_ne ω (fun e => h (hc.first hi hj e)) (fun e => h (hc.second hi hj e))).mono
      fun _ hh _ => hh
  filter_upwards [hg, hn, he] with δ hg' hn' he'
  rw [product_scaled]
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hg' i hi
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hn' i hi).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hn' i hi).2
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg (scale δ) (by_contra fun h => (he' i hi j hj h).1 hxy)
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg (scale δ) (by_contra fun h => (he' i hi j hj h).2 hxy)

structure Bounds (ω β η : ℚ) (I : Finset Index) : Prop where
  low : ∀ i ∈ I, ∀ m : ℚ, |m| ≤ η → |(copy ω 0 i).slope m| < β
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
    (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n

theorem Separated.bounds {I : Finset Index} (hs : Separated ω τ β L L' I) :
    ∀ᶠ η in smallPos, Bounds ω β η I := by
  have hz (i) (hi : i ∈ I) : (copy ω 0 i).time 0 ≠ 0 :=
    ((hs.good _ hi).time_pos (by norm_num)).ne'
  have hl : ∀ᶠ η in smallPos, ∀ i ∈ I, ∀ m : ℚ, |m| ≤ η → |(copy ω 0 i).slope m| < β := by
    refine (eventually_all_finset _).mpr fun i hi => eventually_abs ?_
    exact ((Map.const _).slope continuousAt_id (hz i hi)).abs.eventually_lt
      continuousAt_const (hs.low i hi)
  have ha : ∀ᶠ η in smallPos, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ m n : ℚ, |m| ≤ η → |n| ≤ η → (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hh : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), (copy ω 0 i).slope t.1 ≠ (copy ω 0 j).slope t.2 := by
      apply eventually_distinct
      · exact (Map.const _).slope (by fun_prop) (hz i hi)
      · exact (Map.const _).slope (by fun_prop) (hz j hj)
      · exact fun h => he (hs.slopes hi hj h)
    exact (eventually_box (P := fun m n => (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n) hh).mono
      fun _ h _ => h
  filter_upwards [hl, ha] with η hl' ha'
  exact ⟨hl', ha'⟩

/-- All choices that must be made before requesting the preceding drawing. -/
structure Packed (q : ℕ) (hω : 0 < ω) (τ β L L' η : ℚ) (A B : Finset ℚ) : Prop where
  rows : A.card = q
  cols : B.card = q
  pos : 0 < η
  small : η < 1/2
  sep : Separated ω τ β L L' (A ×ˢ B)
  bounds : Bounds ω β η (A ×ˢ B)
  westSp : (west hω).Spaced B τ η
  eastSp : (east ω).Spaced A τ η

theorem pack (q : ℕ) (hω : 0 < ω) (hτ : 0 < τ) (hβ : 0 < β) (hL : L < L') :
    ∃ η A B, Packed q hω τ β L L' η A B := by
  obtain ⟨A,B,ha,hb,hc⟩ := coords q
  obtain ⟨δ,hd,hs,hw,he⟩ := (eventually_pos.and ((hc.separated hω hτ hβ hL).and
    (((west hω).spacing B hτ).and ((east ω).spacing A hτ)))).exists
  obtain ⟨η,hη,hη',hl,hw',he'⟩ := (eventually_pos.and
    ((eventually_small (gt_mem_nhds (by norm_num : (0:ℚ) < 1/2))).and
      (hs.bounds.and (hw.and he)))).exists
  have inj : Function.Injective (δ * ·) := fun _ _ h => mul_left_cancel₀ hd.ne' h
  exact ⟨η, _, _, (card_image_of_injective A inj).trans ha,
    (card_image_of_injective B inj).trans hb, hη, hη', hs, hl, hw', he'⟩

end Unbalanced.Grid
