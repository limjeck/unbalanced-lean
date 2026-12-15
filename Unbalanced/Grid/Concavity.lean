module

public import Unbalanced.Grid.Intersection

/-!
# Strict concavity for the actual finite family

The sites and their supports vary continuously in the two small
parameters, even at their common origin. We take the homothety first.
-/

@[expose] public section

namespace Unbalanced.Grid

open Filter Finset
open scoped Topology

/-- Intercept in the coordinates (x − z, z). -/
def offset (w : Wire) := w.intercept / (1 - w.slope)

namespace Side

variable (s : Side)

def site (r ε : ℚ) (i : ℚ × Wire) :=
  s.point i.1 (tilt i.2.slope) (r * offset i.2) ε

def sites (G : Finset ℚ) (F : Finset Wire) (r ε : ℚ) :=
  (G ×ˢ F).image (s.site r ε)

def Near (τ : ℚ) (P : Point) := |P.x - s.T| < τ ∧ |P.z| < τ

/-- Data at one end of the array, for all group-wire pairs at once. -/
structure EndData (G : Finset ℚ) (F : Finset Wire) (τ l h r ε : ℚ) : Prop where
  meets : ∀ i ∈ G ×ˢ F, s.Meets i.1 (tilt i.2.slope) (r * offset i.2) ε (s.site r ε i)
  near : ∀ P ∈ s.sites G F r ε, s.Near τ P
  times : Set.InjOn (fun i => (s.site r ε i).x) ↑(G ×ˢ F)
  concave : ConcaveSites l h (s.sites G F r ε)

variable {s} {τ l h η p q u v : ℚ}

theorem continuous_sys (h : s.Regular p u) (b : ℚ) :
    ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).det) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => (s.point p u (t.1*b) t.2).x) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => (s.point p u (t.1*b) t.2).z) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => s.disp p u (t.1*b) t.2) (0,0) := by
  have hd : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).det) (0,0) := by
    dsimp only [sys, Lin2.det]
    fun_prop
  have hn : (s.sys p u (0*b) 0).det ≠ 0 := by rw [det_zero]; exact h.1.ne'
  have hx : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).X) (0,0) := by
    unfold Lin2.X
    apply ContinuousAt.div _ hd hn
    dsimp only [sys]
    fun_prop
  have hy : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).Y) (0,0) := by
    unfold Lin2.Y
    apply ContinuousAt.div _ hd hn
    dsimp only [sys]
    fun_prop
  exact ⟨hd, by dsimp only [point]; fun_prop, hx, by unfold disp; fun_prop⟩

theorem close_site (hc : s.Close τ p u) (b : ℚ) :
    ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), s.Meets p u (t.1*b) t.2 (s.point p u (t.1*b) t.2) ∧
      s.Near τ (s.point p u (t.1*b) t.2) := by
  obtain ⟨hd, hx, hz, _⟩ := continuous_sys hc.1 b
  have hdet := hd.eventually_ne (y := 0) (by simp [hc.1.1.ne'])
  refine eventually_and.mpr ⟨hdet.mono fun _ h => meets h, ?_⟩
  unfold Near
  rw [eventually_and]
  constructor <;> apply ContinuousAt.eventually_lt <;> try fun_prop
  · simpa using hc.2.2
  · simpa using hc.2.1

theorem between (s : Side) (hl : l < 1 / s.along) (hh : 1 / s.along < h) (p u : ℚ) :
    ∀ᶠ ε in 𝓝 (0:ℚ), s.σ * s.axis p u ε < 0 ∧
      l < 1 / s.axis p u ε ∧ 1 / s.axis p u ε < h := by
  have hn : s.along ≠ 0 := right_ne_zero_of_mul s.orientation.ne
  have ha : ContinuousAt (fun ε => s.axis p u ε) 0 := by unfold axis; fun_prop
  have hd : ContinuousAt (fun ε => 1 / s.axis p u ε) 0 := by fun_prop (disch := simp [hn])
  simp only [eventually_and]
  exact ⟨ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    (by simpa only [axis_zero, along] using s.orientation),
    ContinuousAt.eventually_lt (by fun_prop) hd (by simpa using hl),
    ContinuousAt.eventually_lt hd (by fun_prop) (by simpa using hh)⟩

theorem strict_gap (hp : s.Regular p u) (hq : s.Regular q v) (hg : 0 < s.gap p u q v)
    (b c : ℚ) :
    ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), s.disp q v (t.1*c) t.2 <
      s.disp p u (t.1*b) t.2 + s.tangent p u *
      ((s.point q v (t.1*c) t.2).z - (s.point p u (t.1*b) t.2).z) := by
  obtain ⟨_, _, hz, hd⟩ := continuous_sys hp b
  obtain ⟨_, _, hz', hd'⟩ := continuous_sys hq c
  apply ContinuousAt.eventually_lt hd'
  · fun_prop
  · simp only [zero_mul, point_zero, disp_zero hp, disp_zero hq]
    exact sub_pos.mp hg

variable {F : Finset Wire} {G : Finset ℚ}

theorem Spaced.endData (hs : s.Spaced G τ η) (hl : l < 1 / s.along) (hh : 1 / s.along < h)
    (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, s.EndData G F τ l h r ε := by
  let I := G ×ˢ F
  let U (i : ℚ × Wire) := tilt i.2.slope
  let m (i : ℚ × Wire) (ε : ℚ) := 1 / s.axis i.1 (U i) ε
  have hc (i) (hi : i ∈ I) : s.Close τ i.1 (U i) := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    exact hs.1 i.1 ha _ (hm _ hb)
  have he : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), ∀ i ∈ I,
      s.Meets i.1 (U i) (t.1 * offset i.2) t.2 (s.site t.1 t.2 i) ∧ s.Near τ (s.site t.1 t.2 i) :=
    (eventually_all_finset _).mpr fun i hi => close_site (hc i hi) _
  have ha : ∀ᶠ ε in smallPos, ∀ i ∈ I,
      s.σ * s.axis i.1 (U i) ε < 0 ∧ l < m i ε ∧ m i ε < h :=
    (eventually_all_finset _).mpr fun i _ => eventually_small (s.between hl hh _ _)
  have hg : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      s.disp j.1 (U j) (t.1 * offset j.2) t.2 <
        s.disp i.1 (U i) (t.1 * offset i.2) t.2 + s.tangent i.1 (U i) *
        ((s.site t.1 t.2 j).z - (s.site t.1 t.2 i).z) := by
    refine (eventually_all_finset _).mpr fun i hai => (eventually_all_finset _).mpr fun j haj => ?_
    by_cases hne : i = j
    · exact Eventually.of_forall fun _ h' => (h' hne).elim
    obtain ⟨hi₁, hi₂⟩ := mem_product.mp hai
    obtain ⟨hj₁, hj₂⟩ := mem_product.mp haj
    have hor : i.1 ≠ j.1 ∨ i.2.slope ≠ j.2.slope := by
      by_contra! h
      exact hne (Prod.ext h.1 (hi hi₂ hj₂ h.2))
    have hg' := hs.2 _ hi₁ _ hj₁ _ _ (hm _ hi₂) (hm _ hj₂) hor
    exact (strict_gap (hc i hai).1 (hc j haj).1 hg' (offset i.2) (offset j.2)).mono
      fun _ hh _ => hh
  filter_upwards [eventually_two he, eventually_two hg] with r hr hrg
  filter_upwards [hr, hrg, ha, eventually_pos] with ε he' hg' ha' hε
  have hsup (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hne : i ≠ j) :
      (s.site r ε j).z < height (s.site r ε j).x (through (s.site r ε i) (m i ε)) :=
    support hε (ha' i hi).1 (hg' i hi j hj hne)
  have hco : Supported l h (s.sites G F r ε) := by
    intro P hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    refine ⟨m i ε, (ha' i hi).2.1, (ha' i hi).2.2, ?_⟩
    intro Q hQ hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
    exact hsup i hi j hj fun e => hn (congrArg (s.site r ε) e.symm)
  refine ⟨fun i hi => (he' i hi).1, ?_, ?_, hco.concave⟩
  · intro P hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact (he' i hi).2
  · intro i hi j hj hx
    by_contra hne
    have hpt := hco.concave.times (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hx
    have hlt := hsup i hi j hj hne
    rw [hpt, height_through_self] at hlt
    exact lt_irrefl _ hlt

end Side
end Unbalanced.Grid
