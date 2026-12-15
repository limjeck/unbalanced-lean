module

public import Unbalanced.Grid.Packing

/-!
# The array lemma

For a fixed grid, send every descending wire through both concave
lists of sites. The conclusion holds for all sufficiently small
homotheties and, after each of them, all sufficiently small positive ε.
-/

@[expose] public section

namespace Unbalanced.Grid

open Finset Filter
open scoped Topology

variable {q : ℕ} {ω τ β η L L' l₁ h₁ l₂ h₂ r ε : ℚ} {hω : 0 < ω}
  {A B : Finset ℚ} {F : Finset Wire}

def imageWire (ω r ε : ℚ) (x : Index × Wire) := (copy ω ε x.1).line r x.2

structure ArrayData (hω : 0 < ω) (τ β η L L' l₁ h₁ l₂ h₂ : ℚ)
    (A B : Finset ℚ) (F : Finset Wire) (r ε : ℚ) : Prop where
  good : ∀ i ∈ A ×ˢ B, (copy ω ε i).Good L L'
  lower : ∀ i ∈ A ×ˢ B, -β < (copy ω ε i).slope (-η)
  low : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, |((copy ω ε i).line r w).slope| < β
  distinct : Set.InjOn (fun x => (imageWire ω r ε x).slope) ↑((A ×ˢ B) ×ˢ F)
  left : (west hω).EndData B F τ l₁ h₁ r ε
  right : (east ω).EndData A F τ l₂ h₂ r ε
  first : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, let Q := (west hω).site r ε (i.2,w)
      height Q.x ((copy ω ε i).line r w) = Q.z
  second : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, let Q := (east ω).site r ε (i.1,w)
      height Q.x ((copy ω ε i).line r w) = Q.z

namespace Packed

variable (hp : Packed q hω τ β L L' η A B)
include hp

theorem time_base {i : Index} (hi : i ∈ A ×ˢ B) {m : ℚ} (hm : |m| ≤ η) :
    0 < (copy ω 0 i).time m :=
  (hp.sep.good _ hi).time_pos (by linarith [(abs_le.mp hm).1, hp.small])

theorem eventually_low {i : Index} (hi : i ∈ A ×ˢ B) {m : ℚ} (hm : |m| ≤ η) :
    ∀ᶠ ε in smallPos, |(copy ω ε i).slope m| < β := by
  have hc := copy_varies ω i (continuousAt_id (x := (0:ℚ))) rfl
  exact eventually_small ((hc.slope continuousAt_const (hp.time_base hi hm).ne').abs.eventually_lt
    continuousAt_const (hp.bounds.low i hi m hm))

theorem distinct_base (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    Set.InjOn (fun x : Index × Wire => (copy ω 0 x.1).slope x.2.slope) ↑((A ×ˢ B) ×ˢ F) := by
  rintro ⟨i,w⟩ hw ⟨j,v⟩ hv he
  obtain ⟨hi',hw'⟩ := mem_product.mp hw
  obtain ⟨hj',hv'⟩ := mem_product.mp hv
  have h₁ := hm w hw'
  have h₂ := hm v hv'
  have hij : i = j := by
    by_contra hn
    exact hp.bounds.apart i hi' j hj' hn _ _ h₁ h₂ he
  subst j
  refine Prod.ext rfl (hi hw' hv' ?_)
  dsimp at he
  rcases lt_trichotomy w.slope v.slope with h | h | h
  · exact ((Map.slope_lt (hp.sep.good i hi').pos (hp.time_base hi' h₁)
      (hp.time_base hi' h₂) h).ne he).elim
  · exact h
  · exact ((Map.slope_lt (hp.sep.good i hi').pos (hp.time_base hi' h₂)
      (hp.time_base hi' h₁) h).ne he.symm).elim

theorem eventually_distinct_slopes (hm : ∀ w ∈ F, |w.slope| ≤ η)
    (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ ε in smallPos, Set.InjOn (fun x : Index × Wire => (copy ω ε x.1).slope x.2.slope)
      ↑((A ×ˢ B) ×ˢ F) := by
  let G := (A ×ˢ B) ×ˢ F
  have hc (x) (hx : x ∈ G) :
      ContinuousAt (fun ε => (copy ω ε x.1).slope x.2.slope) 0 :=
    (copy_varies ω _ continuousAt_id rfl).slope continuousAt_const
      (hp.time_base (mem_product.mp hx).1 (hm _ (mem_product.mp hx).2)).ne'
  have he : ∀ᶠ ε in 𝓝 (0:ℚ), ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      (copy ω ε x.1).slope x.2.slope ≠ (copy ω ε y.1).slope y.2.slope := by
    refine (eventually_all_finset _).mpr fun x hx => (eventually_all_finset _).mpr fun y hy => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventually_distinct (hc x hx) (hc y hy)
      (fun he => h (hp.distinct_base hm hi hx hy he))).mono fun _ hh _ => hh
  filter_upwards [eventually_small he] with ε hε x hx y hy he
  exact by_contra fun hn => hε _ hx _ hy hn he

/-- All the parameters controlling the copies are chosen uniformly,
apart from the final two small parameters. -/
theorem array (hL : -1 ≤ L') (hw : l₁ < -ω ∧ -ω < h₁) (he : l₂ < 3 ∧ 3 < h₂)
    (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, ArrayData hω τ β η L L' l₁ h₁ l₂ h₂ A B F r ε := by
  have hw' := hp.westSp.endData (l := l₁) (h := h₁)
    (by rw [west_slope]; exact hw.1) (by rw [west_slope]; exact hw.2) hm hi
  have he' := hp.eastSp.endData (l := l₂) (h := h₂)
    (by rw [east_slope]; exact he.1) (by rw [east_slope]; exact he.2) hm hi
  have hg : ∀ᶠ ε in smallPos, ∀ i ∈ A ×ˢ B, (copy ω ε i).Good L L' ∧
      (grid i.1 i.2 ε).det ≠ 0 ∧ |(copy ω ε i).slope (-η)| < β ∧
      ∀ w ∈ F, |(copy ω ε i).slope w.slope| < β := by
    refine (eventually_all_finset _).mpr fun i hi' => ?_
    have h₁ := (copy_varies ω i continuousAt_id rfl).good hL (hp.sep.good i hi')
    have h₂ := (grid_varies i.1 i.2).1.eventually_ne (y := 0) (by simp)
    exact (eventually_small h₁).and ((eventually_small h₂).and
      ((hp.eventually_low hi' (m := -η) (by simp [abs_of_pos hp.pos])).and
        ((eventually_all_finset _).mpr fun w hw => hp.eventually_low hi' (hm w hw))))
  filter_upwards [hw', he'] with r hw'' he''
  filter_upwards [hw'', he'', hg, hp.eventually_distinct_slopes hm hi] with ε hW hD hG hd
  refine ⟨fun i h => (hG i h).1, fun i h => (abs_lt.mp (hG i h).2.2.1).1,
    fun i h => (hG i h).2.2.2, hd, hW, hD, ?_, ?_⟩
  · intro i hi' w hw
    have := abs_le.mp (hm w hw)
    exact column hω (by linarith [hp.small])
      ((hG i hi').1.time_pos (by linarith [hp.small])) (hG i hi').2.1
      (hW.meets _ (mem_product.mpr ⟨(mem_product.mp hi').2, hw⟩))
  · intro i hi' w hw
    have := abs_le.mp (hm w hw)
    exact row hω (by linarith [hp.small])
      ((hG i hi').1.time_pos (by linarith [hp.small])) (hG i hi').2.1
      (hD.meets _ (mem_product.mpr ⟨(mem_product.mp hi').1, hw⟩))

end Packed

namespace ArrayData

variable (h : ArrayData hω τ β η L L' l₁ h₁ l₂ h₂ A B F r ε)

include h

theorem card_west : ((west hω).sites B F r ε).card = B.card * F.card := by
  rw [Side.sites, card_image_of_injOn, card_product]
  exact fun _ hx _ hy he => h.left.times hx hy (congrArg Point.x he)

theorem card_east : ((east ω).sites A F r ε).card = A.card * F.card := by
  rw [Side.sites, card_image_of_injOn, card_product]
  exact fun _ hx _ hy he => h.right.times hx hy (congrArg Point.x he)

end ArrayData
end Unbalanced.Grid
