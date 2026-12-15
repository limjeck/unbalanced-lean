module

public import Unbalanced.Step.Groups

/-!
# Closing a finite step on the diagonal

The short ascent ends below H. From there the return entries lead
to the final blank. We check all the comparisons required to keep
this drawing available for later bending.
-/

@[expose] public section

namespace Unbalanced.Step.Route

open Finset

variable {ω L t α : ℚ} {D B : Picture} {W E V Z S : Finset Point} {G H : Finset Wire}
  {P X Q C : Point} {A T R : Chain} {k M n : ℕ} {w : Wire}
  (s : Route k M n ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)

include s

theorem back_all (hr : Arrival t k (-α) Q C Z H) (hw : w ∈ family D G H A T R) :
    BackPass Q Z H w := by
  have below (hd : Desc w) (hh : height Q.x w < Q.z) : BackPass Q Z H w :=
    .inr (.inr ⟨hr.below_right hh hd (s.climb.end_below s.param).le,hd⟩)
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact below hd (s.check_desc hm hd).2.2
    · have hL := (s.deck.pos.flight _ hm).high s.deck.pos.range.small hd
      refine .inr (.inl ⟨⟨(s.check_asc hm hd).2.2.le,?_⟩,by linarith [s.param.steep]⟩)
      intro Y hy hn
      have hh := (hr.panel.span.span _ hy).1
      have hz : Y.z = Y.x := hr.onH _ hy hn
      exact s.deck.upward s.param hm hd (by linarith [s.ends_time.1])
        (by linarith [s.ends_time.1])
  · exact below (Departure.desc s.param s.depart hm) (s.check_west (.inr hm)).2
  · exact below (by unfold Desc; linarith [s.west_slopes hm,s.param.pos]) (s.check_west (.inl hm)).2
  · exact below (by unfold Desc; linarith [s.down.slopes hm,s.param.pos]) (s.check_down hm).2
  · refine .inr (.inl ⟨hr.above_right (s.last_weak hm).2 ?_,by linarith [s.climb_slopes hm,s.param.steep]⟩)
    linarith [(s.climb.arc.slopes w hm).1,s.param.tolerance]
  · exact .inl hm

theorem under_west (Y) (hy : Y ∈ closedVerts P X A.inner) : Y.z < Y.x := by
  have ht := (s.west.arc.span.span _ hy).1
  have hh := (s.west.arc.band hy).2
  have hs : -ω+2*t < 0 := by linarith [s.param.narrow,s.param.pos]
  linarith [mul_nonpos_of_nonpos_of_nonneg hs.le (sub_nonneg.mpr ht),s.west.start_below s.param]

theorem under_climb (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) : Y.z < Y.x := by
  have hh := s.climb.end_below s.param
  have he := s.climb.arc.fits.clear_from_right (d := .upper) (w := through Q 1)
    (by simp [s.climb.arc.finish]) (fun v hw => by
      change 1 < v.slope
      linarith [s.climb_slopes hw,s.param.steep])
  have hm : Y.z ≤ height Y.x (through Q 1) := by
    rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · rw [s.climb.arc.start] at he; exact he.2.le
    · simp
    · exact (he.1.2.2 _ hy).le
  rw [height_through] at hm
  linarith

theorem below (Y) (hy : Y ∈ closedVerts P Q (traverse ω X A T R).inner) : Y.z < Y.x := by
  simp only [traverse,Chain.inner,closedVerts_union,mem_union] at hy
  rcases hy with hy | hy | hy
  · exact s.under_west _ hy
  · rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · exact s.under_west _ s.west.arc.span.right
    · exact s.under_climb _ s.climb.arc.span.left
    obtain ⟨hx,hz⟩ := s.down.inside Y hy
    have hh := (abs_le.mp hz).2
    dsimp only [strip] at hh
    linarith [mul_pos s.param.pos (show 0 < Y.x by linarith),s.param.small]
  · exact s.under_climb _ hy

theorem assembly (r : Range α L) (ha : 3*ω < α) (hr : Arrival t k (-α) Q B.A Z H)
    (hb : B.Position (ω/100) L) (hem : B.F = ∅) (hflat : ∀ Y ∈ B.V, OnH Y)
    (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y) :
    Assembly k α (ω/100) L (-ω+3*t) (-ω+4*t) (3-4*t) (3-3*t)
      D B V Z P Q (traverse ω X A T R) G H (family D G H A T R) := by
  have east (w) (hw : w ∈ H) := s.climb.entry_east s.param hr hw
  have high (w) (hw : w ∈ H) := Arrival.high hr s.param hw
  refine ⟨r,by linarith [s.param.pos],s.deck.pos,hb,hem,hflat,s.depart,hr,
    fun _ hw => Departure.desc s.param s.depart hw,fun _ hw => by linarith [high _ hw,r.steep],
    s.middle ?_,s.below,fun _ hw => mem_family.mpr (.inl hw),Subset.refl _,
    fun _ hw => s.flight ha high hw,fun _ hw => (s.before_all east hw).starts,
    fun _ hw => (s.before_all east hw).front,fun _ hw => s.back_all hr hw,s.anchors east hoff⟩
  intro w hw
  refine ⟨east _ hw,(hr.lines _ hw).1.ge,fun v hv => ?_⟩
  linarith [(hr.lines _ hw).2.2,(s.climb.arc.slopes _ hv).1,s.param.tolerance]

end Unbalanced.Step.Route
