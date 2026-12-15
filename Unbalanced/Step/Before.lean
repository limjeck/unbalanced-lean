module

public import Unbalanced.Step.Crossings

/-!
# Signs on the part preceding the first arc

These tests also apply in the closing step. The last field records
every possible contact on the old picture for checking uniqueness of
anchors in the next step.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

structure Before (D : Picture) (ω : ℚ) (P X : Point) (V : Finset Point)
    (G : Finset Wire) (T : Chain) (w : Wire) : Prop where
  front : FrontPass D (ω/100) P V G w
  starts : Starts D.A w
  hit : ∀ Y ∈ D.V, height Y.x w = Y.z →
    w ∈ D.F ∨ (w ∈ G ∧ Y = D.B) ∨ w ∈ nonentries X T.lines

namespace Route

variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)

include s

theorem first_h : OnH D.B := s.deck.pos.finish

theorem at_start (hw : w ∈ D.F) : Starts D.A w := by
  have hh := s.deck.pos.flanks _ hw
  by_cases hd : Desc w <;> simp only [Flanks,Starts,hd,↓reduceIte] at hh ⊢ <;> exact hh.1

theorem bridge_below (hd : Desc w) (hp : height P.x w < P.z)
    (hh : height D.B.x w < D.B.z) : Passes .lower V P w := by
  refine ⟨neg_le_neg hp.le,?_⟩
  intro Y hy hn
  have hz : Y.z = Y.x := s.depart.onH Y hy hn
  have he : D.B.z = D.B.x := s.first_h
  have ht := (s.depart.panel.span.span _ hy).1
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hd)) (sub_nonneg.mpr ht)]

theorem before_old (hw : w ∈ D.F) : Before D ω P X V G T w := by
  refine ⟨.inr ⟨.fixed hw,?_⟩,s.at_start hw,fun _ _ _ => .inl hw⟩
  have hh := s.deck.pos.flanks _ hw
  by_cases hd : Desc w
  · simp only [Flanks,hd,↓reduceIte] at hh
    exact ⟨.lower,s.bridge_below hd (s.check_desc hw hd).2.1 hh.2⟩
  · simp only [Flanks,hd,↓reduceIte] at hh
    refine ⟨.upper,(s.check_asc hw hd).2.1.le,?_⟩
    intro Y hy hn
    have hz : Y.z = Y.x := s.depart.onH Y hy hn
    have he : D.B.z = D.B.x := s.first_h
    have ht := (s.depart.panel.span.span _ hy).1
    change Y.z < height Y.x w
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hd)) (sub_nonneg.mpr ht)]

theorem before_depart (hw : w ∈ G) : Before D ω P X V G T w := by
  have hd := Departure.desc s.param s.depart hw
  have hp := (s.depart.tips _ hw).1
  have hh (Y) (hy : Y ∈ D.V) (ht : Y.x < D.B.x) :=
    before_diagonal hd ht (s.deck.pos.under _ hy) s.first_h hp
  refine ⟨.inl hw,?_,?_⟩
  · simp only [Starts,hd,↓reduceIte]
    exact hh _ s.deck.pos.span.left s.deck.pos.span.time
  · intro Y hy he
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with ht | ht
    · exact .inr (.inl ⟨hw,s.deck.pos.span.inj hy s.deck.pos.span.right ht⟩)
    · exact ((hh _ hy ht).ne he.symm).elim

theorem before_above (hs : w.slope ≤ -ω+3*t) (hp : P.z ≤ height P.x w) :
    Before D ω P X V G T w := by
  have hd : Desc w := by unfold Desc; linarith [s.param.narrow,s.param.pos]
  have hb := s.depart.above_left hp hs
  have ha : D.B.z < height D.B.x w :=
    hb.2 _ s.depart.panel.span.left (fun h => s.depart.panel.span.time.ne (congrArg Point.x h))
  have hh (Y) (hy : Y ∈ D.V) : Y.z < height Y.x w := by
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with ht | ht
    · rwa [s.deck.pos.span.inj hy s.deck.pos.span.right ht]
    exact before_diagonal hd ht (s.deck.pos.under _ hy) s.first_h ha.le
  exact ⟨.inr ⟨.side .upper hh, .upper,hb⟩,by simp [Starts,hd,hh _ s.deck.pos.span.left],
    fun _ hy he => ((hh _ hy).ne he.symm).elim⟩

theorem before_west (hw : w ∈ A.lines) : Before D ω P X V G T w :=
  s.before_above (by linarith [(s.west.arc.slopes _ hw).2,s.param.tolerance]) (s.first_weak hw).1

theorem before_below (hs : 2 < w.slope) (hp : height P.x w < P.z) :
    Before D ω P X V G T w := by
  have hd : ¬Desc w := not_lt.mpr (by linarith : 1 ≤ w.slope)
  have hc : P.z < P.x := s.west.start_below s.param
  have hb := s.depart.below_left hp hd hc.le
  have hh (Y) (hy : Y ∈ D.V) : height Y.x w < Y.z := by
    have ht := (s.deck.pos.span.span _ hy).2.trans_lt s.depart.panel.span.time
    have hm := mul_lt_mul_of_pos_right hs (sub_pos.mpr ht)
    unfold height at hp ⊢
    rcases s.deck.near Y hy with h | h
    · linarith [s.first_bounds.1,s.first_bounds.2,abs_lt.mp h.1,abs_lt.mp h.2,s.param.small]
    · unfold OnH at h; linarith
  exact ⟨.inr ⟨.side .lower (fun _ hy => neg_lt_neg (hh _ hy)),.lower,hb⟩,
    by simp [Starts,hd,hh _ s.deck.pos.span.left],fun _ hy he => ((hh _ hy).ne he).elim⟩

theorem before_climb (hw : w ∈ R.lines) : Before D ω P X V G T w :=
  s.before_below (s.param.steep.trans (s.climb_slopes hw)) (s.check_climb hw).2

theorem before_down (hw : w ∈ T.lines) : Before D ω P X V G T w := by
  by_cases he : height X.x w = X.z
  · exact s.before_above (by linarith [(s.down.entries _ hw he).2,s.param.tolerance,s.param.pos])
      ((s.down_left hw).2.1 he).le
  obtain ⟨_,hs,Y,hy,hh⟩ := s.down.other _ hw he
  have hl : w.slope < -(ω/100) := by linarith [s.param.pos]
  have hd : Desc w := by unfold Desc; linarith [s.param.pos]
  have hp := s.deck.pos
  have hr := s.deck.inside Y hy
  have hm := hp.sources hy
  have ha := hp.span.rise _ hp.span.left _ hm hr.1
  have hb := hp.span.rise _ hm _ hp.span.right hr.2
  have h₁ : D.A.z < height D.A.x w := by
    have h := (lt_secant_iff hr.1).mp (hl.trans ha)
    rwa [through_eq hh] at h
  have h₂ : height D.B.x w < D.B.z := by
    have h := (secant_gt hr.2).mp (hl.trans hb)
    unfold height at *
    linarith
  exact ⟨.inr ⟨.target hl ⟨Y,hy,hh⟩,.lower,s.bridge_below hd ((s.down_left hw).2.2 he) h₂⟩,
    by simp [Starts,hd,h₁],fun _ _ _ => .inr (.inr (mem_filter.mpr ⟨hw,he⟩))⟩

end Route
end Unbalanced.Step
