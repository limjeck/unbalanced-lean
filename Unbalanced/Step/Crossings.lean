module

public import Unbalanced.Step.Central

/-!
# Crossings of the traverse

Copied descending wires go up at a first-arc junction and down on
the ascent. Copied ascending wires pass over the whole traverse,
including its extended version in the closing step.
-/

@[expose] public section

namespace Unbalanced.Step.Route

open Finset

variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)

include s

theorem first_bounds : 4/5 ≤ P.x ∧ P.z ≤ 2*P.x-1/4 := by
  constructor <;> linarith [s.west.start,abs_lt.mp s.west.close,s.param.tiny]

theorem turn_bounds : 4/5 ≤ X.x ∧ X.z ≤ 2*X.x-1/4 := by
  have hh := s.west.nearW s.param
  constructor <;> linarith [abs_lt.mp hh.1,abs_lt.mp hh.2,s.param.small]

theorem end_bounds : Q.z ≤ 2*Q.x-1/4 := by
  linarith [s.climb.finish,s.ends,abs_lt.mp s.climb.height_end,s.param.tiny]

theorem climb_bounds (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) :
    4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4 := by
  have hs := s.climb.arc.span.span _ hy
  have hh := (K_region s.param.pos s.param.small).2.1
  have h := s.climb.arc.fits.clear_from_right (d := .upper) (w := through Q 2)
    (by simp [s.climb.arc.finish]) fun _ hv => s.param.steep.trans (s.climb_slopes hv)
  have he : Y.z ≤ height Y.x (through Q 2) := by
    rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · rw [s.climb.arc.start] at h; exact h.2.le
    · simp
    · exact (h.1.2.2 _ hy).le
  rw [height_through] at he
  exact ⟨by linarith,by linarith [s.end_bounds]⟩

theorem west_bounds (Y) (hy : Y ∈ closedVerts P X A.inner) :
    4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4 := by
  have ht := (s.west.arc.span.span _ hy).1
  have hh := (s.west.arc.band hy).2
  have hs : -ω+2*t < 0 := by linarith [s.param.narrow,s.param.pos]
  have hm := mul_nonpos_of_nonpos_of_nonneg hs.le (sub_nonneg.mpr ht)
  constructor <;> linarith [s.first_bounds.1,s.first_bounds.2]

theorem across_lower (h₁ : X.z < height X.x w) (h₂ : (K ω).z < height (K ω).x w) :
    T.Admits w :=
  (s.down.curved.clear_of_lower s.down.widths (w := w)
    (by rw [s.down.start]; exact h₁.le) (by rw [s.down.finish]; exact h₂.le)).admits s.down.fits

theorem check_desc (hw : w ∈ D.F) (hd : Desc w) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z ∧ height Q.x w < Q.z := by
  obtain ⟨⟨Y,hy,h₁⟩,Z,hz,h₂⟩ := s.deck.crosses _ hw hd
  have hm := abs_lt.mp ((s.deck.pos.flight w hw).low s.param.steep hd)
  have ha := s.west.arc.fits.crossing (d := .upper) (s.west.joints hy) h₁
    (fun v hv => show v.slope < w.slope by linarith [(s.west_slopes hv).2,s.param.pos])
  have hr := s.climb.arc.fits.crossing (d := .lower) (s.sites hz) h₂
    (fun v hv => neg_lt_neg (by linarith [s.climb_slopes hv,s.param.steep,s.param.small]))
  rw [s.west.arc.start,s.west.arc.finish] at ha
  rw [s.climb.arc.start,s.climb.arc.finish] at hr
  have hp : height P.x w < P.z := ha.2.1
  have hx : X.z < height X.x w := ha.2.2
  have hk : (K ω).z < height (K ω).x w := neg_lt_neg_iff.mp hr.2.1
  have hq : height Q.x w < Q.z := neg_lt_neg_iff.mp hr.2.2
  exact ⟨⟨⟨ha.1,⟨s.across_lower hx hk,hr.1,fun hh => (hk.ne hh.symm).elim⟩,
    fun hh => (hx.ne hh.symm).elim⟩,fun hh => (hp.ne hh).elim,fun hh => (hq.ne hh).elim⟩,hp,hq⟩

theorem check_asc (hw : w ∈ D.F) (hd : ¬Desc w) :
    Checked ω P X Q A T R G H w ∧ P.z < height P.x w ∧ Q.z < height Q.x w := by
  have hu (Y : Point) (hy : 4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4) :=
    s.deck.upward s.param hw hd hy.1 hy.2
  have hp := hu _ s.first_bounds
  have hx := hu _ s.turn_bounds
  have hr (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) := hu _ (s.climb_bounds Y hy)
  have hk := hr _ s.climb.arc.span.left
  have hq := hr _ s.climb.arc.span.right
  have hA : A.Clears .upper w :=
    ⟨by rw [s.west.arc.start]; exact hp.le,by rw [s.west.arc.finish]; exact hx.le,
      fun Y hy => hu Y (s.west_bounds Y (by simp [hy]))⟩
  have hR : R.Clears .upper w :=
    ⟨by rw [s.climb.arc.start]; exact hk.le,by rw [s.climb.arc.finish]; exact hq.le,
      fun Y hy => hr Y (by simp [hy])⟩
  exact ⟨⟨⟨hA.admits s.west.arc.fits,⟨s.across_lower hx hk,hR.admits s.climb.arc.fits,
    fun hh => (hk.ne hh.symm).elim⟩,fun hh => (hx.ne hh.symm).elim⟩,
    fun hh => (hp.ne hh.symm).elim,fun hh => (hq.ne hh.symm).elim⟩,hp,hq⟩

theorem check_return (hw : w ∈ H) (he : East ω w) (hh : Q.z ≤ height Q.x w)
    (hs : ∀ v ∈ R.lines, w.slope < v.slope) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z := by
  have hr := s.climb.arc.fits.clear_from_right (d := .upper) (w := w)
    (by rw [s.climb.arc.finish]; exact hh) hs
  rw [s.climb.arc.start] at hr
  have hk : (K ω).z < height (K ω).x w := hr.2
  have ht := s.down.admits _ (mem_union_right _ hw)
  obtain ⟨ha,hp⟩ := s.east_early he
  exact ⟨⟨⟨ha,⟨ht,hr.1.admits s.climb.arc.fits,fun h => (hk.ne h.symm).elim⟩,
    fun h => ((s.east_X he).ne h).elim⟩,fun h => (hp.ne h).elim,fun _ => .inl hw⟩,hp⟩

/-- A crossing prescribed on the second arc, starting above the first
arc. This is used for both sorts of additional wires in the last step. -/
theorem check_extra (hs : 9/10 < w.slope) (hs' : w.slope ≤ 3/2)
    (hp : P.z < height P.x w) (hj : ∃ Y ∈ R.joints, height Y.x w = Y.z) :
    (traverse ω X A T R).Admits w ∧ height Q.x w < Q.z := by
  have ha := s.west.arc.fits.clear_from_left (d := .upper) (w := w)
    (by rw [s.west.arc.start]; exact hp.le)
    (fun v hv => show v.slope < w.slope by linarith [(s.west_slopes hv).2,s.param.pos])
  rw [s.west.arc.finish] at ha
  obtain ⟨Y,hy,hh⟩ := hj
  have hr := s.climb.arc.fits.crossing (d := .lower) hy hh
    (fun v hv => neg_lt_neg (by linarith [s.climb_slopes hv,s.param.steep]))
  rw [s.climb.arc.start,s.climb.arc.finish] at hr
  have hx : X.z < height X.x w := ha.2
  have hk : (K ω).z < height (K ω).x w := neg_lt_neg_iff.mp hr.2.1
  exact ⟨⟨ha.1.admits s.west.arc.fits,⟨s.across_lower hx hk,hr.1,fun he =>
    (hk.ne he.symm).elim⟩,fun he => (hx.ne he.symm).elim⟩,neg_lt_neg_iff.mp hr.2.2⟩

end Unbalanced.Step.Route
