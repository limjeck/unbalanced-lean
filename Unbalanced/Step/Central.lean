module

public import Unbalanced.Step.Route

/-!
# Verifying the wires on the central interval

A wire passing through either end is an incident chord of the end
block or of the attachment there. The strict exterior signs of the
other wires are retained for joining to the rest of the drawing.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

structure Checked (ω : ℚ) (P X Q : Point) (A T R : Chain) (G H : Finset Wire) (w : Wire) : Prop where
  admits : (traverse ω X A T R).Admits w
  left : height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines
  right : height Q.x w = Q.z → w ∈ H ∨ w ∈ R.last.T.lines

namespace Route

variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)

include s

theorem first_weak (hw : w ∈ A.lines) : P.z ≤ height P.x w ∧ X.z ≤ height X.x w := by
  have hh := s.west.arc.curved.tip_signs s.west.arc.widths hw
  rw [s.west.arc.start,s.west.arc.finish] at hh
  exact hh

theorem last_weak (hw : w ∈ R.lines) : (K ω).z ≤ height (K ω).x w ∧ Q.z ≤ height Q.x w := by
  have hh := s.climb.arc.curved.tip_signs s.climb.arc.widths hw
  rw [s.climb.arc.start,s.climb.arc.finish] at hh
  exact hh

theorem west_K (hw : West ω w) : height (K ω).x w < (K ω).z := by
  rcases hw.pending s.param.pos s.param.small with hh | hh
  · exact hh.2.2
  · have := hh.1
    dsimp only [strip] at this
    linarith [abs_lt.mp hw.1,s.param.pos]

theorem east_X (hw : East ω w) : height X.x w < X.z := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hw.1
  have h₁ := (abs_lt.mp hw.2).2
  have h₂ := (abs_lt.mp (s.west.nearW s.param).2).1
  have hm := mul_lt_mul_of_pos_right hl (show 0 < 2-X.x by linarith [s.west.finish,s.param.tiny])
  unfold height at h₁ ⊢
  linarith [s.west.finish,s.param.tiny,s.param.small]

theorem below_right (hh : height (K ω).x w ≤ (K ω).z)
    (hs : ∀ v ∈ R.lines, w.slope < v.slope) :
    R.Admits w ∧ height Q.x w < Q.z := by
  have h := s.climb.arc.fits.clear_from_left (d := .lower) (w := w)
    (by rw [s.climb.arc.start]; exact neg_le_neg hh) (fun v hv => neg_lt_neg (hs v hv))
  rw [s.climb.arc.finish] at h
  exact ⟨h.1.admits s.climb.arc.fits,neg_lt_neg_iff.mp h.2⟩

theorem below_left (hh : height X.x w ≤ X.z) (hs : ∀ v ∈ A.lines, v.slope < w.slope) :
    A.Admits w ∧ height P.x w < P.z := by
  have h := s.west.arc.fits.clear_from_right (d := .lower) (w := w)
    (by rw [s.west.arc.finish]; exact neg_le_neg hh) (fun v hv => neg_lt_neg (hs v hv))
  rw [s.west.arc.start] at h
  exact ⟨h.1.admits s.west.arc.fits,neg_lt_neg_iff.mp h.2⟩

theorem west_end (hw : w ∈ A.lines ∨ w ∈ G) :
    A.Admits w ∧ (height X.x w = X.z → w ∈ A.last.T.lines) ∧
    (height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines) := by
  rcases hw with hw | hw
  · have he := s.west.arc.curved.extreme s.west.arc.widths hw
    rw [s.west.arc.start,s.west.arc.finish] at he
    exact ⟨s.west.arc.curved.admits s.west.arc.widths hw,he.2,fun hh => .inr (he.1 hh)⟩
  · have he := (s.depart.lines _ hw).1
    have hc := s.west.arc.fits.clear_from_left (d := .upper) (w := w)
      (by simp [s.west.arc.start,he]) fun _ hv => s.depart_order hw hv
    rw [s.west.arc.finish] at hc
    exact ⟨hc.1.admits s.west.arc.fits,fun hh => (hc.2.ne hh.symm).elim,fun _ => .inl hw⟩

theorem check_west (hw : w ∈ A.lines ∨ w ∈ G) :
    Checked ω P X Q A T R G H w ∧ height Q.x w < Q.z := by
  have hwest := hw.elim (fun h => s.west.west s.param h)
    (fun h => s.west.exit_west s.param s.depart h)
  have hk := s.west_K hwest
  have ht := s.down.admits w (mem_union_left _ (mem_union_left _ (mem_union.mpr hw)))
  obtain ⟨hr,hq⟩ := s.below_right hk.le fun v hv =>
    by linarith [abs_lt.mp hwest.1,s.climb_slopes hv,s.param.pos,s.param.steep]
  obtain ⟨ha,hx,hp⟩ := s.west_end hw
  exact ⟨⟨⟨ha,⟨ht,hr,fun hh => (hk.ne hh).elim⟩,fun hh hn => (hn (hx hh)).elim⟩,
    hp,fun hh => (hq.ne hh).elim⟩,hq⟩

theorem down_weak (hw : w ∈ T.lines) : height X.x w ≤ X.z ∧ height (K ω).x w ≤ (K ω).z := by
  have hh := s.down.curved.tip_signs s.down.widths hw
  rw [s.down.start,s.down.finish] at hh
  exact ⟨neg_le_neg_iff.mp hh.1,neg_le_neg_iff.mp hh.2⟩

theorem down_left (hw : w ∈ T.lines) :
    A.Admits w ∧ (height X.x w = X.z → P.z < height P.x w) ∧
      (height X.x w ≠ X.z → height P.x w < P.z) := by
  by_cases hh : height X.x w = X.z
  · have h := s.west.arc.fits.clear_from_right (d := .upper) (w := w)
      (by simp [s.west.arc.finish,hh]) fun _ hv => s.left_order hw hh hv
    rw [s.west.arc.start] at h
    exact ⟨h.1.admits s.west.arc.fits,fun _ => h.2,fun hn => (hn hh).elim⟩
  · have h := s.below_left (s.down_weak hw).1 fun _ hv => s.target_order hw hh hv
    exact ⟨h.1,fun he => (hh he).elim,fun _ => h.2⟩

theorem check_down (hw : w ∈ T.lines) :
    Checked ω P X Q A T R G H w ∧ height Q.x w < Q.z := by
  obtain ⟨ha,hg,hl⟩ := s.down_left hw
  obtain ⟨hr,hq⟩ := s.below_right (s.down_weak hw).2 (fun _ hv => s.right_order hw hv)
  have he := s.down.curved.extreme s.down.widths hw
  rw [s.down.start,s.down.finish] at he
  refine ⟨⟨⟨ha,⟨s.down.curved.admits s.down.widths hw,hr,fun hh hn => (hn (he.2 hh)).elim⟩,
    fun hh _ hn => (hn (he.1 hh)).elim⟩,?_,fun hh => (hq.ne hh).elim⟩,hq⟩
  intro hh
  by_cases hn : height X.x w = X.z
  · exact ((hg hn).ne hh.symm).elim
  · exact ((hl hn).ne hh).elim

theorem east_early (hw : East ω w) : A.Admits w ∧ height P.x w < P.z :=
  s.below_left (s.east_X hw).le fun v hv =>
    by linarith [(s.west_slopes hv).2,abs_lt.mp hw.1,s.param.pos]

theorem check_climb (hw : w ∈ R.lines) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z := by
  have hr := s.climb.arc.curved.admits s.climb.arc.widths hw
  have he := s.climb.arc.curved.extreme s.climb.arc.widths hw
  rw [s.climb.arc.start,s.climb.arc.finish] at he
  have h : T.Admits w ∧ height X.x w < X.z := by
    by_cases hh : height (K ω).x w = (K ω).z
    · have ht := s.down.fits.clear_from_right (d := .lower) (w := w)
        (by simp [s.down.finish,hh]) fun _ hu => neg_lt_neg (s.right_order hu hw)
      rw [s.down.start] at ht
      exact ⟨ht.1.admits s.down.fits,neg_lt_neg_iff.mp ht.2⟩
    · have hn : w ∈ nonentries (K ω) R.lines := mem_filter.mpr ⟨hw,hh⟩
      exact ⟨s.down.admits _ (mem_union_left _ (mem_union_right _ hn)),s.east_X (s.climb.other _ hn)⟩
  obtain ⟨ha,hp⟩ := s.below_left h.2.le fun v hv =>
    by linarith [(s.west_slopes hv).2,s.climb_slopes hw,s.param.steep,s.param.pos]
  exact ⟨⟨⟨ha,⟨h.1,hr,fun hh _ hn => (hn (he.1 hh)).elim⟩,fun hh => (h.2.ne hh).elim⟩,
    fun hh => (hp.ne hh).elim,fun hh => .inr (he.2 hh)⟩,hp⟩

end Route
end Unbalanced.Step
