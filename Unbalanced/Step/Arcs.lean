module

public import Unbalanced.Step.Endpoints

/-!
# Uniform estimates along an upper arc

Control the extension of each chord at the reference time, even when
the ascent has been continued to time five. Only the inequalities on
its slopes and the position of its first point are needed.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {l h : ℚ} {P Q X : Point} {T : Chain} {k : ℕ} {w : Wire}

theorem Arc.span (a : Arc k l h P Q T) : Stretch l P Q (closedVerts P Q T.inner) :=
  a.fits.stretch a.start a.finish (fun _ hw => (a.slopes _ hw).1)

theorem Arc.band (a : Arc k l h P Q T) (hx : X ∈ closedVerts P Q T.inner) :
    P.z + l * (X.x-P.x) ≤ X.z ∧ X.z ≤ P.z + h * (X.x-P.x) := by
  have hh := a.fits.clear_from_left (d := .upper) (w := through P h)
    (by simp [a.start]) (fun _ hw => (a.slopes _ hw).2)
  have hl := a.fits.clear_from_left (d := .lower) (w := through P l)
    (by simp [a.start]) (fun _ hw => neg_lt_neg (a.slopes _ hw).1)
  rcases mem_closedVerts.mp hx with rfl | rfl | hx
  · simp
  · simpa only [a.finish,Tip.level_pt,Tip.eval_pt,Bend.sign_upper,Bend.sign_lower,
      height_through,neg_lt_neg_iff] using And.intro (neg_lt_neg_iff.mp hl.2).le hh.2.le
  · rw [← height_through, ← height_through]
    exact ⟨(neg_lt_neg_iff.mp (hl.1.2.2 X hx)).le, (hh.1.2.2 X hx).le⟩

namespace Step

variable {ω L t x m y : ℚ} {V : Finset Point}

theorem Parameters.tiny (h : Parameters ω L t) : t ≤ 1/100000 := by linarith [h.narrow,h.small]

structure Segment (k : ℕ) (x m t y : ℚ) (V : Finset Point) (P Q : Point) (T : Chain)
    : Prop extends EndsAt x m t y V P Q where
  arc : Arc k (m-2*t) (m+2*t) P Q T
  joints : V ⊆ T.joints

theorem Sites.short (h : Sites x m t V) (hk : 0 < k) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : |m| ≤ 3) : ∃ P Q T, Segment k x m t (x+t/50) V P Q T ∧
      T.lines.card = (V.card + 1) * J k := by
  obtain ⟨P,Q,hh⟩ := h.endpoints ht ht' hm (le_refl _)
  obtain ⟨T,ha,hj,hc⟩ := hh.shape.fill hk hh.time hh.inside
  exact ⟨P,Q,T,⟨hh,ha,hj⟩,hc⟩

namespace Segment

theorem estimate (s : Segment k x m t y V P Q T) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : |m| ≤ 3) (hy : y ≤ x+4) (hw : w ∈ T.lines) : |height x w| < 30*t := by
  obtain ⟨Z,hz,he⟩ := s.arc.fits.contact s.arc.start s.arc.finish hw
  obtain ⟨hl,hu⟩ := s.arc.band hz
  obtain ⟨h₁,h₂⟩ := s.arc.span.span Z hz
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have len : Z.x-P.x ≤ 5 := by linarith [s.start,s.finish]
  have h₃ := mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr h₁)
  have h₄ := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr h₁)
  have h₅ := mul_le_mul_of_nonneg_left len ht.le
  have h₆ := mul_le_mul_of_nonneg_left (show -5 ≤ w.slope by linarith [abs_le.mp hm]) ht.le
  have h₇ := mul_le_mul_of_nonneg_left (show w.slope ≤ 5 by linarith [abs_le.mp hm]) ht.le
  have he' : w.slope * x = w.slope * P.x + t*w.slope/50 := by rw [s.start]; ring
  unfold height at he ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp s.close]

theorem short_end (s : Segment k x m t (x+t/50) V P Q T) (ht : 0 < t)
    (ht' : t ≤ 1) (hm : |m| ≤ 3) : |Q.z| < 2*t := by
  have h := s.arc.band s.arc.span.right
  rw [s.start,s.finish] at h
  have h₁ := mul_le_mul_of_nonneg_right (show -5 ≤ m-2*t by linarith [abs_le.mp hm]) ht.le
  have h₂ := mul_le_mul_of_nonneg_right (show m+2*t ≤ 5 by linarith [abs_le.mp hm]) ht.le
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp s.close]

theorem west (s : Segment k 1 (-ω) t (1+t/50) V P Q T) (h : Parameters ω L t)
    (hw : w ∈ T.lines) : West ω w := by
  have hm : |-ω| ≤ 3 := by rw [abs_neg,abs_of_pos h.pos]; linarith [h.small]
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have hh := s.estimate h.tolerance (by linarith [h.tiny]) hm (by linarith [h.tiny]) hw
  rw [West, abs_lt]
  exact ⟨⟨by linarith [h.narrow,h.pos],by linarith [h.narrow,h.pos]⟩,by linarith [h.narrow,h.pos]⟩

theorem east (s : Segment k 2 3 t y V P Q T) (h : Parameters ω L t)
    (hy : y ≤ 5) (hw : w ∈ T.lines) :
    East ω w ∧ |w.slope - 3| < 2*t ∧ |height 2 w| < 30*t := by
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have hh := s.estimate h.tolerance (by linarith [h.tiny]) (by norm_num) (by linarith) hw
  have hm : |w.slope - 3| < 2*t := by rw [abs_lt]; constructor <;> linarith
  exact ⟨⟨by linarith [h.tiny],by linarith [h.narrow,h.pos]⟩,hm,hh⟩

theorem nearW (s : Segment k 1 (-ω) t (1+t/50) V P Q T) (h : Parameters ω L t) :
    NearW ω Q := by
  have hm : |-ω| ≤ 3 := by rw [abs_neg,abs_of_pos h.pos]; linarith [h.small]
  have he := s.short_end h.tolerance (by linarith [h.tiny]) hm
  rw [NearW,abs_lt]
  exact ⟨⟨by linarith [s.finish,h.tiny,h.tolerance],by linarith [s.finish,h.tiny]⟩,
    by linarith [h.narrow,h.pos]⟩

end Segment
end Step
end Unbalanced
