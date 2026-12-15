module

public import Unbalanced.Step.Deck

/-!
# Quantitative bounds at the two attachments

The first anchor lies strictly after the tiny copies. The return
entries stay close to the guide at time two. Their extended lines
can therefore be prescribed as crossings on the lower chain.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

abbrev Departure (ω t : ℚ) (k : ℕ) (a : ℚ) (C P : Point) (V : Finset Point)
    (G : Finset Wire) :=
  Attached k a (-ω+3*t) (-ω+4*t) P C P V G

abbrev Arrival (t : ℚ) (k : ℕ) (a : ℚ) (Q C : Point) (V : Finset Point)
    (G : Finset Wire) :=
  Attached k a (3-4*t) (3-3*t) Q Q C V G

abbrev WestArc (ω t : ℚ) (k : ℕ) (W : Finset Point) (P Q : Point) (T : Chain) :=
  Segment k 1 (-ω) t (1+t/50) W P Q T

variable {ω L t a : ℚ} {k n : ℕ} {W V : Finset Point} {G : Finset Wire}
  {P Q C : Point} {w : Wire} {T : Chain}

theorem WestArc.start_below (h : WestArc ω t k W P Q T) (p : Parameters ω L t) : P.z < P.x := by
  linarith [h.start,abs_lt.mp h.close,p.tiny]

theorem WestArc.departure (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ -ω) : ∃ C V G, Departure ω t k a C P V G :=
  Attached.leave hk (h.start_below p) (by linarith [p.pos]) (by linarith [p.tolerance])
    (by linarith [p.tolerance]) (by linarith [p.narrow,p.pos])

theorem WestArc.exit_west (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hd : Departure ω t k a C P V G) (hw : w ∈ G) : West ω w := by
  obtain ⟨he,hl,hr⟩ := hd.lines _ hw
  have hm : |w.slope| ≤ 2 := by rw [abs_le]; constructor <;> linarith [p.small,p.tiny,p.pos,p.tolerance]
  have hx : |1 - P.x| ≤ t := by rw [abs_le]; constructor <;> linarith [h.start,p.tolerance]
  have ht : |w.slope * (1-P.x)| ≤ 2*t := by rw [abs_mul]; exact mul_le_mul hm hx (abs_nonneg _) (by norm_num)
  have he' : height 1 w = P.z + w.slope * (1-P.x) := by unfold height at he ⊢; linarith
  rw [West,abs_lt,he']
  refine ⟨⟨by linarith [p.narrow,p.pos,p.tolerance],by linarith [p.narrow,p.pos]⟩,
    (abs_add_le _ _).trans_lt ?_⟩
  linarith [h.close,p.narrow,p.pos]

theorem WestArc.first_anchor (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hd : Departure ω t k a C P V G) : ω/4 < C.x ∧ C.x < 3/5 := by
  obtain ⟨hC,w,hw,hh⟩ := hd.root_left
  obtain ⟨h₁,h₂⟩ := h.exit_west p hd hw
  have hs := abs_lt.mp h₁
  have hz := abs_lt.mp h₂
  have hm : 0 < 1-C.x := by linarith [hd.panel.span.time,h.start,p.tolerance]
  have h₃ := mul_lt_mul_of_pos_right hs.1 hm
  have h₄ := mul_lt_mul_of_pos_right hs.2 hm
  unfold OnH at hC
  unfold height at hh hz
  have hx : 0 ≤ C.x := by
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg p.pos hn,p.pos]
  have h₅ := mul_le_mul_of_nonneg_right p.small hx
  have h₆ := mul_le_mul_of_nonneg_right p.small hm.le
  constructor <;> linarith [p.pos,p.small]

theorem Departure.desc (p : Parameters ω L t) (hd : Departure ω t k a C P V G)
    (hw : w ∈ G) : Desc w := by
  unfold Desc
  linarith [(hd.lines _ hw).2.2,p.narrow,p.pos]

theorem Climb.short_end (h : Climb ω t (2+t/50) k n Q T) :
    |Q.z| < 41*t := by
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp h.height_end]

theorem Climb.end_below (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t) :
    Q.z < Q.x := by linarith [h.finish,abs_lt.mp (h.short_end),p.tiny,p.tolerance]

theorem Climb.arrival (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ 0) : ∃ C V G, Arrival t k a Q C V G :=
  Attached.returnToH hk (h.end_below p) ha (by linarith [p.tiny]) (by linarith [p.tolerance])

theorem Arrival.high (h : Arrival t k a Q C V G) (p : Parameters ω L t)
    (hw : w ∈ G) : L < w.slope := by
  linarith [(h.lines _ hw).2.1,p.margin,p.tolerance]

theorem Climb.entry_east (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t)
    (hr : Arrival t k a Q C V G) (hw : w ∈ G) : East ω w := by
  obtain ⟨he,hl,hu⟩ := hr.lines _ hw
  have hm : |w.slope| ≤ 4 := by rw [abs_le]; constructor <;> linarith [p.tiny,p.tolerance]
  have hx : |2 - Q.x| ≤ t := by rw [abs_le]; constructor <;> linarith [h.finish,p.tolerance]
  have ht : |w.slope * (2-Q.x)| ≤ 4*t := by rw [abs_mul]; exact mul_le_mul hm hx (abs_nonneg _) (by norm_num)
  have he' : height 2 w = Q.z + w.slope * (2-Q.x) := by unfold height at he ⊢; linarith
  rw [East,abs_lt,he']
  refine ⟨⟨by linarith [p.tiny],by linarith [p.tolerance]⟩,(abs_add_le _ _).trans_lt ?_⟩
  linarith [h.short_end,p.narrow,p.pos]

end Unbalanced.Step
