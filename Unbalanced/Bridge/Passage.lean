module

public import Unbalanced.Bridge.Order

/-!
# Exterior tests for an attachment

At the end below H, a wire from the next arc can touch the tip.
The other vertices of the attachment must be strictly on one side,
except for the fixed chords of the attachment itself.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A weak sign at X and a strict sign everywhere else. -/
def Passes (d : Bend) (V : Finset Point) (X : Point) (w : Wire) :=
  d.sign X.z ≤ d.sign (height X.x w) ∧
  ∀ Y ∈ V, Y ≠ X → d.sign Y.z < d.sign (height Y.x w)

/-- The possible ways to pass the preceding drawing. -/
inductive Passage (D : Picture) (β : ℚ) (w : Wire) : Prop
  | fixed (hw : w ∈ D.F)
  | side (d : Bend) (hs : ∀ X ∈ D.V, d.sign X.z < d.sign (height X.x w))
  | target (hs : w.slope < -β) (hh : ∃ X ∈ D.src, height X.x w = X.z)

variable {D : Picture} {e : Motion} {α β L a l h : ℚ} {k b : ℕ} {P Q X : Point}
  {V W : Finset Point} {F G H : Finset Wire} {w : Wire} {T : Chain} {B : Tree}

theorem Passage.admits (h : Passage D β w) (hd : D.Position β L)
    (ht : D.Realized k b e T H) (hv : View D.V F e) (hf : D.F ⊆ F) (hw : w ∈ F) :
    T.Admits (e.w w) := by
  cases h with
  | fixed hm => exact ht.fixed _ hm
  | side d hs =>
    exact (ht.clears hd (d := d) (fun X hx => hv.keeps.side _ hx _ hw d (hs X hx))).admits ht.fits
  | target hs hh =>
    obtain ⟨X,hx,he⟩ := hh
    have hl := hv.low w hw (show Desc w from by unfold Desc; linarith [hd.range.pos])
    have hm (v) (hm : v ∈ D.F) := hv.keeps.slope w hw v (hf hm)
      (hs.trans ((hd.flight _ hm).min hd.range))
    exact (ht.downward hx (hv.keeps.hit _ (hd.sources hx) _ hw he)
      (fun _ hu => ht.slope_min (hv.mono (Subset.refl _) hf) (by linarith) hm hu)).1

theorem Picture.Realized.pass_tip {d : Bend}
    (ht : D.Realized k b e T H) (hd : D.Position α L)
    (hv : View D.V F e) (hw : w ∈ F) (hside : X = D.A ∨ X = D.B)
    (h : Passes d D.V X w) : T.Admits (e.w w) := by
  have hh (Y) (hy : Y ∈ D.V) : d.sign (e.p Y).z ≤ d.sign (height (e.p Y).x (e.w w)) := by
    by_cases he : Y = X
    · subst Y
      exact hv.keeps.weak hy hw h.1
    · exact (hv.keeps.side _ hy _ hw d (h.2 Y hy he)).le
  apply Chain.Clears.admits (d := d) _ ht.fits
  refine ⟨by rw [ht.start]; exact hh _ hd.span.left,by rw [ht.finish]; exact hh _ hd.span.right,?_⟩
  intro Y hy
  obtain ⟨Z,hz,rfl,h₁,h₂⟩ := ht.from_vertex hy
  apply hv.keeps.side _ hz _ hw d
  apply h.2 Z hz
  intro he
  rcases hside with hx | hx
  · rw [he,hx] at h₁; exact h₁.false
  · rw [he,hx] at h₂; exact h₂.false

theorem before_diagonal (hw : Desc w) (ht : X.x < P.x) (hx : X.z ≤ X.x) (hp : OnH P)
    (hh : P.z ≤ height P.x w) : X.z < height X.x w := by
  unfold Desc at hw
  unfold OnH at hp
  unfold height at *
  linarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr ht)]

theorem after_diagonal (hw : 1 < w.slope) (ht : P.x < X.x) (hx : X.z ≤ X.x) (hp : OnH P)
    (hh : P.z ≤ height P.x w) : X.z < height X.x w := by
  unfold OnH at hp
  unfold height at *
  linarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr ht)]

namespace Attached

theorem above_left (h : Attached k a l h X P X V G) (hh : X.z ≤ height X.x w)
    (hs : w.slope ≤ l) : Passes .upper V X w := by
  refine ⟨hh,h.hull w ?_⟩
  intro v hv Y hy hn he
  have ht := (h.panel.span.span _ hy).2.lt_of_ne (fun he =>
    hn (h.panel.span.inj hy h.panel.span.right he))
  rw [← he]
  exact signed_earlier (d := .upper) ht (hs.trans_lt (h.lines _ hv).2.1)
    (by rw [(h.lines _ hv).1]; exact hh)

theorem above_right (s : Attached k a l h X X P V G) (hh : X.z ≤ height X.x w)
    (hs : h ≤ w.slope) : Passes .upper V X w := by
  refine ⟨hh,s.hull w ?_⟩
  intro v hv Y hy hn he
  have ht := (s.panel.span.span _ hy).1.lt_of_ne (fun he =>
    hn (s.panel.span.inj s.panel.span.left hy he).symm)
  rw [← he]
  exact signed_later (d := .upper) ht ((s.lines _ hv).2.2.trans_le hs)
    (by rw [(s.lines _ hv).1]; exact hh)

theorem below_left (s : Attached k a l h X P X V G) (hh : height X.x w < X.z)
    (hs : ¬Desc w) (hx : X.z ≤ X.x) : Passes .lower V X w := by
  refine ⟨neg_le_neg hh.le,?_⟩
  intro Y hy hn
  have ht := (s.panel.span.span _ hy).2
  have hz : Y.z = Y.x := s.onH _ hy hn
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hs)) (sub_nonneg.mpr ht)]

theorem below_right (s : Attached k a l h X X P V G) (hh : height X.x w < X.z)
    (hs : Desc w) (hx : X.z ≤ X.x) : Passes .lower V X w := by
  refine ⟨neg_le_neg hh.le,?_⟩
  intro Y hy hn
  have ht := (s.panel.span.span _ hy).1
  have hz : Y.z = Y.x := s.onH _ hy hn
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr ht)]

end Attached
end Unbalanced
