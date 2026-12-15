module

public import Unbalanced.Closing.Ends

/-!
# Exterior comparisons at the two unbounded blocks

The comparisons include the ideal tips, so they also apply in the two
unbounded time intervals. The ascending wires of the old copies can
have slope less than that of the last finite chords. For those wires
we use the location of each finite vertex of the right block.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step

variable {k n : ℕ} {t L : ℚ} {w : Wire} {Q Y : Point} {U B : Tree} {R : Chain}
  {D : Picture} {W E : Finset Point}

def Left.block (a : Left k U) : Block := ⟨.left parallel,.pt origin,.upper,k,U,a.shape⟩
def Right.block (a : Right t k Q B) : Block := ⟨.pt Q,.right parallel,.upper,k,B,a.shape⟩

namespace Left

variable (a : Left k U)
include a

theorem above (hs : w.slope ≤ 21/20) (hh : origin.z ≤ height origin.x w) :
    (Chain.one a.block).Admits w :=
  .inr (.inr (a.shape.clear_from_right (d := .upper) (v := w) hh
    (fun _ hv => hs.trans_lt (a.slopes _ hv).1)).1)

theorem below (hs : parallel ≤ w.slope) (hh : height origin.x w ≤ origin.z) :
    (Chain.one a.block).Admits w :=
  .inr (.inl ⟨neg_le_neg (neg_le_neg hs),neg_le_neg hh,fun _ hy =>
    neg_lt_neg (a.shape.under (w := w) (neg_le_neg hs) hh _ hy)⟩)

theorem parallel_above (hs : w.slope = parallel) (hi : 1 < w.intercept) :
    (Chain.one a.block).Admits w ∧ origin.z < height origin.x w := by
  have hh : origin.z < height origin.x w := by
    simp only [origin,diag,height,hs,parallel]
    linarith
  refine ⟨.inr (.inr ⟨neg_le_neg hs.le,hh.le,?_⟩),hh⟩
  intro Y hy
  change Y.z < height Y.x w
  rw [height,hs,parallel]
  linarith [a.under hy,a.near _ hy]

end Left

namespace Right

variable (a : Right t k Q B)
include a

theorem below (hs : w.slope ≤ parallel) (hh : height Q.x w ≤ Q.z) :
    (Chain.one a.block).Admits w :=
  .inr (.inl ⟨neg_le_neg hh,neg_le_neg hs,fun _ hy =>
    neg_lt_neg (a.shape.under (w := w) hh hs _ hy)⟩)

theorem above (p : Parameters 1 L t) (hs : 3-2*t ≤ w.slope) (hh : Q.z ≤ height Q.x w) :
    (Chain.one a.block).Admits w :=
  .inr (.inr (a.shape.clear_from_left (d := .upper) (v := w) hh
    (fun _ hv => (a.band p hv).2.trans_le hs)).1)

theorem ascending (p : Parameters 1 L t) (h : Climb 1 t 5 k n Q R)
    (hd : Deck 1 L t D W E) (hw : w ∈ D.F) (h₁ : ¬Desc w) (hh : Q.z ≤ height Q.x w) :
    (Chain.one a.block).Admits w := by
  have hs := (hd.pos.flight _ hw).high hd.pos.range.small h₁
  refine .inr (.inr ⟨hh,show parallel ≤ w.slope by unfold parallel; linarith [p.steep],?_⟩)
  intro Y hy
  obtain ⟨hx,hx',hz⟩ := a.over p hy
  exact hd.upward p hw h₁ (by linarith [h.finish])
    (by linarith [h.finish,abs_lt.mp h.height_end,p.tiny])

end Right

end Unbalanced.Closing
