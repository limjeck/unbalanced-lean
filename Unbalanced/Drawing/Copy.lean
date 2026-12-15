module

public import Unbalanced.Drawing.Project
public import Unbalanced.Grid.Room

/-!
# Unperturbed affine copies of a finite drawing

At ε = 0 the maps respect the diagonal. The lower bound on copied
secants follows from the monotone action on the entire slope interval.
-/

@[expose] public section

namespace Unbalanced.Grid

open Finset Filter
open scoped Topology

namespace Map

def motion (g : Map) (r : ℚ) : Motion := ⟨g.pt r, g.line r⟩

variable {D : Picture} {g : Map} {β η L L' r : ℚ}

theorem Good.keeps (hg : g.Good L L') (h : D.Position η L') (hr : 0 < r) :
    (g.motion r).Keeps D.V D.F := by
  have hw (w) (hm : w ∈ D.F) : -1 ≤ w.slope := by
    linarith [(h.flight w hm).min h.range, h.range.small]
  constructor
  · intro P hp Q hq ht
    exact forward hg.pos hr (hg.time_pos (by linarith [h.span.rise _ hp _ hq ht, h.range.small])) ht
  · intro u hu v _ hs
    exact hg.strict (hw u hu) hs
  · intro P _ w hm
    exact incidence hg.pos.ne' (hg.time_pos (hw _ hm)).ne' _
  · intro P _ w hm d hd
    have hh := Map.compare hg.pos.ne' (hg.time_pos (hw _ hm)) hr P
    cases d
    · exact hh.2.mpr hd
    · exact neg_lt_neg (hh.1.mpr (neg_lt_neg_iff.mp hd))

theorem Good.base_change (hg : g.Good L L') (h : D.Position η L')
    (hl : Range β L) (hr : 0 < r) (hd : g.d = 0)
    (hlo : ∀ m : ℚ, |m| ≤ η → |g.slope m| < β) :
    D.Change (g.motion r) ∧ (D.map (g.motion r)).Position β L := by
  have htype (w) (hw : w ∈ D.F) :
      (Desc ((g.motion r).w w) ↔ Desc w) ∧ Flight β L ((g.motion r).w w) := by
    by_cases h' : Desc w
    · have h₁ := hlo _ ((h.flight _ hw).low h.range.steep h').le
      exact ⟨iff_of_true ((le_abs_self _).trans_lt (h₁.trans (by linarith [hl.small] : β < 1))) h',
        .inl h₁⟩
    · have h₁ := hg.large (by linarith [h.range.steep]) ((h.flight _ hw).high h.range.small h')
      exact ⟨iff_of_false (not_lt.mpr ((by linarith [hl.steep] : 1 ≤ L).trans h₁.le)) h', .inr h₁⟩
  have he : D.Change (g.motion r) := by
    refine ⟨hg.keeps h hr, ?_, fun _ hw => (htype _ hw).1⟩
    intro P _
    change (g.pt r P).z = (g.pt r P).x ↔ P.z = P.x
    rw [eq_comm, ← sub_eq_zero, diagonal hg.pos.ne' hd, mul_eq_zero_iff_left hr.ne',
      sub_eq_zero, eq_comm]
  refine ⟨he,h.transport hl he ?_ ?_ fun _ hw => (htype _ hw).2⟩
  · intro P hp
    change (g.pt r P).z ≤ (g.pt r P).x
    rw [← sub_nonneg, diagonal hg.pos.ne' hd]
    exact mul_nonneg hr.le (sub_nonneg.mpr (h.under _ hp))
  · intro P hp Q hq ht
    have hs := h.span.rise P hp Q hq ht
    have hη : -1 ≤ -η := by linarith [h.range.small]
    rw [motion, secant_pt hg.pos hr (hg.time_pos (hη.trans hs.le)) ht]
    exact (abs_lt.mp (hlo (-η) (by simp [abs_of_pos h.range.pos]))).1.trans (hg.strict hη hs)

end Map

/-- Where a fixed wire meets the diagonal. -/
def foot (w : Wire) := diag (w.intercept / (1 - w.slope))

theorem foot_on {w : Wire} (h : w.slope ≠ 1) :
    height (foot w).x w = (foot w).z := by
  have he : (1 - w.slope) * (w.intercept / (1 - w.slope)) = w.intercept :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)
  dsimp only [foot, diag, height]
  linarith

theorem foot_eq {P : Point} {w : Wire} (h : w.slope ≠ 1)
    (hp : OnH P) (hw : height P.x w = P.z) : foot w = P := by
  have he : w.intercept / (1 - w.slope) = P.x := by
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
    unfold OnH at hp
    unfold height at hw
    linarith
  exact Point.ext he (he.trans hp.symm)

end Unbalanced.Grid
