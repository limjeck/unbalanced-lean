module

public import Unbalanced.Closing.Infinite

/-!
# Quantitative estimates at infinity

A single full-width block suffices at each end. Each finite vertex is
within 1/10000 in time of its finite endpoint. The bounds on the
other coordinate follow by comparing with lines of slopes zero and
four through the respective endpoints.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step

/-- Finite endpoint of the left block. -/
def origin := diag (-1)

/-- The only slope used at the two ideal tips. -/
def parallel : ℚ := 3/2

structure Left (k : ℕ) (U : Tree) : Prop where
  shape : Dyadic .upper k (.left parallel) (.pt origin) U
  near : ∀ Y ∈ U.inner, -1-1/10000 < Y.x
  slopes : ∀ w ∈ U.lines, 21/20 < w.slope ∧ w.slope ≤ parallel

structure Right (t : ℚ) (k : ℕ) (Q : Point) (B : Tree) : Prop where
  shape : Dyadic .upper k (.pt Q) (.right parallel) B
  near : ∀ Y ∈ B.inner, Y.x < Q.x + 1/10000
  slopes : ∀ w ∈ B.lines, w.slope = parallel ∨ 3-4*t < w.slope ∧ w.slope < 3-3*t

variable {k n : ℕ} {t L : ℚ} {w u : Wire} {Q Y : Point} {U B : Tree} {R : Chain}

theorem left (hk : 0 < k) : ∃ U, Left k U := by
  obtain ⟨U,hu,hx,hs⟩ := unbounded_left hk (by norm_num : (21:ℚ)/20 < 11/10)
    (show 11/10 ≤ parallel by norm_num [parallel])
    (show -1-1/10000 < origin.x by norm_num [origin,diag])
  refine ⟨U,hu,hx,fun w hw => ?_⟩
  rcases hs _ hw with h | h <;> unfold parallel at * <;> constructor <;> linarith

theorem right (p : Parameters 1 L t) (hk : 0 < k) (Q : Point) : ∃ B, Right t k Q B := by
  obtain ⟨B,hb,hx,hs⟩ := unbounded_right hk (show 3-4*t < 3-3*t by linarith [p.tolerance])
    (show parallel ≤ 3-4*t by unfold parallel; linarith [p.tiny])
    (show Q.x < Q.x + 1/10000 by linarith)
  exact ⟨B,hb,hx,hs⟩

namespace Left

variable (a : Left k U)
include a

theorem weak (hw : w ∈ U.lines) : origin.z ≤ height origin.x w :=
  a.shape.at_tips.2.side w hw

theorem under (hy : Y ∈ U.inner) : Y.z < -1 := by
  have h₀ := a.shape.clear_from_right (d := .upper) (v := through origin 0)
    (by simp) (fun v hv => show 0 < v.slope by linarith [(a.slopes _ hv).1])
  have hz : Y.z < height Y.x (through origin 0) := h₀.1.2.2 _ hy
  simpa [height_through,origin,diag] using hz

theorem intercept (hw : w ∈ U.lines) : 0 < w.intercept ∧ w.intercept < 3/5 := by
  obtain ⟨hl,hh⟩ := a.slopes w hw
  have he := a.weak hw
  unfold parallel at hh
  simp only [origin,diag,height] at he
  refine ⟨by linarith,?_⟩
  obtain ⟨Y,hy,he'⟩ := a.shape.finite_hit hw
  simp only [Tip.pt.injEq,reduceCtorEq,false_or] at hy
  rcases hy with rfl | hy
  · simp only [origin,diag,height] at he'
    linarith
  have hz := a.under hy
  have ht : Y.x < -1 := (a.shape.inner_inside _ hy).2
  have hmul := mul_le_mul_of_nonpos_right hh (show Y.x ≤ 0 by linarith)
  unfold height at he'
  linarith [a.near _ hy]

end Left

namespace Right

variable (a : Right t k Q B)
include a

theorem weak (hw : w ∈ B.lines) : Q.z ≤ height Q.x w := a.shape.at_tips.1.side w hw

theorem band (p : Parameters 1 L t) (hw : w ∈ B.lines) :
    parallel ≤ w.slope ∧ w.slope < 3-2*t := by
  rcases a.slopes _ hw with h | h <;> unfold parallel at * <;>
    constructor <;> linarith [p.tiny,p.tolerance]

theorem over (p : Parameters 1 L t) (hy : Y ∈ B.inner) :
    Q.x < Y.x ∧ Y.x < Q.x+1/10000 ∧ Y.z < Q.z+4*(Y.x-Q.x) := by
  have h := a.shape.clear_from_left (d := .upper) (v := through Q 4)
    (by simp) (fun v hv => show v.slope < 4 by linarith [(a.band p hv).2,p.tolerance])
  rw [← height_through]
  exact ⟨(a.shape.inner_inside _ hy).1,a.near _ hy,h.1.2.2 _ hy⟩

theorem ordinates (p : Parameters 1 L t) (hw : w ∈ B.lines) : height Q.x w < Q.z+1/1000 := by
  obtain ⟨Y,hy,he⟩ := a.shape.finite_hit hw
  simp only [Tip.pt.injEq,reduceCtorEq,false_or] at hy
  rcases hy with rfl | hy
  · rw [he]; linarith
  obtain ⟨ht,hx,hz⟩ := a.over p hy
  have hs : 0 < w.slope := (show 0 < parallel by norm_num [parallel]).trans_le (a.band p hw).1
  unfold height at *
  linarith [mul_pos hs (sub_pos.mpr ht)]

/-- Nonparallel chords of the final block have to cross the lower chain. -/
theorem east (p : Parameters 1 L t) (h : Climb 1 t 5 k n Q R)
    (hw : w ∈ B.lines) (hn : w.slope ≠ parallel) : East 1 w := by
  have hm := (a.slopes _ hw).resolve_left hn
  have hq := a.weak hw
  have hq' := a.ordinates p hw
  rw [h.finish] at hq hq'
  unfold height at hq hq'
  simp only [East,abs_lt,height]
  constructor <;> constructor <;> linarith [p.tiny,p.tolerance,abs_lt.mp h.height_end]

theorem intercept (h : Climb 1 t 5 k n Q R) (p : Parameters 1 L t)
    (hw : w ∈ B.lines) (he : w.slope = parallel) : 1 < w.intercept := by
  have hh := a.weak hw
  rw [h.finish,height,he,parallel] at hh
  linarith [abs_lt.mp h.height_end,p.tiny]

end Right
end Unbalanced.Closing
