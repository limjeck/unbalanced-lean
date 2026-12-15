module

public import Unbalanced.Chain

/-!
# Convexity and the endpoint test

In signed coordinates a curved chain is concave. Any line weakly below
both ends lies strictly below every interior vertex. The proof uses the
two supporting lines incident at each split, so it applies to a cell
whose full secant has deliberately been omitted.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {F : Block} {P Q C : Point} {d : Bend} {A B : Tip} {u v w : Wire} {n k : ℕ}

private theorem under_split (h : Inside A B C.x)
    (hu : height C.x u = C.z) (hv : height C.x v = C.z) (hs : d.sign v.slope < d.sign u.slope)
    (ha : d.sign (A.eval w) ≤ d.sign (A.eval u)) (hb : d.sign (B.eval w) ≤ d.sign (B.eval v)) :
    d.sign (height C.x w) < d.sign C.z := by
  by_contra! hh
  rcases lt_or_ge (d.sign w.slope) (d.sign u.slope) with h₁ | h₁
  · exact ha.not_gt (tip_earlier h.1 h₁ (by rw [hu]; exact hh))
  · exact hb.not_gt (tip_later h.2 (hs.trans_le h₁) (by rw [hv]; exact hh))

theorem Dyadic.under {T : Tree} (h : Dyadic d n A B T)
    (ha : d.sign (A.eval w) ≤ d.sign A.level) (hb : d.sign (B.eval w) ≤ d.sign B.level) :
    ∀ C ∈ T.inner, d.sign (height C.x w) < d.sign C.z := by
  induction h with
  | leaf => simp [Tree.leaf]
  | @fork n A B C r L R hf h₁ h₂ hl hr ho ihl ihr =>
    have hc := under_split (hl.split_inside hr)
      (u := L.root) (v := R.root) (w := w) hl.finish hr.start
      (ho _ hl.root_mem _ hr.root_mem) (by rw [hl.start]; exact ha) (by rw [hr.finish]; exact hb)
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hc
    exact (mem_union.mp hp).elim (ihl ha hc.le P) (ihr hc.le hb P)

namespace Chain

variable {T L R : Chain}

theorem Fits.at_join (hl : L.Fits k) (hr : R.Fits k)
    (he : L.finish = .pt C) (hs : R.start = .pt C) : Inside L.start R.finish C.x := by
  obtain ⟨_, ha, hx⟩ := hl.room
  obtain ⟨_, hy, hb⟩ := hr.room
  rw [he, Tip.after_pt] at hx
  rw [hs, Tip.before_pt] at hy
  exact ⟨ha.mono hx.le, hb.mono hy.le⟩

theorem Curved.under (h : T.Curved d) (hw : T.Widths k)
    (ha : d.sign (T.start.eval w) ≤ d.sign T.start.level)
    (hb : d.sign (T.finish.eval w) ≤ d.sign T.finish.level) :
    ∀ C ∈ T.inner, d.sign (height C.x w) < d.sign C.z := by
  induction h with
  | @one F hd =>
    subst d
    exact F.shape.under ha hb
  | @cat L R C hl hr he hs ho ihl ihr =>
    have hu : L.finish.eval L.last.T.root = L.finish.level := L.last.shape.finish
    have hv : R.start.eval R.first.T.root = R.start.level := R.first.shape.start
    rw [he] at hu
    rw [hs] at hv
    have hc := under_split ((hl.fits hw.1).at_join (hr.fits hw.2) he hs)
      (u := L.last.T.root) (v := R.first.T.root) (w := w) hu hv (ho _ L.last_root _ R.first_root)
      (ha.trans (hl.tip_signs hw.1 L.last_root).1) (hb.trans (hr.tip_signs hw.2 R.first_root).2)
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hc
    exact (mem_union.mp hp).elim (ihl hw.1 ha (by rw [he]; exact hc.le) P)
      (ihr hw.2 (by rw [hs]; exact hc.le) hb P)

theorem Curved.clear_of_upper (h : T.Curved .upper) (hw : T.Widths k)
    (ha : T.start.eval w ≤ T.start.level) (hb : T.finish.eval w ≤ T.finish.level) :
    T.Clears .lower w :=
  ⟨neg_le_neg ha, neg_le_neg hb, fun P hp => neg_lt_neg (h.under (w := w) hw ha hb P hp)⟩

theorem Curved.clear_of_lower (h : T.Curved .lower) (hw : T.Widths k)
    (ha : T.start.level ≤ T.start.eval w) (hb : T.finish.level ≤ T.finish.eval w) :
    T.Clears .upper w :=
  ⟨ha, hb, fun P hp => neg_lt_neg_iff.mp
    (h.under (w := w) hw (neg_le_neg ha) (neg_le_neg hb) P hp)⟩

theorem Curved.right_not_start (h : Curved d (Chain.cat L C R)) (hw : (Chain.cat L C R).Widths k)
    (hm : w ∈ R.lines) : L.start.eval w ≠ L.start.level := by
  cases h with
  | cat hl hr he hs ho =>
    have hC := (hr.tip_signs hw.2 hm).1
    rw [hs] at hC
    have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
      (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
    exact fun h => hh.2.ne (congrArg d.sign h.symm)

theorem Curved.left_not_finish (h : Curved d (Chain.cat L C R)) (hw : (Chain.cat L C R).Widths k)
    (hm : w ∈ L.lines) : R.finish.eval w ≠ R.finish.level := by
  cases h with
  | cat hl hr he hs ho =>
    have hC := (hl.tip_signs hw.1 hm).2
    rw [he] at hC
    have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
      (by rw [hs]; exact hC) (ho w hm)
    exact fun h => hh.2.ne (congrArg d.sign h.symm)

end Chain
end Unbalanced
