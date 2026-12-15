module

public import Unbalanced.Drawing.Bending

/-!
# Realising a finite drawing

The induction invariant is a construction for every valid view of the
recorded vertices. Thus the same drawing can be copied repeatedly before
any of the missing chords are drawn.
-/

@[expose] public section

namespace Unbalanced.Picture

open Finset

/-- A realisation of the fixed wires together with at most b deferred
chords. The latter use only the recorded vertices of this drawing. -/
structure Realized (D : Picture) (k b : ℕ) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  fits : T.Fits k
  start : T.start = .pt (e.p D.A)
  finish : T.finish = .pt (e.p D.B)
  first : T.first.d = .upper
  last : T.last.d = .upper
  vertices : T.inner ⊆ D.V.image e.p
  joints : D.src.image e.p ⊆ T.joints
  lines : T.lines ⊆ D.F.image e.w ∪ H
  top : ∀ w ∈ H, Deferred D.V e w
  cost : H.card ≤ b
  fixed : ∀ w ∈ D.F, T.Admits (e.w w)
  extra : ∀ w ∈ H, T.Admits w
  entries : ∀ w ∈ H, height (e.p D.A).x w = (e.p D.A).z → w ∈ T.first.T.lines
  exits : ∀ w ∈ H, height (e.p D.B).x w = (e.p D.B).z → w ∈ T.last.T.lines

def Flexible (D : Picture) (k b : ℕ) :=
  ∀ e : Motion, View D.V D.F e → ∃ T H, D.Realized k b e T H

/-- Include the resource bounds used by the counting induction. -/
structure Ready (D : Picture) (k : ℕ) (c : Counts) (α L : ℚ) : Prop where
  pos : D.Position α L
  build : D.Flexible k c.B
  fixed : D.F.card ≤ c.T
  sources : D.src.card = c.m
  off : ∀ P ∈ D.src, ¬OnH P
  distinct : Set.InjOn Wire.slope ↑D.descending

variable {α L : ℚ} {D : Picture} {e f : Motion} {H : Finset Wire} {T : Chain}
  {k b n : ℕ} {w : Wire}

theorem Flexible.mono (h : D.Flexible k b) (hb : b ≤ n) : D.Flexible k n := by
  intro e he
  obtain ⟨T,H,hT⟩ := h e he
  exact ⟨T,H,{ hT with cost := hT.cost.trans hb }⟩

theorem Flexible.change (h : D.Flexible k b) (hc : D.Change e) : (D.map e).Flexible k b := by
  intro f hf
  obtain ⟨T,H,ht⟩ := h _ (hc.view hf)
  refine ⟨T,H,ht.fits,ht.start,ht.finish,ht.first,ht.last,?_,?_,?_,
    fun _ hw => hc.deferred (ht.top _ hw),ht.cost,?_,ht.extra,ht.entries,ht.exits⟩
  · simpa only [map, image_image, Motion.thenDo] using ht.vertices
  · simpa only [map, image_image, Motion.thenDo] using ht.joints
  · simpa only [map, image_image, Motion.thenDo] using ht.lines
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ht.fixed _ hv

/-- Applying the projectivity costs no additional wires or sources. -/
theorem ready {c : Counts} (h : D.Position α L) (hb : D.Flexible k c.B)
    (hf : D.F.card ≤ c.T) (hs : D.src.card = c.m) (ho : ∀ P ∈ D.src, ¬OnH P) :
    ∃ D' : Picture, D'.Ready k c α L := by
  obtain ⟨e,he,hp,hi⟩ := h.separate
  refine ⟨D.map e,hp,hb.change he,card_image_le.trans hf,(h.card_src he.keeps).trans hs,?_,
    hi.mono (coe_subset.mpr (filter_subset _ _))⟩
  intro P hP
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp hP
  exact (he.onH Q (h.sources hq)).not.mpr (ho _ hq)

namespace Realized

variable (ht : D.Realized k b e T H)
include ht

theorem first_width : T.first.n = k :=
  (show T.first.Width k from by
    have hh := ht.fits
    clear * - hh
    induction T with
    | one _ => exact hh
    | cat _ _ _ hl _ => exact hl hh.1).resolve_right (fun h => by simp [ht.first] at h)

theorem own (hw : w ∈ T.lines) : T.Admits w := by
  rcases mem_union.mp (ht.lines hw) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ht.fixed _ hv
  · exact ht.extra _ hm

theorem from_vertex {X : Point} (hx : X ∈ T.inner) :
    ∃ P ∈ D.V, X = e.p P ∧ (e.p D.A).x < X.x ∧ X.x < (e.p D.B).x := by
  obtain ⟨P,hP,h⟩ := mem_image.mp (ht.vertices hx)
  obtain ⟨h₁,h₂⟩ := ht.fits.inner_inside hx
  rw [ht.start] at h₁
  rw [ht.finish] at h₂
  exact ⟨P,hP,h.symm,h₁,h₂⟩

theorem first_top (h : D.Position α L) (he : View D.V D.F e) (hw : w ∈ T.first.T.lines)
    (ha : height (e.p D.A).x w = (e.p D.A).z) : w ∈ H := by
  rcases mem_union.mp (ht.lines (T.first_subset hw)) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ((h.free v hv).1 ((he.keeps.iff_hit h.span.left hv).mp ha)).elim
  · exact hm

theorem last_top (h : D.Position α L) (he : View D.V D.F e) (hw : w ∈ T.last.T.lines)
    (ha : height (e.p D.B).x w = (e.p D.B).z) : w ∈ H := by
  rcases mem_union.mp (ht.lines (T.last_subset hw)) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ((h.free v hv).2 ((he.keeps.iff_hit h.span.right hv).mp ha)).elim
  · exact hm

/-- A bound on the slopes in the recorded picture, after applying the
motion, gives a corresponding bound for the actual chain. -/
theorem slope_min {m : ℚ} (he : View D.V D.F e) (hm : m ≤ 99/100)
    (hf : ∀ v ∈ D.F, m < (e.w v).slope) (hw : w ∈ T.lines) : m < w.slope := by
  rcases mem_union.mp (ht.lines hw) with hm' | hm'
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm'
    exact hf _ hv
  · exact hm.trans_lt ((ht.top w hm').shallow he.bent).1

theorem clears (h : D.Position α L) {d : Bend}
    (hs : ∀ P ∈ D.V, d.sign (e.p P).z < d.sign (height (e.p P).x w)) :
    T.Clears d w := by
  refine ⟨?_,?_,?_⟩
  · rw [ht.start]; exact (hs D.A h.span.left).le
  · rw [ht.finish]; exact (hs D.B h.span.right).le
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp (ht.vertices hx)
    exact hs P hp

theorem downward {P : Point} (hp : P ∈ D.src)
    (hh : height (e.p P).x w = (e.p P).z) (hs : ∀ v ∈ T.lines, w.slope < v.slope) :
    T.Admits w ∧ (e.p D.A).z < height (e.p D.A).x w ∧ height (e.p D.B).x w < (e.p D.B).z := by
  have hc := ht.fits.crossing (d := .lower) (ht.joints (mem_image_of_mem _ hp)) hh
    (fun v hv => neg_lt_neg (hs v hv))
  simpa only [ht.start, ht.finish, Tip.eval_pt, Tip.level_pt, Bend.sign_lower, neg_lt_neg_iff]
    using hc

end Realized
end Unbalanced.Picture
