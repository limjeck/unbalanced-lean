module

public import Unbalanced.Drawing.Realize

/-!
# Ordinary gaps on the diagonal

Choose every subdivision point before bending. In any view the
corresponding tree consists entirely of deferred chords. Strict
concavity orders even the chords from different levels of the tree.
-/

@[expose] public section

namespace Unbalanced

open Finset

structure Blank (n : ℕ) (P Q : Point) (V : Finset Point) : Prop where
  span : Stretch 0 P Q V
  onH : ∀ X ∈ V, OnH X
  lift : ∀ e : Motion, View V ∅ e → ∃ T : Tree, Dyadic .upper n (.pt (e.p P)) (.pt (e.p Q)) T ∧
    T.inner ⊆ V.image e.p ∧ ∀ w ∈ T.lines, Deferred V e w

variable {V W : Finset Point} {P Q C X Y : Point} {e : Motion} {w : Wire} {n : ℕ}

theorem secant_H (hp : OnH P) (hq : OnH Q) (ht : P.x < Q.x) : secant P Q = 1 := by
  unfold secant OnH at *
  rw [hp,hq,div_self (sub_ne_zero.mpr ht.ne')]

namespace Deferred

theorem drop {U : Finset Point} {F : Finset Wire} {v : Wire}
    (hu : View U F e) (hi : Set.InjOn Point.x ↑U) (hv : V ⊆ U) (hw : W ⊆ U)
    (ht : ∀ X ∈ V, ∀ Y ∈ W, X.x ≤ Y.x)
    (hl : Deferred V e v) (hr : Deferred W e w) : w.slope < v.slope := by
  obtain ⟨P,Q,hp,rfl⟩ := hl
  obtain ⟨X,Y,hx,rfl⟩ := hr
  exact hu.slope_drop (hp.mono hv) (hx.mono hw) (ht _ hp.2.1 _ hx.1) hi

end Deferred

namespace Blank

theorem pair (h : Blank n P Q V) : PairH V P Q :=
  ⟨h.span.left,h.span.right,h.onH _ h.span.left,h.onH _ h.span.right,h.span.time⟩

theorem make (hn : 0 < n) (hp : OnH P) (hq : OnH Q) (ht : P.x < Q.x) :
    ∃ V, Blank n P Q V := by
  induction n generalizing P Q with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let V := closedVerts P Q ∅
      have hs := Stretch.edge (a := 0) ht (by rw [secant_H hp hq ht]; norm_num)
      have hd : ∀ X ∈ V, OnH X := by
        intro X hx
        simp [V] at hx
        rcases hx with rfl | rfl <;> assumption
      refine ⟨V,hs,hd,?_⟩
      intro e he
      have hh : PairH V P Q := ⟨hs.left,hs.right,hp,hq,ht⟩
      have ht' := he.before hh
      obtain ⟨t,h₁,h₂⟩ := exists_between ht'
      refine ⟨.leaf (chord (e.p P) (e.p Q)), .leaf ⟨_, .inl rfl⟩ ⟨t,h₁,h₂⟩
        (chord_left _ _) (chord_right ht'.ne), empty_subset _, ?_⟩
      intro w hw
      exact ⟨P,Q,hh,mem_singleton.mp hw⟩
    obtain ⟨x,hl,hr⟩ := exists_between ht
    let C := diag x
    obtain ⟨L,hL⟩ := ih hn hp (on_diag x) hl
    obtain ⟨R,hR⟩ := ih hn (on_diag x) hq hr
    have hs := hL.span.join hR.span
    refine ⟨L ∪ R,hs,fun X hx => (mem_union.mp hx).elim (hL.onH X) (hR.onH X),?_⟩
    intro e he
    obtain ⟨T,ht',hv,hf⟩ := hL.lift e (he.mono subset_union_left (empty_subset _))
    obtain ⟨U,hu,hv',hf'⟩ := hR.lift e (he.mono subset_union_right (empty_subset _))
    have hh : PairH (L ∪ R) P Q := ⟨hs.left,hs.right,hp,hq,ht⟩
    have htime := he.before hh
    refine ⟨.fork (e.p C) (chord (e.p P) (e.p Q)) T U,
      .fork ⟨_, .inl rfl⟩ (chord_left _ _) (chord_right htime.ne) ht' hu ?_, ?_, ?_⟩
    · intro u hm v hn
      exact Deferred.drop he hs.inj subset_union_left subset_union_right
        (fun _ hx _ hy => (hL.span.span _ hx).2.trans (hR.span.span _ hy).1)
        (hf _ hm) (hf' _ hn)
    · rw [image_union]
      exact insert_subset (mem_union_left _ (mem_image_of_mem _ hL.span.right))
        (union_subset_union hv hv')
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨P,Q,hh,rfl⟩
      · exact (mem_union.mp hw).elim (fun h => (hf _ h).mono subset_union_left)
          fun h => (hf' _ h).mono subset_union_right

def gap (P Q : Point) (V : Finset Point) : Picture := ⟨P,Q,V,∅,∅⟩

theorem position {α L : ℚ} (h : Blank n P Q V) (hr : Range α L) :
    (gap P Q V).Position α L := by
  refine ⟨hr,h.span.mono (by linarith [hr.pos]),h.pair.2.2.1,h.pair.2.2.2.1,
    fun X hx => (h.onH X hx).le,?_,?_,?_,?_,empty_subset _⟩ <;> simp [gap]

theorem flexible (h : Blank n P Q V) : (gap P Q V).Flexible n (chords n) := by
  intro e he
  obtain ⟨T,ht,hv,hf⟩ := h.lift e he
  let b : Block := ⟨_,_,_,_,_,ht⟩
  refine ⟨.one b,T.lines,.inl rfl,rfl,rfl,rfl,rfl,hv,?_,subset_union_right,hf,?_,?_,?_,
    fun _ hw _ => hw, fun _ hw _ => hw⟩
  · simp [gap]
  · exact ht.card.le
  · simp [gap]
  · exact fun _ hw => .inl hw

end Blank
end Unbalanced
