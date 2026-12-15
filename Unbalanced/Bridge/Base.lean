module

public import Unbalanced.Step.Climb

/-!
# Upper blocks with fixed and deferred chords

A bridge has one end on H and the other below it. The off-diagonal
chords all share the latter end. The two orientations use the same
joining rule for partially prescribed blocks.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- After bending, record the tree and which lines were prescribed. -/
structure Painted (k : ℕ) (P Q : Point) (V : Finset Point) (F : Finset Wire)
    (e : Motion) (T : Tree) : Prop where
  shape : Dyadic .upper k (.pt (e.p P)) (.pt (e.p Q)) T
  inner : T.inner ⊆ V.image e.p
  fixed : F.image e.w ⊆ T.lines
  lines : ∀ w ∈ T.lines, w ∈ F.image e.w ∨ Deferred V e w

structure Panel (k : ℕ) (a : ℚ) (P Q : Point) (V : Finset Point) (F : Finset Wire) : Prop where
  span : Stretch a P Q V
  paint : ∀ e : Motion, View V F e → ∃ T, Painted k P Q V F e T

variable {k : ℕ} {a : ℚ} {P Q C : Point} {V W : Finset Point} {F G : Finset Wire}
  {e : Motion} {w : Wire} {T : Tree}

theorem Blank.panel (h : Blank k P Q V) (ha : a ≤ 0) : Panel k a P Q V ∅ := by
  refine ⟨h.span.mono ha,?_⟩
  intro e hv
  obtain ⟨T,ht,hi,hf⟩ := h.lift e hv
  exact ⟨T,ht,hi,by simp,fun _ hw => .inr (hf _ hw)⟩

namespace Panel

theorem single (ht : P.x < Q.x) (hs : a < w.slope)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    Panel 1 a P Q (closedVerts P Q ∅) {w} := by
  have hh : a < secant P Q := by rw [secant_eq ht.ne hp hq]; exact hs
  have hs' := Stretch.edge ht hh
  refine ⟨hs',?_⟩
  intro e he
  obtain ⟨x,hx,hy⟩ := exists_between (he.keeps.time _ hs'.left _ hs'.right ht)
  refine ⟨.leaf (e.w w), .leaf ⟨_, .inl rfl⟩ ⟨x,hx,hy⟩
    (he.keeps.hit _ hs'.left _ (mem_singleton_self w) hp)
    (he.keeps.hit _ hs'.right _ (mem_singleton_self w) hq), empty_subset _,?_,?_⟩
  · simp [Tree.leaf]
  · intro u hu
    exact .inl (by simpa [Tree.leaf] using hu)

/-- Join two trees at the common vertex, prescribing the new root.
All fixed chords of the left tree are ascending and all those of the
right tree descending. Either set of fixed chords can be empty. -/
theorem fork (hl : Panel k a P C V F) (hr : Panel k a C Q W G)
    (hu : ∀ u ∈ F, ¬Desc u) (hv : ∀ v ∈ G, Desc v)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    Panel (k+1) a P Q (V ∪ W) (insert w (F ∪ G)) := by
  have hs := hl.span.join hr.span
  refine ⟨hs,?_⟩
  intro e he
  have hF : F ⊆ insert w (F ∪ G) := subset_union_left.trans (subset_insert _ _)
  have hG : G ⊆ insert w (F ∪ G) := subset_union_right.trans (subset_insert _ _)
  obtain ⟨L,hL⟩ := hl.paint e (he.mono subset_union_left hF)
  obtain ⟨R,hR⟩ := hr.paint e (he.mono subset_union_right hG)
  have htime (X) (hx : X ∈ V) (Y) (hy : Y ∈ W) : X.x ≤ Y.x :=
    (hl.span.span X hx).2.trans (hr.span.span Y hy).1
  refine ⟨.fork (e.p C) (e.w w) L R, .fork ⟨_,.inl rfl⟩
    (he.keeps.hit _ hs.left _ (mem_insert_self _ _) hp)
    (he.keeps.hit _ hs.right _ (mem_insert_self _ _) hq) hL.shape hR.shape ?_,?_,?_,?_⟩
  · intro u hm v hn
    change v.slope < u.slope
    rcases hL.lines u hm with hm | hm <;> rcases hR.lines v hn with hn | hn
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      linarith [he.high _ (hF hx) (hu _ hx),he.low _ (hG hy) (hv _ hy)]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      have hh := (hn.mono subset_union_right).shallow he.bent
      linarith [he.high _ (hF hx) (hu _ hx),hh.2.1]
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      have hh := (hm.mono subset_union_left).shallow he.bent
      linarith [he.low _ (hG hy) (hv _ hy),hh.1]
    · exact Deferred.drop he hs.inj subset_union_left subset_union_right htime hm hn
  · rw [image_union]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hl.span.right))
      (union_subset_union hL.inner hR.inner)
  · rw [image_insert,image_union]
    exact insert_subset_insert _ (union_subset_union hL.fixed hR.fixed)
  · rw [image_insert,image_union]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact .inl (mem_insert_self _ _)
    rcases mem_union.mp hx with hx | hx
    · exact (hL.lines x hx).imp (fun h => mem_insert_of_mem (mem_union_left _ h))
        (fun h => h.mono subset_union_left)
    · exact (hR.lines x hx).imp (fun h => mem_insert_of_mem (mem_union_right _ h))
        (fun h => h.mono subset_union_right)

end Panel

namespace Painted

def block (h : Painted k P Q V F e T) : Block :=
  ⟨_,_,_,_,_,h.shape⟩

def extras (T : Tree) (F : Finset Wire) (e : Motion) := T.lines \ F.image e.w

theorem cost (h : Painted k P Q V F e T) : (extras T F e).card ≤ chords k :=
  (card_le_card sdiff_subset).trans h.shape.card.le

theorem top (h : Painted k P Q V F e T) (hw : w ∈ extras T F e) : Deferred V e w :=
  (h.lines _ (mem_sdiff.mp hw).1).resolve_left (mem_sdiff.mp hw).2

end Painted
end Unbalanced
