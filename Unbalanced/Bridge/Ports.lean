module

public import Unbalanced.Bridge.Sides

/-!
# Realising the left and right attachments

Each side is now a chain of upper-ended blocks. The exposed end of
an attachment is below H. All lines incident there are prescribed
chords, so their order is preserved by the view.
-/

@[expose] public section

namespace Unbalanced

open Finset

structure Front (k b : ℕ) (D : Picture) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (b + chords k) D.A P (D.V ∪ V) F e T H
  joints : D.src.image e.p ⊆ T.joints
  exits : T.last.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  fixed : ∀ w ∈ F, T.Admits (e.w w)

structure Rear (k b : ℕ) (D : Picture) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (chords k + b) P D.B (V ∪ D.V) F e T H
  entries : T.first.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  fixed : ∀ w ∈ F, T.Admits (e.w w)

variable {D : Picture} {e : Motion} {β L a l h : ℚ} {k b : ℕ} {P : Point}
  {V : Finset Point} {F G : Finset Wire}

/-- The prefix can be drawn before the full set of later wires is known.
The eventual ambient family must preserve the same comparisons. -/
structure FrontPiece (k b : ℕ) (D : Picture) (β : ℚ) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (b + chords k) D.A P (D.V ∪ V) F e T H
  joints : D.src.image e.p ⊆ T.joints
  exits : T.last.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  accepts : ∀ F' : Finset Wire, F ⊆ F' → View (D.V ∪ V) F' e →
    ∀ w ∈ F', FrontPass D β P V G w → T.Admits (e.w w)

theorem front_piece (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P D.B P V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (D.V ∪ V) F e)
    (low : ∀ u ∈ G, Desc u) :
    ∃ T H, FrontPiece k b D β P V G F e T H := by
  obtain ⟨A,H,ht⟩ := hb e (hv.mono subset_union_left hf)
  have he := hv.mono (show V ⊆ D.V ∪ V from subset_union_right) hg
  obtain ⟨B,hB⟩ := hs.panel.paint _ he
  have ht' := hd.span.mono ha
  have ho := hB.after hs.panel.span ht hd ht' hv hf hg low
  refine ⟨_,_,(ht.tile hf).join (hB.tile hg) ht' hs.panel.span hv ho,
    fun _ hx => mem_insert_of_mem (mem_union_left _ (ht.joints hx)),?_,
    fun _ hsub hv' _ hw hp => hp.admits hd ht hs hB hv' (hf.trans hsub) hw low⟩
  ext w
  rw [mem_filter]
  constructor
  · exact fun h => hB.end_fixed hs.panel.span he hp h.1 h.2
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact ⟨hB.fixed (mem_image_of_mem _ hu),he.keeps.hit _ hs.panel.span.right _ hu (hs.lines _ hu).1⟩

theorem front (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P D.B P V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (D.V ∪ V) F e)
    (low : ∀ u ∈ G, Desc u) (had : ∀ w ∈ F, FrontPass D β P V G w) :
    ∃ T H, Front k b D P V G F e T H := by
  obtain ⟨T,H,h⟩ := front_piece hd hb ha hs hp hf hg hv low
  exact ⟨T,H,h.tile,h.joints,h.exits,fun w hw => h.accepts F (Subset.refl _) hv w hw (had w hw)⟩

theorem rear (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P P D.A V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (V ∪ D.V) F e)
    (high : ∀ u ∈ G, 1 < u.slope) (flat : ∀ X ∈ D.V, OnH X)
    (had : ∀ w ∈ F, BackPass P V G w) :
    ∃ T H, Rear k b D P V G F e T H := by
  obtain ⟨A,H,ht⟩ := hb e (hv.mono subset_union_right hf)
  have he := hv.mono (show V ⊆ V ∪ D.V from subset_union_left) hg
  obtain ⟨B,hB⟩ := hs.panel.paint _ he
  have ht' := hd.span.mono ha
  have ho := hB.before hs.panel.span ht hd ht' hv hf hg fun u hu => not_lt.mpr (high u hu).le
  refine ⟨_,_,(hB.tile hg).join (ht.tile hf) hs.panel.span ht' hv ho,?_,
    fun w hw => (had w hw).admits hd ht hs hB hv hw high flat⟩
  ext w
  rw [mem_filter]
  constructor
  · exact fun h => hB.start_fixed hs.panel.span he hp h.1 h.2
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact ⟨hB.fixed (mem_image_of_mem _ hu),he.keeps.hit _ hs.panel.span.left _ hu (hs.lines _ hu).1⟩

end Unbalanced
