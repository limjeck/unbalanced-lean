module

public import Unbalanced.Bridge.Tile

/-!
# Comparing the two sides of an attachment

At the end below H, only fixed chords can be incident. At the end on
H we compare a fixed slope with a deferred slope, or use strict
concavity for two deferred chords.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {k b : ℕ} {a l α : ℚ} {P Q X : Point} {D : Picture}
  {V W Z : Finset Point} {F G H : Finset Wire} {e : Motion} {T : Chain}
  {B : Tree} {w : Wire}

namespace Painted

theorem end_fixed (ht : Painted k P Q V G e B) (hs : Stretch a P Q V)
    (hv : View V G e) (hq : ¬OnH Q) (hw : w ∈ B.lines)
    (hh : height (e.p Q).x w = (e.p Q).z) : w ∈ G.image e.w := by
  apply (ht.lines _ hw).resolve_right
  rintro ⟨A,C,hc,rfl⟩
  have hl := (hs.span C hc.2.1).2.lt_of_ne (fun he =>
    hq (hs.inj hc.2.1 hs.right he ▸ hc.2.2.2.1))
  exact (hv.bent.above _ _ hc _ hs.right (.inr hl)).ne hh.symm

theorem start_fixed (ht : Painted k P Q V G e B) (hs : Stretch a P Q V)
    (hv : View V G e) (hp : ¬OnH P) (hw : w ∈ B.lines)
    (hh : height (e.p P).x w = (e.p P).z) : w ∈ G.image e.w := by
  apply (ht.lines _ hw).resolve_right
  rintro ⟨A,C,hc,rfl⟩
  have hl := (hs.span A hc.1).1.lt_of_ne (fun he =>
    hp (hs.inj hs.left hc.1 he ▸ hc.2.2.1))
  exact (hv.bent.above _ _ hc _ hs.left (.inl hl)).ne hh.symm

theorem after (ht : Painted k D.B Q V G e B) (hs : Stretch a D.B Q V)
    (hl : D.Realized k b e T H) (hd : D.Position α l) (hspan : Stretch a D.A D.B D.V)
    (hv : View (D.V ∪ V) F e) (hf : D.F ⊆ F) (hg : G ⊆ F)
    (low : ∀ w ∈ G, Desc w) : Tile.Ordered T (.one ht.block) (e.p D.B) := by
  intro u hu h₁ v hv' _
  have hud := hl.top _ (hl.last_top hd (hv.mono subset_union_left hf) hu h₁)
  rcases ht.lines v hv' with hm | hm
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    have hh := (hud.mono subset_union_left).shallow hv.bent
    linarith [hv.low w (hg hw) (low w hw),hh.1]
  · exact Deferred.drop hv (hspan.join hs).inj subset_union_left subset_union_right
      (fun _ hx _ hy => (hspan.span _ hx).2.trans (hs.span _ hy).1) hud hm

theorem before (ht : Painted k P D.A V G e B) (hs : Stretch a P D.A V)
    (hr : D.Realized k b e T H) (hd : D.Position α l) (hspan : Stretch a D.A D.B D.V)
    (hv : View (V ∪ D.V) F e) (hf : D.F ⊆ F) (hg : G ⊆ F)
    (high : ∀ w ∈ G, ¬Desc w) : Tile.Ordered (.one ht.block) T (e.p D.A) := by
  intro u hu _ v hv' h₂
  have hvd := hr.top _ (hr.first_top hd (hv.mono subset_union_right hf) hv' h₂)
  rcases ht.lines u hu with hm | hm
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    have hh := (hvd.mono subset_union_right).shallow hv.bent
    linarith [hv.high w (hg hw) (high w hw),hh.2.1]
  · exact Deferred.drop hv (hs.join hspan).inj subset_union_left subset_union_right
      (fun _ hx _ hy => (hs.span _ hx).2.trans (hspan.span _ hy).1) hm hvd

/-- Check the fixed wires that pass a mixed block on one side. -/
theorem clear (ht : Painted k P Q V G e B) (hs : Stretch a P Q V) (hv : View V F e)
    (hw : w ∈ F) {d : Bend}
    (hp : d.sign P.z ≤ d.sign (height P.x w)) (hq : d.sign Q.z ≤ d.sign (height Q.x w))
    (hi : ∀ X ∈ V, X ≠ P → X ≠ Q → d.sign X.z < d.sign (height X.x w)) :
    (Chain.one ht.block).Admits (e.w w) := by
  apply Chain.Clears.admits (T := .one ht.block) (d := d) _ (k := k) (Or.inl rfl)
  refine ⟨hv.keeps.weak hs.left hw hp,hv.keeps.weak hs.right hw hq,?_⟩
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp (ht.inner hy)
  have he := ht.shape.inner_inside _ hy
  exact hv.keeps.side X hx w hw d (hi _ hx
    (fun h => (Tip.before_pt.mp he.1).ne (congrArg (fun P => (e.p P).x) h.symm))
    (fun h => (Tip.after_pt.mp he.2).ne (congrArg (fun P => (e.p P).x) h)))

end Painted
end Unbalanced
