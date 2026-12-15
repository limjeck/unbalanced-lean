module

public import Unbalanced.Bridge.Passage

/-!
# Passing the fixed wires through the two attachments

On the left the new exits can touch the final point of the old
picture. On the right the return entries can touch the beginning of
the last gap. Such an incidence is always an actual chord endpoint.
-/

@[expose] public section

namespace Unbalanced

open Finset

def FrontPass (D : Picture) (β : ℚ) (P : Point) (V : Finset Point)
    (G : Finset Wire) (w : Wire) :=
  w ∈ G ∨ Passage D β w ∧ ∃ d : Bend, Passes d V P w

def BackPass (P : Point) (V : Finset Point) (G : Finset Wire) (w : Wire) :=
  w ∈ G ∨ (Passes .upper V P w ∧ 1 < w.slope) ∨ (Passes .lower V P w ∧ Desc w)

variable {D : Picture} {e : Motion} {β L a l h : ℚ} {k b : ℕ} {P Q X : Point}
  {V W : Finset Point} {F G H : Finset Wire} {w : Wire} {T : Chain} {B : Tree}

theorem FrontPass.admits (hpass : FrontPass D β P V G w) (hD : D.Position β L)
    (ht : D.Realized k b e T H) (h : Attached k a l h P D.B P V G)
    (hb : Painted k D.B P V G e B) (hv : View (D.V ∪ V) F e)
    (hf : D.F ⊆ F) (hw : w ∈ F) (low : ∀ u ∈ G, Desc u) :
    (Chain.cat T (e.p D.B) (.one hb.block)).Admits (e.w w) := by
  have hh := hv.mono (show D.V ⊆ D.V ∪ V from subset_union_left) (Subset.refl _)
  have he := hv.mono (show V ⊆ D.V ∪ V from subset_union_right) (Subset.refl _)
  rcases hpass with hm | ⟨hd,d,hp⟩
  · have hm' := hb.fixed (mem_image_of_mem e.w hm)
    have hu := (h.tips w hm).1
    have hc : Passes .upper D.V D.B w := by
      refine ⟨hu,?_⟩
      intro X hx hn
      have hl := (hD.span.span _ hx).2.lt_of_ne (fun he => hn (hD.span.inj hx hD.span.right he))
      exact before_diagonal (low _ hm) hl (hD.under _ hx) hD.finish hu
    exact ⟨ht.pass_tip hD hh hw (.inr rfl) hc, .inl hm',fun _ _ hn => (hn hm').elim⟩
  · have hl := hp.2 D.B h.panel.span.left (fun h' => h.panel.span.time.ne (congrArg Point.x h'))
    refine ⟨hd.admits hD ht hh hf hw,hb.clear h.panel.span he hw hl.le hp.1
      (fun X hX _ hn => hp.2 X hX hn),?_⟩
    intro hx
    exact (hl.ne (congrArg d.sign ((hh.keeps.iff_hit hD.span.right hw).mp hx).symm)).elim

theorem BackPass.admits (hpass : BackPass P V G w) (hD : D.Position β L)
    (ht : D.Realized k b e T H) (h : Attached k a l h P P D.A V G)
    (hb : Painted k P D.A V G e B) (hv : View (V ∪ D.V) F e)
    (hw : w ∈ F) (high : ∀ u ∈ G, 1 < u.slope) (flat : ∀ X ∈ D.V, OnH X) :
    (Chain.cat (.one hb.block) (e.p D.A) T).Admits (e.w w) := by
  have hh := hv.mono (show D.V ⊆ V ∪ D.V from subset_union_right) (Subset.refl _)
  have he := hv.mono (show V ⊆ V ∪ D.V from subset_union_left) (Subset.refl _)
  have ne : D.A ≠ P := fun e => h.panel.span.time.ne' (congrArg Point.x e)
  have after (X) (hx : X ∈ D.V) (hn : X ≠ D.A) : D.A.x < X.x :=
    (hD.span.span _ hx).1.lt_of_ne (fun h => hn (hD.span.inj hD.span.left hx h).symm)
  rcases hpass with hm | ⟨hp,hs⟩ | ⟨hp,hs⟩
  · have hm' := hb.fixed (mem_image_of_mem e.w hm)
    have hu := (h.tips w hm).2
    have hc : Passes .upper D.V D.A w := ⟨hu,fun X hx hn =>
      after_diagonal (high _ hm) (after X hx hn) (hD.under _ hx) hD.start hu⟩
    exact ⟨.inl hm', ht.pass_tip hD hh hw (.inl rfl) hc,fun _ hn => (hn hm').elim⟩
  · have hl := hp.2 D.A h.panel.span.right ne
    have hc : Passes .upper D.V D.A w := ⟨hl.le,fun X hx hn =>
      after_diagonal hs (after X hx hn) (hD.under _ hx) hD.start hl.le⟩
    refine ⟨hb.clear h.panel.span he hw hp.1 hl.le (fun X hX hn _ => hp.2 X hX hn),
      ht.pass_tip hD hh hw (.inl rfl) hc,?_⟩
    intro hx
    exact (hl.ne ((hh.keeps.iff_hit hD.span.left hw).mp hx).symm).elim
  · have hl := hp.2 D.A h.panel.span.right ne
    have hc : Passes .lower D.V D.A w := by
      refine ⟨hl.le,?_⟩
      intro X hx hn
      have hh := neg_lt_neg_iff.mp hl
      have ha : D.A.z = D.A.x := hD.start
      have hz : X.z = X.x := flat X hx
      apply neg_lt_neg
      unfold height at *
      linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr (after X hx hn).le)]
    refine ⟨hb.clear h.panel.span he hw hp.1 hl.le (fun X hX hn _ => hp.2 X hX hn),
      ht.pass_tip hD hh hw (.inl rfl) hc,?_⟩
    intro hx
    exact ((neg_lt_neg_iff.mp hl).ne ((hh.keeps.iff_hit hD.span.left hw).mp hx)).elim

end Unbalanced
