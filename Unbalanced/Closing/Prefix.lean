module

public import Unbalanced.Closing.Perturb

/-!
# Drawing all deferred chords

The prefix runs from the finite endpoint of the left block to the
first new upper arc. Its extra chords are now known, before the ascent
and the lower chain are drawn.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step

structure Prefix (k b : ℕ) (t : ℚ) (D : Picture) (G : Finset Wire) (V : Finset Point)
    (P : Point) (N : Chain) (J : Finset Wire) : Prop where
  fits : N.Fits k
  start : N.start = .pt origin
  finish : N.finish = .pt P
  first : N.first.d = .upper
  last : N.last.d = .upper
  lines : N.lines ⊆ D.F ∪ G ∪ J
  under : ∀ Y ∈ N.inner, Y.z ≤ Y.x
  cost : J.card ≤ b + chords k
  initial : ∀ w ∈ N.first.T.lines, height origin.x w = origin.z → w.slope < 21/20
  exits : N.last.T.lines.filter (fun w => height P.x w = P.z) = G
  shallow : ∀ w ∈ J, Shallow w
  above : ∀ w ∈ J, origin.z ≤ height origin.x w
  extra : ∀ w ∈ J, N.Admits w
  entries : ∀ w ∈ J, height origin.x w = origin.z → w ∈ N.first.T.lines
  accepts : ∀ F, D.F ∪ G ⊆ F → (∀ w ∈ F, w ∈ D.F ∪ G ∨ Later D t P w) →
    ∀ w ∈ F, FrontPass D (1/100) P V G w → N.Admits w

variable {k b : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G I : Finset Wire}
  {P X Y : Point} {A N : Chain} {w : Wire}

theorem Setup.prefix (s : Setup k L t D W E V G P X A) (hb : D.Flexible k b) :
    ∃ N I, Prefix k b t D G V P N I := by
  obtain ⟨e,he⟩ := s.bend
  have hv := he.view.mono (Subset.refl _) (show D.F ∪ G ⊆ early D G t P from subset_union_left)
  have hp := s.west.start_below s.param
  obtain ⟨N,I,h⟩ := front_piece s.deck.pos hb (by norm_num) s.depart hp.ne
    subset_union_left subset_union_right hv (fun _ hw => Departure.desc s.param s.depart hw)
  have ha : e.p D.A = origin := by rw [s.init,he.start]
  have hq : e.p P = P := he.off P hp.ne
  have hi (F : Finset Wire) : F.image e.w = F := by
    have hh : e.w = id := funext he.fixed
    rw [hh,image_id]
  have hl := h.tile.lines
  rw [hi] at hl
  have shallow (w) (hw : w ∈ I) := (h.tile.top w hw).shallow hv.bent
  refine ⟨N,I,h.tile.fits,by rw [h.tile.start,ha],by rw [h.tile.finish,hq],
    h.tile.first,h.tile.last,hl,?_,h.tile.cost,?_,by rw [← hq,h.exits,hi],shallow,?_,
    h.tile.extra,?_,?_⟩
  · intro Y hy
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp (h.tile.vertices hy)
    exact he.under _ hz
  · intro w hw hh
    rcases mem_union.mp (hl (N.first_subset hw)) with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact ((s.deck.pos.free _ hm).1 (by rwa [s.init])).elim
      · have : w.slope < 1 := Departure.desc s.param s.depart hm
        linarith
    · linarith [(shallow w hm).2.1]
  · intro w hw
    obtain ⟨Y,Z,hYZ,rfl⟩ := h.tile.top w hw
    have hh := hv.bent.weak s.span.inj hYZ s.span.left
      (.inl (s.span.span _ hYZ.1).1) (hv.before hYZ)
    rwa [ha] at hh
  · intro w hw hh
    exact h.tile.entries _ hw (by rwa [ha])
  · intro F hF hs w hw hp
    have hh := h.accepts F hF (s.extend_view he hs) _ hw hp
    rwa [he.fixed] at hh

theorem Prefix.overhead (h : Prefix k b t D G V P N I) (hp : P.z < P.x)
    (hs : 1 < w.slope) (hw : origin.z ≤ height origin.x w) :
    N.Admits w ∧ P.z < height P.x w := by
  obtain ⟨x,hx,hy⟩ := h.fits.room
  rw [h.start] at hx
  rw [h.finish] at hy
  have hh := after_diagonal hs ((Tip.before_pt.mp hx).trans (Tip.after_pt.mp hy))
    hp.le (show OnH origin from rfl) hw
  refine ⟨Chain.Clears.admits (d := .upper) ?_ h.fits,hh⟩
  refine ⟨by rw [h.start]; exact hw,by rw [h.finish]; exact hh.le,?_⟩
  intro Y hy
  have ht := (h.fits.inner_inside hy).1
  rw [h.start] at ht
  exact after_diagonal hs (Tip.before_pt.mp ht) (h.under _ hy) (show OnH origin from rfl) hw

end Unbalanced.Closing
