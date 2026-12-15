module

public import Unbalanced.Closing.Exterior

/-!
# Comparisons to preserve in the last bending

Before the long ascent is known, the old picture and the block leaving
the diagonal are already fixed. Test lines through the endpoint and
through the old sources control the entire families of future wires.
These test lines are used only for choosing the perturbation.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step

structure Setup (k : ℕ) (L t : ℚ) (D : Picture) (W E V : Finset Point) (G : Finset Wire)
    (P X : Point) (A : Chain) : Prop where
  param : Parameters 1 L t
  deck : Deck 1 L t D W E
  init : D.A = origin
  off : ∀ Y ∈ D.src, ¬OnH Y
  west : WestArc 1 t k W P X A
  depart : Departure 1 t k (-3) D.B P V G

/-- Two boundary slopes at the departure, and one at each source. -/
def tests (D : Picture) (t : ℚ) (P : Point) : Finset Wire :=
  insert (through P (-1+3*t)) (insert (through P (5/2)) (D.src.image (fun Y => through Y (-(1/100)))))

def early (D : Picture) (G : Finset Wire) (t : ℚ) (P : Point) := D.F ∪ G ∪ tests D t P

namespace Setup

variable {k : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G : Finset Wire}
  {P X Y Z : Point} {A : Chain} {w u : Wire} {e : Motion}
  (s : Setup k L t D W E V G P X A)

include s

theorem span : Stretch (-3) D.A P (D.V ∪ V) :=
  (s.deck.pos.span.mono (by norm_num)).join s.depart.panel.span

theorem under (hy : Y ∈ D.V ∪ V) : Y.z ≤ Y.x := by
  rcases mem_union.mp hy with hy | hy
  · exact s.deck.pos.under _ hy
  by_cases he : Y = P
  · subst Y; exact (s.west.start_below s.param).le
  · exact (s.depart.onH Y hy he).le

theorem time (hy : Y ∈ D.V ∪ V) (hd : OnH Y) : Y.x < P.x :=
  (s.span.span _ hy).2.lt_of_ne fun he =>
    (s.west.start_below s.param).ne (s.span.inj hy s.span.right he ▸ hd)

theorem low_test (hy : Y ∈ D.V ∪ V) (hd : OnH Y) :
    Y.z < height Y.x (through P (-1+3*t)) := by
  have hc := s.depart.above_left (w := through P (-1+3*t)) (by simp) le_rfl
  rcases mem_union.mp hy with hy | hy
  · have hh : D.B.z < height D.B.x (through P (-1+3*t)) :=
      hc.2 _ s.depart.panel.span.left (fun h => s.depart.panel.span.time.ne (congrArg Point.x h))
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with he | ht
    · rwa [s.deck.pos.span.inj hy s.deck.pos.span.right he]
    exact before_diagonal (by unfold Desc; rw [slope_through]; linarith [s.param.tiny])
      ht hd.le s.deck.pos.finish hh.le
  · exact hc.2 _ hy fun he => (s.west.start_below s.param).ne (he ▸ hd)

theorem high_test (hy : Y ∈ D.V ∪ V) (hd : OnH Y) :
    height Y.x (through P (5/2)) < Y.z := by
  rw [height_through]
  have hz : Y.z = Y.x := hd
  linarith [s.time hy hd,s.west.start_below s.param]

theorem source_tests (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hz : Z ∈ D.src) :
    (Y.x < Z.x ∧ Y.z < height Y.x (through Z (-(1/100)))) ∨
    (Z.x < Y.x ∧ height Y.x (through Z (-(1/100))) < Y.z) := by
  have he := s.deck.pos.sources hz
  have ht := (s.deck.inside _ hz).2
  rcases mem_union.mp hy with hy | hy
  · rcases lt_trichotomy Y.x Z.x with h | h | h
    · left
      refine ⟨h,?_⟩
      rw [height_through]
      linarith [(secant_gt h).mp (s.deck.pos.span.rise _ hy _ he h)]
    · exact (s.off _ hz (s.deck.pos.span.inj hy he h ▸ hd)).elim
    · right
      refine ⟨h,?_⟩
      rw [height_through]
      linarith [(secant_gt h).mp (s.deck.pos.span.rise _ he _ hy h)]
  · have hh := (s.depart.panel.span.span _ hy).1
    have hz : Y.z = Y.x := hd
    have hb : D.B.z = D.B.x := s.deck.pos.finish
    right
    refine ⟨ht.trans_le hh,?_⟩
    rw [height_through]
    linarith [(secant_gt ht).mp (s.deck.pos.span.rise _ he _ s.deck.pos.span.right ht)]

theorem no_test_hit (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ tests D t P) :
    height Y.x w ≠ Y.z := by
  simp only [tests,mem_insert,mem_image] at hw
  rcases hw with rfl | rfl | ⟨Z,hz,rfl⟩
  · exact (s.low_test hy hd).ne'
  · exact (s.high_test hy hd).ne
  · exact (s.source_tests hy hd hz).elim (fun h => h.2.ne') fun h => h.2.ne

theorem old_hit (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ D.F)
    (hh : height Y.x w = Y.z) : Y ∈ D.V ∧ Y.x < D.B.x := by
  rcases lt_or_ge Y.x D.B.x with ht | ht
  · exact ⟨(mem_union.mp hy).resolve_right (fun hm =>
      ht.not_ge (s.depart.panel.span.span _ hm).1),ht⟩
  have hb : D.B.z = D.B.x := s.deck.pos.finish
  have hy' : Y.z = Y.x := hd
  have he := s.deck.pos.flanks _ hw
  by_cases hn : Desc w
  · simp only [Flanks,hn,↓reduceIte] at he
    unfold height at he hh
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hn)) (sub_nonneg.mpr ht)]
  · simp only [Flanks,hn,↓reduceIte] at he
    unfold height at he hh
    linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hn)) (sub_nonneg.mpr ht)]

theorem no_pair (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ D.F)
    (hh : height Y.x w = Y.z) (hu : u ∈ G) : height Y.x u ≠ Y.z := by
  exact (before_diagonal (Departure.desc s.param s.depart hu) (s.old_hit hy hd hw hh).2
    hd.le s.deck.pos.finish (s.depart.tips _ hu).1).ne'

theorem anchors (Y) (hy : Y ∈ D.V ∪ V) (hd : OnH Y)
    (w) (hw : w ∈ early D G t P) (hh : height Y.x w = Y.z)
    (u) (hu : u ∈ early D G t P) (he : height Y.x u = Y.z) : w = u := by
  have hm (v) (hv : v ∈ early D G t P) (hf : height Y.x v = Y.z) : v ∈ D.F ∨ v ∈ G :=
    mem_union.mp ((mem_union.mp hv).resolve_right (fun h => s.no_test_hit hy hd h hf))
  rcases hm w hw hh with hw | hw <;> rcases hm u hu he with hu | hu
  · exact s.deck.pos.anchor Y (s.old_hit hy hd hw hh).1 hd w hw hh u hu he
  · exact (s.no_pair hy hd hw hh hu he).elim
  · exact (s.no_pair hy hd hu he hw hh).elim
  · exact s.depart.anchor (s.west.start_below s.param) hd hw hh hu he

theorem slopes (hw : w ∈ early D G t P) : w.slope < 1/2 ∨ 2 < w.slope := by
  simp only [early,tests,mem_union,mem_insert,mem_image] at hw
  rcases hw with (hm | hm) | rfl | rfl | ⟨Y,hy,rfl⟩
  · rcases s.deck.pos.flight _ hm with hh | hh
    · exact .inl ((le_abs_self _).trans_lt (hh.trans s.deck.pos.range.small))
    · exact .inr (s.param.steep.trans hh)
  · exact .inl (by linarith [(s.depart.lines _ hm).2.2,s.param.tiny])
  · left; rw [slope_through]; linarith [s.param.tiny]
  · right; norm_num
  · left; norm_num

end Setup
end Unbalanced.Closing
