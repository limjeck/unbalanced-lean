module

public import Unbalanced.Closing.Setup

/-!
# Bending before the final crossings are specified

The test wires remain fixed. On both sides of each test wire all
later wires in its slope range have the requisite strict comparison.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step Filter

structure Bending (t : ℚ) (D : Picture) (V : Finset Point) (G : Finset Wire)
    (P : Point) (e : Motion) : Prop where
  view : View (D.V ∪ V) (early D G t P) e
  start : e.p origin = origin
  off : ∀ X, ¬OnH X → e.p X = X
  fixed : ∀ w, e.w w = w
  under : ∀ X ∈ D.V ∪ V, (e.p X).z ≤ (e.p X).x

/-- A new wire is controlled by one of the boundary slopes. -/
def Later (D : Picture) (t : ℚ) (P : Point) (w : Wire) :=
  (w.slope ≤ -1+3*t ∧ P.z ≤ height P.x w) ∨
  (5/2 ≤ w.slope ∧ height P.x w ≤ P.z) ∨
  (w.slope ≤ -(1/100) ∧ ∃ Z ∈ D.src, height Z.x w = Z.z)

def SameSide (Y : Point) (e : Motion) (w : Wire) :=
  (Y.z < height Y.x w ∧ (e.p Y).z < height (e.p Y).x w) ∨
  (height Y.x w < Y.z ∧ height (e.p Y).x w < (e.p Y).z)

variable {a : ℚ} {Y Z : Point} {w : Wire}

private theorem earlier (ht : Y.x < Z.x) (hs : w.slope ≤ a) (hh : Z.z ≤ height Z.x w)
    (hy : Y.z < height Y.x (through Z a)) : Y.z < height Y.x w := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]

private theorem earlier_below (ht : Y.x < Z.x) (hs : a ≤ w.slope) (hh : height Z.x w ≤ Z.z)
    (hy : height Y.x (through Z a) < Y.z) : height Y.x w < Y.z := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]

private theorem later (ht : Z.x < Y.x) (hs : w.slope ≤ a) (hh : height Z.x w = Z.z)
    (hy : height Y.x (through Z a) < Y.z) : height Y.x w < Y.z := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]

namespace Setup

variable {k : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G : Finset Wire}
  {P X Y Z : Point} {A : Chain} {w u : Wire} {e : Motion}
  (s : Setup k L t D W E V G P X A)

include s

theorem bend : ∃ e, Bending t D V G P e := by
  let C : Picture := ⟨D.A,P,D.V ∪ V,early D G t P,D.src⟩
  have hn (w) (hw : w ∈ C.F) : w.slope ≠ 1 := by
    rcases s.slopes hw with h | h <;> linarith
  have hk := C.bend_varies.keeps (by rw [Picture.bend_zero]; exact Motion.id_keeps _ _)
    (Eventually.of_forall (Picture.bend_hit_of s.anchors hn))
  obtain ⟨ν,hν,hk,hb⟩ := (eventually_pos.and
    (hk.and (Picture.bent_of (D := C) (fun _ hx => s.under hx)))).exists
  refine ⟨C.bend ν,⟨hk,hb,?_,?_⟩,C.bend_start ν,fun _ hd => Picture.bend_off hd C ν,
    fun _ => rfl,?_⟩
  · intro w hw hd
    rw [Picture.bend_wire]
    exact (s.slopes hw).resolve_right (fun hs => by unfold Desc at hd; linarith)
  · intro w hw hd
    rw [Picture.bend_wire]
    exact (s.slopes hw).resolve_left (fun hs => hd (by unfold Desc; linarith))
  · intro Y hy
    by_cases hd : OnH Y
    · rw [Picture.bend_z hd]
      exact sub_le_self _ (mul_nonneg hν.le (sq_nonneg _))
    · rw [Picture.bend_off hd]
      exact s.under hy

theorem same_side (b : Bending t D V G P e) (hw : Later D t P w)
    (hy : Y ∈ D.V ∪ V) (hd : OnH Y) : SameSide Y e w := by
  have upper (u) (hu : u ∈ tests D t P) (hh : Y.z < height Y.x u) :
      (e.p Y).z < height (e.p Y).x u := by
    have := b.view.keeps.side Y hy u (mem_union_right _ hu) .upper hh
    rw [b.fixed] at this
    exact this
  have lower (u) (hu : u ∈ tests D t P) (hh : height Y.x u < Y.z) :
      height (e.p Y).x u < (e.p Y).z := by
    have := b.view.keeps.side Y hy u (mem_union_right _ hu) .lower (neg_lt_neg hh)
    rw [b.fixed] at this
    exact neg_lt_neg_iff.mp this
  have ht := s.time hy hd
  have ht' := b.view.keeps.time Y hy P s.span.right ht
  rw [b.off _ (s.west.start_below s.param).ne] at ht'
  rcases hw with ⟨hs,hh⟩ | ⟨hs,hh⟩ | ⟨hs,Z,hz,hh⟩
  · have h := s.low_test hy hd
    exact .inl ⟨earlier ht hs hh h,earlier ht' hs hh (upper _ (by simp [tests]) h)⟩
  · have h := s.high_test hy hd
    exact .inr ⟨earlier_below ht hs hh h,earlier_below ht' hs hh (lower _ (by simp [tests]) h)⟩
  · have hm : Z ∈ D.V ∪ V := mem_union_left _ (s.deck.pos.sources hz)
    have hZ : through Z (-(1/100)) ∈ tests D t P :=
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))
    rcases s.source_tests hy hd hz with ⟨ht,h⟩ | ⟨ht,h⟩
    · have h' := b.view.keeps.time Y hy Z hm ht
      rw [b.off _ (s.off _ hz)] at h'
      exact .inl ⟨earlier ht hs hh.ge h,earlier h' hs hh.ge (upper _ hZ h)⟩
    · have h' := b.view.keeps.time Z hm Y hy ht
      rw [b.off _ (s.off _ hz)] at h'
      exact .inr ⟨later ht hs hh h,later h' hs hh (lower _ hZ h)⟩

theorem extend_view (b : Bending t D V G P e) {F : Finset Wire}
    (hF : ∀ w ∈ F, w ∈ D.F ∪ G ∨ Later D t P w) : View (D.V ∪ V) F e := by
  have hh (w) (hw : w ∈ F) : w.slope < 1/2 ∨ 2 < w.slope := by
    rcases hF w hw with h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact s.slopes (mem_union_left _ h)
    · exact .inl (by linarith [s.param.tiny])
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  refine ⟨⟨b.view.keeps.time,fun u _ v _ h => by rwa [b.fixed,b.fixed],?_,?_⟩,b.view.bent,?_,?_⟩
  · intro Y hy w hw he
    rcases hF w hw with hm | hm
    · exact b.view.keeps.hit _ hy _ (mem_union_left _ hm) he
    by_cases hd : OnH Y
    · rcases s.same_side b hm hy hd with h | h
      · exact (h.1.ne he.symm).elim
      · exact (h.1.ne he).elim
    · rwa [b.off _ hd,b.fixed]
  · intro Y hy w hw d he
    rcases hF w hw with hm | hm
    · exact b.view.keeps.side _ hy _ (mem_union_left _ hm) d he
    by_cases hd : OnH Y
    · rw [b.fixed]
      rcases s.same_side b hm hy hd with h | h <;> cases d <;>
        simp only [Bend.sign_upper,Bend.sign_lower,neg_lt_neg_iff] at he ⊢ <;> linarith
    · rwa [b.off _ hd,b.fixed]
  · intro w hw hd
    rw [b.fixed]
    exact (hh w hw).resolve_right (fun hs => by unfold Desc at hd; linarith)
  · intro w hw hd
    rw [b.fixed]
    exact (hh w hw).resolve_left (fun hs => hd (by unfold Desc; linarith))

end Setup
end Unbalanced.Closing
