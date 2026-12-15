module

public import Unbalanced.Closing.Prefix

/-!
# The four parts of the final drawing

Only nonparallel lines of the last block are prescribed as lower
crossings. The other lines of this block will be checked separately.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step

def returning (B : Tree) := B.lines.filter fun w => w.slope ≠ parallel

def wires (D : Picture) (G I : Finset Wire) (A T R : Chain) (U B : Tree) :=
  family D G B.lines A T R ∪ (I ∪ U.lines)

structure Final (k b M n : ℕ) (L t : ℚ) (D : Picture) (W E V S : Finset Point)
    (G I : Finset Wire) (P X Q : Point) (N A T R : Chain) (U B : Tree) : Prop where
  init : D.A = origin
  front : Prefix k b t D G V P N I
  left : Left k U
  right : Right t k Q B
  route : Route k M n 1 L t (-3) 5 D W E V G (returning B) P X Q A T R S
  crosses : ∀ w ∈ I ∪ U.lines, ∃ Y ∈ R.joints, height Y.x w = Y.z

namespace Final

variable {k b M n : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w u : Wire}
  (s : Final k b M n L t D W E V S G I P X Q N A T R U B)

include s

theorem order (hu : u ∈ B.lines) (hw : w ∈ R.lines) : u.slope < w.slope :=
  (s.right.band s.route.param hu).2.trans (s.route.climb.arc.slopes _ hw).1

theorem east (hw : w ∈ returning B) : East 1 w :=
  s.right.east s.route.param s.route.climb (mem_filter.mp hw).1 (mem_filter.mp hw).2

theorem middle : Middle k P Q G (returning B) (family D G (returning B) A T R)
    (traverse 1 X A T R) :=
  s.route.middle fun _ hw => ⟨s.east hw,s.right.weak (mem_filter.mp hw).1,
    fun _ hv => s.order (mem_filter.mp hw).1 hv⟩

theorem fits :
    (Chain.cat (.one s.left.block) origin (.cat N P
      (.cat (traverse 1 X A T R) Q (.one s.right.block)))).Fits k := by
  refine ⟨.inl rfl,⟨s.front.fits,⟨s.route.fits,.inl rfl,s.route.finish,rfl,fun _ => rfl,?_⟩,
    s.front.finish,s.route.start,fun _ => s.route.west.arc.first_width,?_⟩,
    rfl,s.front.start,fun _ => s.front.fits.first_width.resolve_right
      (fun he => by simp [s.front.first] at he),?_⟩
  · intro l hl _ r hr _
    rw [s.route.last]
    exact s.order hr (R.last_subset hl)
  · intro l hl hh r hr _
    rw [s.front.last]
    have hm : l ∈ G := s.front.exits ▸ (mem_filter.mpr ⟨hl,hh⟩ :
      l ∈ N.last.T.lines.filter (fun v => height P.x v = P.z))
    exact s.middle.orderL l hm r hr
  · intro l hl _ r hr hh
    exact (s.front.initial _ hr hh).trans (s.left.slopes _ hl).1

theorem control (hw : w ∈ family D G (returning B) A T R) :
    w ∈ D.F ∪ G ∨ Later D t P w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact .inl (mem_union_left _ hm)
  · exact .inl (mem_union_right _ hm)
  · exact .inr (.inl ⟨by linarith [(s.route.west.arc.slopes _ hm).2,s.route.param.tolerance],
      (s.route.first_weak hm).1⟩)
  · by_cases hh : height X.x w = X.z
    · exact .inr (.inl ⟨by linarith [(s.route.down.entries _ hm hh).2,s.route.param.tolerance],
        ((s.route.down_left hm).2.1 hh).le⟩)
    obtain ⟨_,hs,hh⟩ := s.route.down.other _ hm hh
    exact .inr (.inr (.inr ⟨by linarith,hh⟩))
  · exact .inr (.inr (.inl ⟨by linarith [(s.route.climb.arc.slopes _ hm).1,s.route.param.tiny],
      (s.route.check_climb hm).2.le⟩))
  · exact .inr (.inr (.inl ⟨by linarith [abs_lt.mp (s.east hm).1],
      (s.route.east_early (s.east hm)).2.le⟩))

theorem first_side (hw : w ∈ family D G (returning B) A T R) :
    (Chain.one s.left.block).Admits w ∧ height origin.x w ≠ origin.z ∧ w.slope ≠ parallel := by
  have hh := (s.route.before_all (fun _ hm => s.east hm) hw).starts
  rw [s.init] at hh
  have h₁ : w.slope < 1 ∨ 2 < w.slope := by
    rcases s.control hw with hm | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · rcases mem_union.mp hm with hm | hm
      · rcases s.route.deck.pos.flight _ hm with h | h
        · exact .inl (by linarith [le_abs_self w.slope])
        · exact .inr (s.route.param.steep.trans h)
      · exact .inl (Departure.desc s.route.param s.route.depart hm)
    · exact .inl (by linarith [s.route.param.tiny])
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  rcases h₁ with hl | hl
  · have hd : Desc w := hl
    simp only [Starts,hd,↓reduceIte] at hh
    exact ⟨s.left.above (by linarith) hh.le,hh.ne',by unfold parallel; linarith⟩
  · have hd : ¬Desc w := not_lt.mpr (by linarith : 1 ≤ w.slope)
    simp only [Starts,hd,↓reduceIte] at hh
    exact ⟨s.left.below (by unfold parallel; linarith) hh.le,hh.ne,by unfold parallel; linarith⟩

theorem last_side (hw : w ∈ family D G (returning B) A T R) :
    (Chain.one s.right.block).Admits w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact s.right.below (by unfold parallel; unfold Desc at hd; linarith)
        (s.route.check_desc hm hd).2.2.le
    · exact s.right.ascending s.route.param s.route.climb s.route.deck hm hd
        (s.route.check_asc hm hd).2.2.le
  · have hd : w.slope < 1 := Departure.desc s.route.param s.route.depart hm
    exact s.right.below (by unfold parallel; linarith) (s.route.check_west (.inr hm)).2.le
  · exact s.right.below (by unfold parallel; linarith [s.route.west_slopes hm])
      (s.route.check_west (.inl hm)).2.le
  · exact s.right.below (by unfold parallel; linarith [s.route.down.slopes hm])
      (s.route.check_down hm).2.le
  · exact s.right.above s.route.param (s.route.climb.arc.slopes _ hm).1.le (s.route.last_weak hm).2
  · exact .inl (mem_filter.mp hm).1

end Final
end Unbalanced.Closing
