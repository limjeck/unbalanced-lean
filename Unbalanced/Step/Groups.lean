module

public import Unbalanced.Step.Before

/-!
# The families of fixed wires

We collect the old wires, both attachments and all the chords of the
central traverse. On the old vertices the only possible new contacts
are at the free right endpoint or at the selected sources.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

def family (D : Picture) (G H : Finset Wire) (A T R : Chain) :=
  D.F ∪ G ∪ (A.lines ∪ (T.lines ∪ R.lines)) ∪ H

variable {D : Picture} {G H : Finset Wire} {A T R : Chain} {w : Wire}

theorem mem_family :
    w ∈ family D G H A T R ↔ w ∈ D.F ∨ w ∈ G ∨ w ∈ A.lines ∨ w ∈ T.lines ∨ w ∈ R.lines ∨ w ∈ H := by
  simp only [family,mem_union]
  tauto

namespace Route

variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)

include s

theorem check_all (hr : ∀ w ∈ H, East ω w ∧ Q.z ≤ height Q.x w ∧
    ∀ v ∈ R.lines, w.slope < v.slope)
    (hw : w ∈ family D G H A T R) : Checked ω P X Q A T R G H w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact (s.check_desc hm hd).1
    · exact (s.check_asc hm hd).1
  · exact (s.check_west (.inr hm)).1
  · exact (s.check_west (.inl hm)).1
  · exact (s.check_down hm).1
  · exact (s.check_climb hm).1
  · obtain ⟨he,hq,hl⟩ := hr w hm
    exact (s.check_return hm he hq hl).1

theorem middle (hr : ∀ w ∈ H, East ω w ∧ Q.z ≤ height Q.x w ∧
    ∀ v ∈ R.lines, w.slope < v.slope) :
    Middle k P Q G H (family D G H A T R) (traverse ω X A T R) := by
  refine ⟨s.fits,s.start,s.finish,s.first,s.last,subset_union_right.trans subset_union_left,
    (subset_union_right.trans subset_union_left).trans subset_union_left,subset_union_right,
    ?_,?_,fun _ hw => (s.check_all hr hw).left,fun _ hw => (s.check_all hr hw).right,
    fun _ hw => (s.check_all hr hw).admits⟩
  · exact fun _ hw _ hu => s.depart_order hw (A.first_subset hu)
  · exact fun _ hw _ hu => (hr _ hw).2.2 _ (R.last_subset hu)

theorem before_all (hr : ∀ w ∈ H, East ω w)
    (hw : w ∈ family D G H A T R) : Before D ω P X V G T w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact s.before_old hm
  · exact s.before_depart hm
  · exact s.before_west hm
  · exact s.before_down hm
  · exact s.before_climb hm
  · exact s.before_below (by linarith [abs_lt.mp (hr _ hm).1]) (s.east_early (hr _ hm)).2

theorem anchors (hr : ∀ w ∈ H, East ω w) (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y)
    (Y) (hy : Y ∈ D.V) (hd : OnH Y) (u) (hu : u ∈ family D G H A T R) (h₁ : height Y.x u = Y.z)
    (w) (hw : w ∈ family D G H A T R) (h₂ : height Y.x w = Y.z) : u = w := by
  have uniquetarget (v) (hv : v ∈ nonentries X T.lines) (hh : height Y.x v = Y.z) : Y ∈ D.src := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨_,hs,Z,hz,hz'⟩ := s.down.other _ hm hn
    have he := unique_hit s.deck.pos hy (s.deck.pos.sources hz)
      (by linarith [s.param.pos] : v.slope ≤ -ω/100) hh hz'
    exact he.symm ▸ hz
  have hns : D.B ∉ D.src := fun hm => (s.deck.inside _ hm).2.false
  have hno (v) (hv : v ∈ D.F) (hs : Y ∈ D.src) : False :=
    hoff.elim (fun h => notMem_empty _ (h ▸ hv)) fun h => h _ hs hd
  rcases (s.before_all hr hu).hit _ hy h₁ with ha | ⟨ha,rfl⟩ | ha
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,rfl⟩ | hb
    · exact s.deck.pos.anchor Y hy hd u ha h₁ w hb h₂
    · exact ((s.deck.pos.free u ha).2 h₁).elim
    · exact (hno _ ha (uniquetarget _ hb h₂)).elim
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,_⟩ | hb
    · exact ((s.deck.pos.free w hb).2 h₂).elim
    · exact s.depart.anchor (s.west.start_below s.param) hd ha h₁ hb h₂
    · exact (hns (uniquetarget _ hb h₂)).elim
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,rfl⟩ | hb
    · exact (hno _ hb (uniquetarget _ ha h₁)).elim
    · exact (hns (uniquetarget _ ha h₁)).elim
    · exact s.down.unique Y hy u ha h₁ w hb h₂

theorem flight {α : ℚ} (ha : 3*ω < α) (hr : ∀ w ∈ H, L < w.slope)
    (hw : w ∈ family D G H A T R) : Flight α L w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact (s.deck.pos.flight w hm).imp_left fun h => h.trans (by linarith [s.param.pos])
  · left
    obtain ⟨_,hl,hh⟩ := s.depart.lines _ hm
    rw [abs_lt]
    constructor <;> linarith [s.param.pos,s.param.narrow,s.param.tolerance]
  · left
    rw [abs_lt]
    constructor <;> linarith [s.west_slopes hm,s.param.pos]
  · left
    rw [abs_lt]
    constructor <;> linarith [s.down.slopes hm,s.param.pos]
  · exact .inr (s.climb_slopes hm)
  · exact .inr (hr _ hm)

end Route
end Unbalanced.Step
