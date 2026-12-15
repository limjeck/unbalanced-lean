module

public import Unbalanced.Step.Attachments

/-!
# The three central chains

The central interval runs from P along the first upper arc to X,
along the lower chain to K, then up to Q. It is the same in a finite
step and in the closing step. The family H supplies the last set of
crossings, from the return block or from the right unbounded cell.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

def demand (ω : ℚ) (A R : Chain) (G H : Finset Wire) :=
  A.lines ∪ G ∪ nonentries (K ω) R.lines ∪ H

/-- All the local geometry before the exterior comparisons. -/
structure Route (k M n : ℕ) (ω L t a y : ℚ) (D : Picture)
    (W E V : Finset Point) (G H : Finset Wire) (P X Q : Point)
    (A T R : Chain) (S : Finset Point) : Prop where
  param : Parameters ω L t
  deck : Deck ω L t D W E
  west : WestArc ω t k W P X A
  depart : Departure ω t k a D.B P V G
  climb : Climb ω t y k n Q R
  ends : y ≤ 5
  sites : E ⊆ R.joints
  down : Descent ω k M D X (demand ω A R G H) T S

def traverse (ω : ℚ) (X : Point) (A T R : Chain) :=
  Chain.cat A X (Chain.cat T (K ω) R)

variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}

theorem demand_card (ω : ℚ) (A : Chain) (G H : Finset Wire)
    (hr : Climb ω t y k n Q R) :
    (demand ω A R G H).card ≤ A.lines.card + G.card + (R.lines.card-k) + H.card := by
  have he := hr.arc.nonentry_card
  have hb : (nonentries (K ω) R.lines).card = R.lines.card-k := by omega
  rw [← hb]
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)

theorem route (p : Parameters ω L t) (hd : Deck ω L t D W E)
    (ha : WestArc ω t k W P X A) (hg : Departure ω t k a D.B P V G)
    (hr : Climb ω t y k n Q R) (hy : y ≤ 5) (he : E ⊆ R.joints)
    (hH : ∀ w ∈ H, East ω w) (hk : 3 ≤ k) (hm : 0 < M)
    (hf : (demand ω A R G H).card ≤ M) (hs : J k-k+M*g k ≤ D.src.card) :
    ∃ T S, Route k M n ω L t a y D W E V G H P X Q A T R S := by
  have hw (w) (hw : w ∈ demand ω A R G H) : (West ω w ∧ X.z ≤ height X.x w) ∨ East ω w := by
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · have hh := (ha.arc.curved.tip_signs ha.arc.widths hw).2
          rw [ha.arc.finish] at hh
          exact .inl ⟨ha.west p hw,hh⟩
        · obtain ⟨hh,hl,_⟩ := hg.lines w hw
          have hgt (v) (hv : v ∈ A.lines) : v.slope < w.slope := by
            linarith [(ha.arc.slopes v hv).2,p.tolerance]
          have hx := (ha.arc.fits.clear_from_left (w := w) (d := .upper)
            (by simp [ha.arc.start,hh]) hgt).2
          rw [ha.arc.finish] at hx
          exact .inl ⟨ha.exit_west p hg hw,hx.le⟩
      · exact .inr (hr.other _ hw)
    · exact .inr (hH _ hw)
  obtain ⟨T,S,ht⟩ := lower_of_sources hd.pos hd.small p hk hm hf hs (ha.nearW p) hw
  exact ⟨T,S,p,hd,ha,hg,hr,hy,he,ht⟩

namespace Route

variable (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem start : (traverse ω X A T R).start = .pt P := s.west.arc.start

theorem finish : (traverse ω X A T R).finish = .pt Q := s.climb.arc.finish

theorem first : (traverse ω X A T R).first.d = .upper := s.west.arc.curved.first_bend

theorem last : (traverse ω X A T R).last.d = .upper := s.climb.arc.curved.last_bend

theorem new_sites : S ⊆ (traverse ω X A T R).joints :=
  fun _ hx => mem_insert_of_mem (mem_union_right _
    (mem_insert_of_mem (mem_union_left _ (s.down.sites hx))))

theorem west_slopes (hw : w ∈ A.lines) :
    -11*ω/10 < w.slope ∧ w.slope < -9*ω/10 := by
  obtain ⟨hl,hr⟩ := s.west.arc.slopes w hw
  constructor <;> linarith [s.param.narrow,s.param.pos]

theorem climb_slopes (hw : w ∈ R.lines) : L < w.slope :=
  (show L < 3-2*t by linarith [s.param.margin,s.param.tolerance]).trans (s.climb.arc.slopes w hw).1

theorem right_order (hu : u ∈ T.lines) (hw : w ∈ R.lines) : u.slope < w.slope := by
  linarith [(s.down.slopes hu).2, s.climb_slopes hw,s.param.pos,s.param.steep]

theorem left_order (hu : u ∈ T.lines) (hh : height X.x u = X.z) (hw : w ∈ A.lines) :
    u.slope < w.slope := by
  linarith [(s.down.entries u hu hh).2,(s.west_slopes hw).1,s.param.pos]

theorem target_order (hu : u ∈ T.lines) (hh : height X.x u ≠ X.z) (hw : w ∈ A.lines) :
    w.slope < u.slope := by
  linarith [(s.down.other u hu hh).1,(s.west_slopes hw).2,s.param.pos]

theorem depart_order (hu : u ∈ G) (hw : w ∈ A.lines) : w.slope < u.slope := by
  linarith [(s.depart.lines _ hu).2.1,(s.west.arc.slopes _ hw).2,s.param.tolerance]

theorem fits : (traverse ω X A T R).Fits k := by
  refine ⟨s.west.arc.fits,⟨s.down.fits,s.climb.arc.fits,s.down.finish,s.climb.arc.start,
    fun _ => s.climb.arc.first_width,?_⟩,s.west.arc.finish,s.down.start,fun _ => s.down.first,?_⟩
  · intro l hl _ r hr _
    rw [s.down.curved.last_bend]
    exact neg_lt_neg (s.right_order (T.last_subset hl) (R.first_subset hr))
  · intro l hl _ r hr hh
    rw [s.west.arc.curved.last_bend]
    exact s.left_order (T.first_subset hr) hh (A.last_subset hl)

theorem ends_time : 15/8 < Q.x ∧ Q.x ≤ 5 := by
  have ht := s.climb.arc.time
  have hh := (K_region s.param.pos s.param.small).2.1
  exact ⟨by linarith,s.climb.finish.le.trans s.ends⟩

end Route
end Unbalanced.Step
