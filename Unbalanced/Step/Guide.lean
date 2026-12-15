module

public import Unbalanced.Step.Arcs

/-!
# Guiding the steep-entry cell

All slopes except the entries are in a short interval above those of
the second arc. Following them backwards from its start confines every
new vertex to the cone between two guide lines.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

def cone (t : ℚ) (P X : Point) :=
  1 ≤ X.x ∧ X.x ≤ P.x ∧
  height X.x (through P (3+4*t)) ≤ X.z ∧ X.z ≤ height X.x (through P (3+3*t))

def guideSlope (t : ℚ) (n i : ℕ) := -slot (-(3+4*t)) (-(3+3*t)) n i
def steepSlope (k i : ℕ) := -slot (-11) (-10) k i

variable {ω L t : ℚ} {P Q X : Point} {k n i : ℕ} {u w : Wire} {T : Chain}

theorem steep_mem (hi : i < k) : 10 < steepSlope k i ∧ steepSlope k i < 11 := by
  have hh := slot_mem (by norm_num : (-11:ℚ) < -10) hi
  unfold steepSlope
  constructor <;> linarith

theorem guide_mem (ht : 0 < t) (hi : i < n) :
    3+3*t < guideSlope t n i ∧ guideSlope t n i < 3+4*t := by
  have hh := slot_mem (by linarith : -(3+4*t) < -(3+3*t)) hi
  unfold guideSlope
  constructor <;> linarith

theorem cone_step (ht : 0 < t) (hq : cone t P Q) (hx : 1 ≤ X.x)
    (hx' : X.x < Q.x) (hi : i < n) (he : height X.x (through Q (guideSlope t n i)) = X.z) :
    cone t P X := by
  obtain ⟨hl,hr⟩ := guide_mem ht hi
  refine ⟨hx,hx'.le.trans hq.2.1,?_,?_⟩
  · rw [← he]
    exact (signed_earlier (d := .upper) (u := through Q (guideSlope t n i))
      (v := through P (3+4*t)) hx' hr
      (by rw [height_through_self]; exact hq.2.2.1)).le
  · rw [← he]
    exact (signed_earlier (d := .upper) (u := through P (3+3*t))
      (v := through Q (guideSlope t n i)) hx' hl
      (by rw [height_through_self]; exact hq.2.2.2)).le

theorem guide_plan (h : Parameters ω L t) (k n : ℕ) (P : Point) :
    EntryPlan .upper (cone t P) (fun i _ => guideSlope t n i) (steepSlope k) (K ω) k n := by
  have hk := (K_region h.pos h.small).2.1
  refine ⟨⟨?_,fun _ _ _ _ _ _ _ _ => rfl,?_⟩,?_,?_,?_⟩
  · intro _ _ i j _ hij _
    exact neg_lt_neg (slot_strict (by linarith [h.tolerance]) hij)
  · intro i _ hi X Y C hx hy h₁ h₂ he
    exact cone_step h.tolerance hy (hx.1.trans h₁.le) h₂ hi he
  · intro i _
    exact neg_lt_neg (slot_strict (by norm_num) (Nat.lt_succ_self _))
  · intro _ _ i hi j hj
    exact (guide_mem h.tolerance hj).2.trans
      ((by linarith [h.tiny] : 3+4*t < 10).trans (steep_mem hi).1)
  · intro Y X hy h₁ h₂ i hi he
    exact cone_step h.tolerance hy (by linarith) h₂ hi he

theorem guide_height (h : Parameters ω L t) (hp : P.x = 2-t/50) (hz : |P.z| < t)
    (hx : cone t P X) (hi : i < n) : East ω (through X (guideSlope t n i)) := by
  obtain ⟨hl,hr⟩ := guide_mem h.tolerance hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  rw [height_through] at h₃ h₄
  have hb : 0 < 2 - X.x := by linarith [h.tolerance]
  have hc : 0 ≤ P.x - X.x := sub_nonneg.mpr h₂
  have hd : P.x-X.x ≤ 1 := by linarith [h.tolerance]
  have h₅ := mul_le_mul_of_nonneg_left hd h.tolerance.le
  have h₆ := mul_nonneg h.tolerance.le hc
  have h₇ := mul_le_mul_of_nonneg_left (show 2-X.x ≤ 1 by linarith) h.tolerance.le
  have h₈ := mul_le_mul_of_nonneg_right hl.le hb.le
  have h₉ := mul_le_mul_of_nonneg_right hr.le hb.le
  have h₁₀ := mul_nonneg h.tolerance.le hb.le
  rw [East, slope_through, height_through, abs_lt, abs_lt]
  constructor <;> constructor <;>
    linarith [abs_lt.mp hz, h.narrow, h.tolerance, h.pos, h.tiny]

theorem guide_secant (h : Parameters ω L t) (hp : P.x = 2-t/50) (hz : |P.z| < t) :
    (K ω).x < P.x ∧ 5 < secant (K ω) P ∧ secant (K ω) P < 8 := by
  have hk := (K_region h.pos h.small).2
  have hh : (K ω).x = 2 - ω/8 := rfl
  have ht : (K ω).x < P.x := by linarith [h.narrow,h.pos]
  have he : (K ω).z = -2 * ω / 5 * (K ω).x := rfl
  have hl := mul_le_mul_of_nonneg_left hk.1 h.pos.le
  have hu := mul_le_mul_of_nonneg_left hk.2.le h.pos.le
  rw [secant_gt ht, secant_lt ht]
  exact ⟨ht,by linarith [abs_lt.mp hz, h.narrow, h.pos],by linarith [abs_lt.mp hz,h.narrow,h.pos]⟩

/-- All the ascent lines lie above the slope interval of the second arc.
Only its entries through K have large slopes. -/
structure Guide (ω t : ℚ) (k : ℕ) (P : Point) (T : Chain) : Prop where
  arc : Arc k (3+2*t) 11 (K ω) P T
  entries : ∀ w ∈ T.lines, height (K ω).x w = (K ω).z → 10 < w.slope
  other : ∀ w ∈ nonentries (K ω) T.lines, East ω w
  card : T.lines.card = J k

theorem guide (h : Parameters ω L t) (hk : 0 < k) (hp : P.x = 2-t/50) (hz : |P.z| < t) :
    ∃ T, Guide ω t k P T := by
  let N := J k - k
  have hP : cone t P P := by simp [cone]; linarith [h.tiny]
  obtain ⟨ht,hl,hr⟩ := guide_secant h hp hz
  have hm : mid (freeCount k) k < N := by
    unfold N
    rw [nonentry_count]
    exact (mid_bounds _ hk).2
  obtain ⟨T,ht'⟩ := (guide_plan h k N P).cell hk le_rfl hP ht
    (hr.trans ((by norm_num : (8:ℚ) < 10).trans (steep_mem (by omega : k-1 < k)).1))
    ((guide_mem h.tolerance hm).2.trans ((by linarith [h.tiny] : 3+4*t < 5).trans hl))
  obtain ⟨idx,_,htags⟩ := ht'.tags
  refine ⟨T,⟨ht'.start,ht'.finish,ht'.curved,ht'.widths,?_⟩,?_,?_,ht'.card⟩
  · intro w hw
    by_cases he : height (K ω).x w = (K ω).z
    · obtain ⟨i,hi,hh⟩ := ht'.entries _ hw he
      rw [hh]
      exact ⟨(by linarith [h.tiny] : 3+2*t < 10).trans (steep_mem hi).1,(steep_mem hi).2⟩
    · obtain ⟨_,hi,X,_,hh⟩ := htags _ (mem_filter.mpr ⟨hw,he⟩)
      have hs := guide_mem h.tolerance hi
      have hh' : w.slope = guideSlope t (J k-k) (idx w) := congrArg Wire.slope hh
      rw [hh']
      constructor <;> linarith [h.tolerance,h.tiny]
  · intro w hw hh
    obtain ⟨i,hi,he⟩ := ht'.entries _ hw hh
    exact he.symm ▸ (steep_mem hi).1
  · intro w hw
    obtain ⟨_,hi,X,hx,he⟩ := htags _ hw
    exact he.symm ▸ guide_height h hp hz hx hi

end Unbalanced.Step
