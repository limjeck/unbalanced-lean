module

public import Unbalanced.Step.Guide

/-!
# The ascent from K

Join the guide cell and the second upper arc. The k entries at K are
the only wires on this whole chain that need no upward transit on the
lower chain.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {k : ℕ} {l h : ℚ} {P Q : Point} {T : Chain}

theorem Chain.Fits.first_width (hf : T.Fits k) : T.first.Width k := by
  induction T with
  | one => exact hf
  | cat _ _ _ hl _ => exact hl hf.1

theorem Arc.first_width (a : Arc k l h P Q T) : T.first.n = k :=
  a.fits.first_width.resolve_right (fun hs => by simp [a.curved.first_bend] at hs)

theorem Arc.nonentry_card (a : Arc k l h P Q T) :
    (nonentries P T.lines).card + k = T.lines.card := by
  have he : T.lines.filter (fun w => height P.x w = P.z) =
      T.first.T.lines.filter (fun w => height P.x w = P.z) := by
    ext w
    simp only [mem_filter]
    exact ⟨fun h => ⟨(a.curved.extreme a.widths h.1).1 (by rw [a.start]; exact h.2),h.2⟩,
      fun h => ⟨T.first_subset h.1,h.2⟩⟩
  have hi := T.first.shape.at_tips.1.count
  rw [show T.first.A = .pt P from a.start,a.first_width] at hi
  have hc : (T.lines.filter (fun w => height P.x w = P.z)).card = k := by rw [he]; exact hi
  rw [← hc, add_comm,nonentries]
  exact card_filter_add_card_filter_not _

namespace Step

variable {ω L t y : ℚ} {V : Finset Point} {n : ℕ} {W : Finset Wire}

structure Climb (ω t y : ℚ) (k n : ℕ) (Q : Point) (T : Chain) : Prop where
  arc : Arc k (3-2*t) 11 (K ω) Q T
  entries : ∀ w ∈ T.lines, height (K ω).x w = (K ω).z → 10 < w.slope
  other : ∀ w ∈ nonentries (K ω) T.lines, East ω w
  card : T.lines.card ≤ n * J k
  finish : Q.x = y
  height_end : |Q.z - 3*(y-2)| < 40*t

theorem EndsAt.end_height (h : EndsAt 2 3 t y V P Q) (ht : 0 < t) (ht' : t ≤ 1) (hy : y ≤ 5) :
    |Q.z - 3*(y-2)| < 40*t := by
  have h₁ := h.shape.slopes _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _))
    h.time
  have hl := (secant_gt h.time).mp h₁.1
  have hh := (secant_lt h.time).mp h₁.2
  have hb : Q.x-P.x ≤ 4 := by linarith [h.start,h.finish]
  have hmul := mul_le_mul_of_nonneg_left hb ht.le
  rw [abs_lt]
  constructor <;> linarith [h.start,h.finish,abs_lt.mp h.close]

theorem climb (h : Parameters ω L t) (hk : 0 < k) (hy : y ≤ 5)
    (he : EndsAt 2 3 t y V P Q)
    (hw : ∀ w ∈ W, w.slope < 3-2*t ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ T, Climb ω t y k (V.card+W.card+2) Q T ∧ V ⊆ T.joints ∧
      ∀ w ∈ W, ∃ X ∈ T.joints, height X.x w = X.z := by
  obtain ⟨S,hs,hc,hh,hx,hcross⟩ := he.shape.cross_all he.inside hw
  obtain ⟨R,hr,hj,hcard⟩ := hh.fill hk he.time hx
  obtain ⟨A,ha⟩ := guide h hk he.start he.close
  have ht := ha.arc.cat hr
  have hno (w) (hm : w ∈ R.lines) : height (K ω).x w ≠ (K ω).z := by
    have := ht.curved.right_not_start ht.widths hm
    rw [ha.arc.start] at this
    exact this
  refine ⟨.cat A P R,⟨ht,?_,?_,?_,he.finish,he.end_height h.tolerance
    (by linarith [h.tiny]) hy⟩,fun _ hm => mem_insert_of_mem
      (mem_union_right _ (hj (hs hm))),?_⟩
  · intro w hm he
    exact ha.entries _ ((mem_union.mp hm).resolve_right (fun h => hno _ h he)) he
  · intro w hm
    rw [Chain.lines, nonentries_union (K ω) _ _ hno] at hm
    rcases mem_union.mp hm with hm | hm
    · exact ha.other _ hm
    · have hseg : Segment k 2 3 t y V P Q R := ⟨he,hr,hs.trans hj⟩
      exact (hseg.east h hy hm).1
  · rw [Chain.lines, card_union_of_disjoint ht.curved.disjoint, ha.card, hcard,
      add_comm (J k), ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro w hm
    obtain ⟨X,hX,hh⟩ := hcross _ hm
    exact ⟨X,mem_insert_of_mem (mem_union_right _ (hj hX)),hh⟩

theorem Sites.climb_short (h : Parameters ω L t) (hk : 0 < k) (hv : Sites 2 3 t V) :
    ∃ Q T, Climb ω t (2+t/50) k (V.card+2) Q T ∧ V ⊆ T.joints := by
  obtain ⟨P,Q,he⟩ := hv.endpoints h.tolerance (by linarith [h.tiny]) (by norm_num) (le_refl _)
  obtain ⟨T,ht,hj,_⟩ := climb (W := ∅) h hk (by linarith [h.tiny]) he (by simp)
  exact ⟨Q,T,ht,hj⟩

end Step
end Unbalanced
