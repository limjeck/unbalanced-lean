module

public import Unbalanced.Closing.Run

/-!
# The long ascent and its cost

Force a crossing for each newly drawn chord and each wire of the first
unbounded block. The two middle arcs and the last block together fit
within the allowance for crossings on the lower chain.
-/

@[expose] public section

namespace Unbalanced.Closing

open Finset Step Counts

variable {k b n M : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w : Wire} {c : Counts}

theorem ascent (s : Setup k L t D W E V G P X A) (hk : 0 < k)
    (hp : Prefix k b t D G V P N I) (hl : Left k U) :
    ∃ Q R, Climb 1 t 5 k (E.card + (I ∪ U.lines).card + 2) Q R ∧ E ⊆ R.joints ∧
      ∀ w ∈ I ∪ U.lines, ∃ Y ∈ R.joints, height Y.x w = Y.z := by
  obtain ⟨C,Q,h⟩ := s.deck.east.endpoints s.param.tolerance (by linarith [s.param.tiny])
    (by norm_num) (show 2+t/50 ≤ 5 by linarith [s.param.tiny])
  have hend := h.end_height s.param.tolerance (by linarith [s.param.tiny]) le_rfl
  have he (v) (hv : v ∈ I ∪ U.lines) :
      9/10 < v.slope ∧ v.slope ≤ 3/2 ∧ -(1/100) < v.intercept ∧ v.intercept < 3/5 := by
    rcases mem_union.mp hv with hm | hm
    · obtain ⟨hh,hj,hi⟩ := hp.shallow v hm
      exact ⟨by linarith,by linarith,(abs_lt.mp hi).1,by linarith [abs_lt.mp hi]⟩
    · obtain ⟨hh,hj⟩ := hl.slopes v hm
      exact ⟨by linarith,hj,by linarith [(hl.intercept hm).1],(hl.intercept hm).2⟩
  refine ⟨Q,climb s.param hk le_rfl h ?_⟩
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he _ hw
  have ht : 1 < C.x := by linarith [h.start,s.param.tiny]
  rw [h.finish,height,height]
  exact ⟨by linarith [s.param.tiny],
    by linarith [mul_lt_mul_of_pos_right h₁ (show 0 < C.x by linarith),abs_lt.mp h.close,s.param.tiny],
    by linarith [abs_lt.mp hend,s.param.tiny]⟩

theorem crossing_cost (hl : Left k U) (hr : Right t k Q B) (hi : I.card ≤ curved (J k) c)
    (hw : W.card ≤ q (J k)*c.T) (he : E.card ≤ q (J k)*c.T)
    (ha : A.lines.card = (W.card+1)*J k)
    (ht : Climb 1 t 5 k (E.card + (I ∪ U.lines).card + 2) Q R) :
    A.lines.card + R.lines.card + B.lines.card ≤ finalDemand (J k) c := by
  have hj : chords k ≤ J k := by unfold J; omega
  have hu := hl.shape.card.le.trans hj
  have hb := hr.shape.card.le.trans hj
  have hv := (card_union_le I U.lines).trans (Nat.add_le_add hi hu)
  have hc : W.card + 1 + (E.card + (I ∪ U.lines).card + 2) + 1 ≤
      2*q (J k)*c.T + curved (J k) c + J k + 4 := by rw [mul_assoc]; omega
  have := Nat.mul_le_mul_left (J k) hc
  unfold finalDemand
  linarith [ht.card]

theorem lower_cost (hr : Climb 1 t 5 k n Q R)
    (hg : G.card ≤ k) (hc : A.lines.card + R.lines.card + B.lines.card ≤ M) :
    (demand 1 A R G (returning B)).card ≤ M := by
  apply (demand_card 1 A G (returning B) hr).trans
  have := hr.arc.nonentry_card
  have : (returning B).card ≤ B.lines.card := card_filter_le _ _
  omega

theorem Final.size (s : Final k b M n L t D W E V S G I P X Q N A T R U B)
    (hf : D.F.card ≤ q (J k)^2*c.T) (hi : I.card ≤ curved (J k) c)
    (hc : A.lines.card + R.lines.card + B.lines.card ≤ finalDemand (J k) c)
    (hs : J k-k+g k*M ≤ q (J k)^2*c.m) : HasDrawing k (finalSize k c) := by
  apply s.drawing.mono
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (family_card _ _ _ _ _ _) (card_union_le _ _)).trans
  rw [s.route.down.card,s.left.shape.card,mul_comm M]
  have := s.route.depart.cost
  have : chords k ≤ J k := by unfold J; omega
  unfold finalSize
  omega

end Unbalanced.Closing
