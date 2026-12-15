module

public import Unbalanced.Step.Finite

/-!
# The finite induction

The common construction specialises to the initial target list and
to an array of existing drawings. Each step works with any requested
slope tolerances, so the input drawing can be requested with smaller
tolerances before making the copies.
-/

@[expose] public section

namespace Unbalanced

open Finset Step

variable {k : ℕ} {c : Counts}

theorem Counts.side_pos (hk : 3 ≤ k) : 0 < q (J k) := by
  have hj := (J_bounds hk).1
  unfold q
  positivity

theorem Counts.connectors (hk : 3 ≤ k) :
    (q (J k)^2 - 1)*chords k + 4*chords k ≤ 3*J k*q (J k)^2 := by
  have hh : q (J k)^2 - 1 + 4 ≤ 6*q (J k)^2 := by
    have := pow_pos (side_pos hk) 2
    omega
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ hh).trans (by unfold J; exact le_of_eq (by ring))

namespace Constructible

theorem initial (hk : 3 ≤ k) : Constructible k (Counts.initial k) := by
  intro α L r
  obtain ⟨t,p⟩ := parameters (by linarith [r.pos] : 0 < α/4) (by linarith [r.small])
    r.steep r.room
  let M := J k ^ 2
  obtain ⟨D,h,hb,hem,hs,_⟩ := Step.seed p (by omega : 0 < k) (J k-k+M*g k)
  refine finite_step p r (by linarith [r.pos]) hk h hb (.inl hem) (empty_subset _) (by simp)
    (le_of_eq hs.symm) ?_ (by simp [M,Counts.initial]) ?_ ?_
  · simp only [card_empty,zero_add]
    have hj := (J_bounds hk).1
    unfold M
    nlinarith [le_J k]
  · simp only [hem,card_empty,zero_add,Counts.initial,M]
    exact le_of_eq (by ring)
  · simp only [Counts.initial,M]
    exact le_of_eq (by ring)

theorem next (hk : 3 ≤ k) (hc : Constructible k c)
    (hd : Counts.demand (J k) c ≤ Counts.narrow k c)
    (hs : J k-k+g k*Counts.narrow k c ≤ Counts.q (J k)^2*c.m) :
    Constructible k (Counts.next k c) := by
  intro α L r
  obtain ⟨t,p⟩ := parameters (by linarith [r.pos] : 0 < α/4) (by linarith [r.small])
    r.steep r.room
  obtain ⟨D,W,E,h⟩ := copies (by omega : 0 < k) (Counts.side_pos hk) p hc
  have hj := le_J k
  have hw := Nat.mul_le_mul_right (J k) (Nat.add_le_add h.first h.second)
  refine finite_step (M := Counts.narrow k c) p r (by linarith [r.pos]) hk h.toInput h.build
    (.inr h.off) (Subset.refl _) h.off ?_ ?_ ?_ ?_ ?_
  · rw [mul_comm (Counts.narrow k c),h.sources]
    exact hs
  · apply le_trans _ hd
    unfold Counts.demand
    linarith
  · rw [h.sources]
    rfl
  · have hh : 2*k ≤ J k := by
      unfold J chords
      have := Nat.lt_two_pow_self (n := k)
      omega
    have he := Nat.sub_add_cancel hj
    dsimp only [Counts.next]
    linarith [h.fixed]
  · dsimp only [Counts.next]
    rw [add_assoc]
    exact Nat.add_le_add_left (Counts.connectors hk) _

end Constructible
end Unbalanced
