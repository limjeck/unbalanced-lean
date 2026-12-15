module

public import Unbalanced.Closing.Ascent

/-!
# Closing the construction

Use the last array at scale one. After the copies and the departure
have been bent, all the extra lines are available for the long ascent.
The last lower chain is drawn only after both end blocks are known.
-/

@[expose] public section

namespace Unbalanced

open Finset Step Counts Closing

variable {k : ℕ} {c : Counts}

theorem Constructible.finish (hk : 3 ≤ k) (hc : Constructible k c)
    (hd : finalDemand (J k) c ≤ narrow k c)
    (hs : J k-k+g k*narrow k c ≤ q (J k)^2*c.m) : HasDrawing k (finalSize k c) := by
  have hk' : 0 < k := by omega
  obtain ⟨t,p⟩ := parameters (by norm_num : (0:ℚ) < 1) le_rfl
    (by norm_num : (2:ℚ) < 5/2) (by norm_num)
  obtain ⟨D₀,W,E,h₀⟩ := copies hk' (side_pos hk) p hc
  obtain ⟨D₁,P,X,A,V,G,h₁,hb₁,hf₁,hs₁,ha₁,hw,hn,hg⟩ :=
    h₀.toInput.depart p hk' (by norm_num : (-3:ℚ) ≤ -1) h₀.build
  have ht : origin.x < D₁.A.x := by
    rw [ha₁]
    change -1 < D₀.A.x
    linarith [abs_lt.mp (h₀.near _ h₀.pos.span.left).1]
  obtain ⟨D,h,hb,hf,hsrc,ha,hend⟩ := h₁.prepend hk' hb₁ (show OnH origin from rfl) ht
  have s : Setup k (5/2) t D W E V G P X A :=
    ⟨p,h,ha,by rw [hsrc,hs₁]; exact h₀.off,hw,by rw [hend]; exact hg⟩
  obtain ⟨N,I,hp⟩ := s.prefix hb
  have hi : I.card ≤ curved (J k) c := by
    unfold curved
    have := connectors hk
    have := hp.cost
    omega
  obtain ⟨U,hl⟩ := Closing.left hk'
  obtain ⟨Q,R,hr,he,hcross⟩ := ascent s hk' hp hl
  obtain ⟨B,hB⟩ := Closing.right p hk' Q
  have hcost := crossing_cost hl hB hi h₀.first h₀.second hn hr
  have hm : 0 < narrow k c := by
    have hj := (J_bounds hk).1
    apply lt_of_lt_of_le _ hd
    unfold finalDemand
    positivity
  have hsig (w) (hm : w ∈ returning B) := hB.east p hr (mem_filter.mp hm).1 (mem_filter.mp hm).2
  obtain ⟨T,S,ht⟩ := route p h hw s.depart hr le_rfl he hsig hk hm
    (lower_cost hr hg.cost (hcost.trans hd)) (by rw [hsrc,hs₁,h₀.sources,mul_comm (narrow k c)]; exact hs)
  exact (Final.mk ha hp hl hB ht hcross).size (by rw [hf,hf₁]; exact h₀.fixed) hi hcost hs

/-- Rational drawings of the required imbalance and size, before
compensating the transits. -/
theorem construction (k : ℕ) (hk : 3 ≤ k) : HasDrawing k (sizeBound 192 k) :=
  Counts.iterate hk (Constructible k) (Constructible.initial hk)
    (fun _ => Constructible.next hk) (fun _ => Constructible.finish hk)

end Unbalanced
