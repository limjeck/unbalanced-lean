module

public import Unbalanced.Step.Inside

/-!
# Realising one finite construction

Both the initial and the recursive step use this lemma. The initial
targets are discarded. In a recursive step all old sources are retained.
The new ones are separated from them by time.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

variable {α ω L t a : ℚ} {D : Picture} {W E V Z S old : Finset Point} {G H : Finset Wire}
  {P X Q C : Point} {A T R : Chain} {k M b : ℕ} {c : Counts}

theorem family_card (D : Picture) (G H : Finset Wire) (A T R : Chain) :
    (family D G H A T R).card ≤ D.F.card + G.card + (A.lines.card +
      (T.lines.card + R.lines.card)) + H.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))) _)

/-- Start the first upper arc and connect the given picture to it. -/
theorem Input.depart (h : Input ω L t D W E) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ -ω) (hb : D.Flexible k b) :
    ∃ D' P X A V G, Deck ω L t D' W E ∧ D'.Flexible k (b + chords k) ∧
      D'.F = D.F ∧ D'.src = D.src ∧ D'.A = D.A ∧ WestArc ω t k W P X A ∧
      A.lines.card = (W.card+1)*J k ∧ Departure ω t k a D'.B P V G := by
  obtain ⟨P,X,A,hw,hn⟩ := h.west.short hk p.tolerance (by linarith [p.tiny])
    (by rw [abs_neg,abs_of_pos p.pos]; linarith [p.small])
  obtain ⟨C,V,G,hg⟩ := WestArc.departure hw p hk ha
  have ht : D.B.x < C.x := by
    linarith [abs_lt.mp (h.near _ h.pos.span.right).1,(WestArc.first_anchor hw p hg).1,p.pos]
  obtain ⟨D',hd,hb',hf,hs,hh,hc⟩ := h.pad hk hb hg.root_left.1 ht
  exact ⟨D',P,X,A,V,G,hd,hb',hf,hs,hh,hw,hn,by rw [hc]; exact hg⟩

theorem Route.source_disjoint
    (s : Route k M (E.card+2) ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)
    (ho : old ⊆ D.src) : Disjoint old S := by
  refine disjoint_left.mpr fun Y hy hy' => ?_
  have h₁ := (s.down.inside Y (T.joint_inner (s.down.sites hy'))).1
  have h₂ := (abs_lt.mp (s.deck.small Y (ho hy)).1).2
  linarith [s.param.small]

theorem Route.ready
    (s : Route k M (E.card+2) ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)
    (r : Range α L) (ha : 3*ω < α) (hr : Arrival t k (-α) Q C Z H) (hk : 0 < k)
    (hb : D.Flexible k (b + chords k)) (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y)
    (ho : old ⊆ D.src) (hl : ∀ Y ∈ old, ¬OnH Y) (hm : old.card + M = c.m)
    (hw : A.lines.card = (W.card+1)*J k)
    (hT : D.F.card + (W.card+E.card+4)*J k + 2*k + M*g k ≤ c.T)
    (hB : b + 4*chords k ≤ c.B) : ∃ U : Picture, U.Ready k c α L := by
  obtain ⟨U,hu⟩ := Blank.make hk hr.root_right.1 (on_diag (C.x+1)) (show C.x < C.x+1 by linarith)
  have he := s.assembly r ha hr (hu.position s.param.range) rfl hu.onH hoff
  refine Picture.ready (he.position ho s.new_sites)
    ((he.flexible hb hu.flexible ho s.new_sites).mono (by omega)) ?_ ?_ ?_
  · refine (family_card _ _ _ _ _ _).trans ?_
    have := s.depart.cost
    have := hr.cost
    have := s.climb.card
    rw [hw,s.down.card]
    linarith
  · change (old ∪ S).card = _
    rw [card_union_of_disjoint (s.source_disjoint ho),s.down.count,hm]
  · intro Y hy
    rcases mem_union.mp hy with hy | hy
    · exact hl Y hy
    · exact (s.below Y (by simp [(traverse ω X A T R).joint_inner (s.new_sites hy)])).ne

theorem finite_step (p : Parameters ω L t) (r : Range α L) (ha : 3*ω < α)
    (hk : 3 ≤ k) (h : Input ω L t D W E) (hb : D.Flexible k b)
    (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y) (ho : old ⊆ D.src) (hl : ∀ Y ∈ old, ¬OnH Y)
    (hs : J k-k+M*g k ≤ D.src.card) (hd : (W.card+E.card+3)*J k+k ≤ M)
    (hm : old.card + M = c.m)
    (hT : D.F.card + (W.card+E.card+4)*J k + 2*k + M*g k ≤ c.T)
    (hB : b + 4*chords k ≤ c.B) : ∃ U : Picture, U.Ready k c α L := by
  have hk' : 0 < k := by omega
  obtain ⟨D',P,X,A,V,G,hh,hb',hf,hsrc,_,hw,hn,hg⟩ :=
    h.depart p hk' (show -α ≤ -ω by linarith [p.pos]) hb
  obtain ⟨Q,R,hr,he⟩ := h.east.climb_short p hk'
  obtain ⟨C,Z,H,hH⟩ := hr.arrival p hk' (show -α ≤ 0 by linarith [r.pos])
  have hd' : (demand ω A R G H).card ≤ M := by
    refine (demand_card ω A G H hr).trans (le_trans ?_ hd)
    have hc : k ≤ R.lines.card := by have := hr.arc.nonentry_card; omega
    rw [hn]
    have hn' : R.lines.card - k + k = R.lines.card := Nat.sub_add_cancel hc
    linarith [hg.cost,hH.cost,hr.card]
  obtain ⟨T,S,s⟩ := route p hh hw hg hr (by linarith [p.tiny]) he
    (fun _ hw => hr.entry_east p hH hw) hk (by omega : 0 < M) hd' (by rw [hsrc]; exact hs)
  exact s.ready r ha hH hk' hb' (by rw [hf,hsrc]; exact hoff) (by rw [hsrc]; exact ho)
    hl hm hn (by rw [hf]; exact hT) hB

end Unbalanced.Step
