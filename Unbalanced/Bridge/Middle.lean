module

public import Unbalanced.Bridge.Ports

/-!
# Inserting a complete chain between the attachments

The middle chain has no deferred chords. Its two attachment points
have only endpoint contacts. All its other transits are transported
together with the chain.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Conditions for an already constructed fixed chain, relative to
the incoming exits G, outgoing entries H and all the fixed wires F. -/
structure Middle (k : ℕ) (P Q : Point) (G H F : Finset Wire) (T : Chain) : Prop where
  fits : T.Fits k
  start : T.start = .pt P
  finish : T.finish = .pt Q
  first : T.first.d = .upper
  last : T.last.d = .upper
  lines : T.lines ⊆ F
  incoming : G ⊆ F
  outgoing : H ⊆ F
  orderL : ∀ w ∈ G, ∀ u ∈ T.first.T.lines, u.slope < w.slope
  orderR : ∀ w ∈ H, ∀ u ∈ T.last.T.lines, w.slope < u.slope
  hitL : ∀ w ∈ F, height P.x w = P.z → w ∈ G ∨ w ∈ T.first.T.lines
  hitR : ∀ w ∈ F, height Q.x w = Q.z → w ∈ H ∨ w ∈ T.last.T.lines
  admits : ∀ w ∈ F, T.Admits w

/-- Put the three pieces together, keeping only the selected old
sources and the new sources S. -/
def assembled (D E : Picture) (V W : Finset Point) (P Q : Point) (T : Chain)
    (F : Finset Wire) (old S : Finset Point) : Picture where
  A := D.A
  B := E.B
  V := (D.V ∪ V ∪ closedVerts P Q T.inner) ∪ (W ∪ E.V)
  F := F
  src := old ∪ S

variable {k b c : ℕ} {a : ℚ} {D E : Picture} {e : Motion} {P Q : Point}
  {F G H J K : Finset Wire} {S V W old : Finset Point} {L R T : Chain}

theorem Middle.realize (ht : Middle k P Q G H F T)
    (hl : Front k b D P V G F e L J) (hr : Rear k c E Q W H F e R K)
    (sl : Stretch a D.A P (D.V ∪ V)) (sm : Stretch a P Q (closedVerts P Q T.inner))
    (sr : Stretch a Q E.B (W ∪ E.V))
    (hv : View (assembled D E V W P Q T F old S).V F e)
    (ho : old ⊆ D.src) (hs : S ⊆ T.joints) :
    ∃ U Z, (assembled D E V W P Q T F old S).Realized k
      (b + chords k + 0 + (chords k + c)) e U Z := by
  let Y := closedVerts P Q T.inner
  have hm : Y ⊆ (assembled D E V W P Q T F old S).V :=
    subset_union_right.trans subset_union_left
  obtain ⟨A,hA⟩ := ht.fits.move ht.start ht.finish hv.keeps hm ht.lines
  have hB := hA.tile ht.lines ht.first ht.last
  have h₁ : Tile.Ordered L A (e.p P) := by
    intro w hw hh u hu _
    have hw' : w ∈ G.image e.w := hl.exits ▸ mem_filter.mpr ⟨hw,hh⟩
    rw [hA.first_T] at hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hw'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact hv.keeps.slope _ (ht.lines (T.first_subset hx)) _ (ht.incoming hv') (ht.orderL _ hv' _ hx)
  have h₂ : Tile.Ordered A R (e.p Q) := by
    intro w hw _ u hu hh
    have hu' : u ∈ H.image e.w := hr.entries ▸ mem_filter.mpr ⟨hu,hh⟩
    rw [hA.last_T] at hw
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hv.keeps.slope _ (ht.outgoing hv') _ (ht.lines (T.last_subset hx)) (ht.orderR _ hv' _ hx)
  have hL := hl.tile.join hB sl sm (hv.mono subset_union_left (Subset.refl _)) h₁
  have hU := hL.join hr.tile (sl.join sm) sr hv h₂
  refine ⟨_,_,Tile.realize hU ?_ ?_⟩
  · intro X hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hx
    apply mem_insert_of_mem
    apply mem_union_left
    apply mem_insert_of_mem
    rcases mem_union.mp hY with hY | hY
    · exact mem_union_left _ (hl.joints (mem_image_of_mem _ (ho hY)))
    · rw [hA.joints]
      exact mem_union_right _ (mem_image_of_mem _ (hs hY))
  · intro w hw
    refine ⟨⟨hl.fixed w hw,hA.admits w hw (ht.admits w hw),?_⟩,hr.fixed w hw,?_⟩
    · intro he hn hn'
      exfalso
      rcases ht.hitL w hw ((hv.keeps.iff_hit (hm sm.left) hw).mp he) with h | h
      · exact hn (mem_filter.mp (hl.exits.symm ▸ mem_image_of_mem e.w h :
          e.w w ∈ L.last.T.lines.filter (fun u => height (e.p P).x u = (e.p P).z))).1
      · apply hn'
        rw [hA.first_T]
        exact mem_image_of_mem _ h
    · intro he hn hn'
      exfalso
      rcases ht.hitR w hw ((hv.keeps.iff_hit (hm sm.right) hw).mp he) with h | h
      · exact hn' (mem_filter.mp (hr.entries.symm ▸ mem_image_of_mem e.w h :
          e.w w ∈ R.first.T.lines.filter (fun u => height (e.p Q).x u = (e.p Q).z))).1
      · apply hn
        change e.w w ∈ A.last.T.lines
        rw [hA.last_T]
        exact mem_image_of_mem _ h

end Unbalanced
