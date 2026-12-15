module

public import Unbalanced.Drawing.Motion

/-!
# Transport of complete bounded chains

A simultaneous motion also transports transits through the old
junctions. The ambient set of wires may include chords from other
parts of the drawing.
-/

@[expose] public section

namespace Unbalanced.Chain

open Finset

structure Moved (k : ℕ) (e : Motion) (F : Finset Wire) (P Q : Point) (T U : Chain) : Prop where
  fits : U.Fits k
  start : U.start = .pt (e.p P)
  finish : U.finish = .pt (e.p Q)
  first_d : U.first.d = T.first.d
  last_d : U.last.d = T.last.d
  first_n : U.first.n = T.first.n
  last_n : U.last.n = T.last.n
  first_T : U.first.T = e.tree T.first.T
  last_T : U.last.T = e.tree T.last.T
  lines : U.lines = T.lines.image e.w
  inner : U.inner = T.inner.image e.p
  joints : U.joints = T.joints.image e.p
  admits : ∀ w ∈ F, T.Admits w → U.Admits (e.w w)

variable {k : ℕ} {P Q C : Point} {T U : Chain} {V : Finset Point}
  {F : Finset Wire} {e : Motion}

theorem Fits.move (h : T.Fits k) (ha : T.start = .pt P) (hb : T.finish = .pt Q)
    (he : e.Keeps V F) (hv : closedVerts P Q T.inner ⊆ V) (hw : T.lines ⊆ F) :
    ∃ U, Moved k e F P Q T U := by
  induction T generalizing P Q with
  | one b =>
    let g : Block := ⟨_,_,_,_,_,b.shape.move ha hb he hv hw⟩
    refine ⟨one g, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [joints]
    intro w hw h
    rcases h with hw' | h | h
    · exact .inl (mem_image_of_mem _ hw')
    · exact .inr (.inl (h.move ha hb he hv hw))
    · exact .inr (.inr (h.move ha hb he hv hw))
  | cat L C R hl hr =>
    obtain ⟨h₁,h₂,hL,hR,hn,ho⟩ := h
    have hc : C ∈ V := hv (by simp [inner])
    rw [inner, closedVerts_union, union_subset_iff] at hv
    have hwl : L.lines ⊆ F := subset_union_left.trans hw
    have hwr : R.lines ⊆ F := subset_union_right.trans hw
    obtain ⟨A,hA⟩ := hl h₁ ha hL hv.1 hwl
    obtain ⟨B,hB⟩ := hr h₂ hR hb hv.2 hwr
    refine ⟨cat A (e.p C) B, ?_, hA.start, hB.finish, hA.first_d, hB.last_d, hA.first_n,
      hB.last_n, hA.first_T, hB.last_T, ?_, ?_, ?_, ?_⟩
    · refine ⟨hA.fits,hB.fits,hA.finish,hB.start,?_,?_⟩
      · rw [hA.last_d, hB.first_n]; exact hn
      intro l hl' hcl r hr' hcr
      rw [hA.last_T] at hl'
      rw [hB.first_T] at hr'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hl'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr'
      have hfu := hwl (L.last_subset hu)
      have hfv := hwr (R.first_subset hv)
      rw [hA.last_d]
      exact he.signed hfv hfu (ho _ hu ((he.iff_hit hc hfu).mp hcl)
        _ hv ((he.iff_hit hc hfv).mp hcr))
    · simp only [lines, hA.lines, hB.lines, image_union]
    · simp only [inner, hA.inner, hB.inner, image_insert, image_union]
    · simp only [joints, hA.joints, hB.joints, image_insert, image_union]
    · intro w hw' had
      refine ⟨hA.admits w hw' had.1, hB.admits w hw' had.2.1, ?_⟩
      intro hh hl' hr'
      rw [hA.last_T] at hl' ⊢
      rw [hB.first_T] at hr' ⊢
      have hh' := had.2.2 ((he.iff_hit hc hw').mp hh)
        (fun h => hl' (mem_image_of_mem _ h)) (fun h => hr' (mem_image_of_mem _ h))
      have hu := hwl L.last_root
      have hv := hwr R.first_root
      exact hh'.imp
        (fun hh => ⟨he.slope _ hw' _ hu hh.1, he.slope _ hw' _ hv hh.2⟩)
        (fun hh => ⟨he.slope _ hu _ hw' hh.1, he.slope _ hv _ hw' hh.2⟩)

theorem Moved.verts (h : Moved k e F P Q T U) :
    closedVerts (e.p P) (e.p Q) U.inner = (closedVerts P Q T.inner).image e.p := by
  rw [h.inner]
  simp only [closedVerts, image_insert]

end Unbalanced.Chain
