module

public import Unbalanced.Bridge.Attach

/-!
# Joining the pieces of a step

A tile records a realised chain and its own deferred chords. The
fixed wires come from a common ambient family. We check the latter
separately, since a fixed wire may cross several tiles.
-/

@[expose] public section

namespace Unbalanced

open Finset

structure Tile (k b : ℕ) (P Q : Point) (V : Finset Point) (F : Finset Wire)
    (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  fits : T.Fits k
  start : T.start = .pt (e.p P)
  finish : T.finish = .pt (e.p Q)
  first : T.first.d = .upper
  last : T.last.d = .upper
  vertices : T.inner ⊆ V.image e.p
  lines : T.lines ⊆ F.image e.w ∪ H
  top : ∀ w ∈ H, Deferred V e w
  cost : H.card ≤ b
  extra : ∀ w ∈ H, T.Admits w
  entries : ∀ w ∈ H, height (e.p P).x w = (e.p P).z → w ∈ T.first.T.lines
  exits : ∀ w ∈ H, height (e.p Q).x w = (e.p Q).z → w ∈ T.last.T.lines

variable {k b c : ℕ} {a : ℚ} {P Q C X Y : Point} {D : Picture}
  {V W Z : Finset Point} {F G H J : Finset Wire} {e : Motion} {T U : Chain} {w : Wire}

theorem Picture.Realized.tile (h : D.Realized k b e T H) (hf : D.F ⊆ F) :
    Tile k b D.A D.B D.V F e T H :=
  ⟨h.fits,h.start,h.finish,h.first,h.last,h.vertices,
    h.lines.trans (union_subset_union (image_subset_image hf) (Subset.refl _)),
    h.top,h.cost,h.extra,h.entries,h.exits⟩

theorem Painted.tile {B : Tree} (h : Painted k P Q V G e B) (hf : G ⊆ F) :
    Tile k (chords k) P Q V F e (.one h.block) (Painted.extras B G e) := by
  refine ⟨.inl rfl,rfl,rfl,rfl,rfl,h.inner,?_,fun _ hw => h.top hw,h.cost,?_,?_,?_⟩
  · intro w hw
    by_cases hm : w ∈ G.image e.w
    · exact mem_union_left _ (image_subset_image hf hm)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hm⟩)
  · exact fun _ hw => .inl (mem_sdiff.mp hw).1
  · exact fun _ hw _ => (mem_sdiff.mp hw).1
  · exact fun _ hw _ => (mem_sdiff.mp hw).1

theorem Chain.Moved.tile (h : Moved k e F P Q T U) (hf : T.lines ⊆ F)
    (ha : T.first.d = .upper) (hb : T.last.d = .upper) :
    Tile k 0 P Q (closedVerts P Q T.inner) F e U ∅ := by
  refine ⟨h.fits,h.start,h.finish,h.first_d.trans ha,h.last_d.trans hb,?_,?_,
    by simp,by simp,by simp,by simp,by simp⟩
  · rw [h.inner]
    exact image_subset_image fun _ hm => by simp [hm]
  · rw [h.lines, union_empty]
    exact image_subset_image hf

namespace Tile

theorem outside (ht : Tile k b P Q V F e T H) (hv : View Z F e)
    (hi : Set.InjOn Point.x ↑Z) (hsub : V ⊆ Z) (hs : Stretch a P Q V)
    (hp : PairH Z X Y) (ha : Q.x ≤ X.x ∨ Y.x ≤ P.x) :
    T.Admits (chord (e.p X) (e.p Y)) := by
  have he (A) (hm : A ∈ V) : A.x ≤ X.x ∨ Y.x ≤ A.x :=
    ha.imp (fun h => (hs.span A hm).2.trans h) fun h => h.trans (hs.span A hm).1
  have hw (A) (hm : A ∈ V) := hv.bent.weak hi hp (hsub hm) (he A hm) (hv.before hp)
  apply Chain.Clears.admits (d := .upper) _ ht.fits
  refine ⟨by rw [ht.start]; exact hw _ hs.left,by rw [ht.finish]; exact hw _ hs.right,?_⟩
  intro B hB
  obtain ⟨A,hm,rfl⟩ := mem_image.mp (ht.vertices hB)
  obtain ⟨h₁,h₂⟩ := ht.fits.inner_inside hB
  rw [ht.start,Tip.before_pt] at h₁
  rw [ht.finish,Tip.after_pt] at h₂
  apply hv.bent.above X Y hp A (hsub hm)
  rcases ha with ha | ha
  · have hh := (hs.span A hm).2.lt_of_ne (fun h => h₂.ne
      (congrArg (fun p => (e.p p).x) (hs.inj hm hs.right h)))
    exact .inl (hh.trans_le ha)
  · have hh := (hs.span A hm).1.lt_of_ne (fun h => h₁.ne
      (congrArg (fun p => (e.p p).x) (hs.inj hs.left hm h)))
    exact .inr (ha.trans_lt hh)

/-- Only incident lines need be compared at the common endpoint. -/
def Ordered (T U : Chain) (A : Point) :=
  ∀ u ∈ T.last.T.lines, height A.x u = A.z →
  ∀ v ∈ U.first.T.lines, height A.x v = A.z → v.slope < u.slope

theorem join (ht : Tile k b P C V F e T H) (hu : Tile k c C Q W F e U J)
    (hs : Stretch a P C V) (hs' : Stretch a C Q W) (hv : View (V ∪ W) F e)
    (ho : Ordered T U (e.p C)) :
    Tile k (b+c) P Q (V ∪ W) F e (.cat T (e.p C) U) (H ∪ J) := by
  have hi := (hs.join hs').inj
  have htime (X) (hx : X ∈ V) (Y) (hy : Y ∈ W) : X.x ≤ Y.x :=
    (hs.span _ hx).2.trans (hs'.span _ hy).1
  have hn : U.first.n = k :=
    hu.fits.first_width.resolve_right (fun h => by simp [hu.first] at h)
  refine ⟨⟨ht.fits,hu.fits,ht.finish,hu.start,fun _ => hn,by rw [ht.last]; exact ho⟩,
    ht.start,hu.finish,ht.first,hu.last,?_,?_,?_,(card_union_le _ _).trans
      (Nat.add_le_add ht.cost hu.cost),?_,?_,?_⟩
  · rw [image_union]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hs.right))
      (union_subset_union ht.vertices hu.vertices)
  · intro w hw
    rcases mem_union.mp hw with hm | hm
    · exact (mem_union.mp (ht.lines hm)).elim (mem_union_left _)
        fun h => mem_union_right _ (mem_union_left _ h)
    · exact (mem_union.mp (hu.lines hm)).elim (mem_union_left _)
        fun h => mem_union_right _ (mem_union_right _ h)
  · intro w hw
    exact (mem_union.mp hw).elim (fun h => (ht.top _ h).mono subset_union_left)
      fun h => (hu.top _ h).mono subset_union_right
  · intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨X,Y,hp,rfl⟩ := ht.top _ h
      exact ⟨ht.extra _ h,hu.outside hv hi subset_union_right hs' (hp.mono subset_union_left)
        (.inr (hs.span _ hp.2.1).2),fun hh hn => (hn (ht.exits _ h hh)).elim⟩
    · obtain ⟨X,Y,hp,rfl⟩ := hu.top _ h
      exact ⟨ht.outside hv hi subset_union_left hs (hp.mono subset_union_right)
        (.inl (hs'.span _ hp.1).1),hu.extra _ h,fun hh _ hn => (hn (hu.entries _ h hh)).elim⟩
  · intro w hw ha
    rcases mem_union.mp hw with h | h
    · exact ht.entries _ h ha
    · obtain ⟨X,Y,hp,rfl⟩ := hu.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_right) _ (mem_union_left _ hs.left)
        (.inl (hs.time.trans_le (hs'.span _ hp.1).1))).ne ha.symm).elim
  · intro w hw ha
    rcases mem_union.mp hw with h | h
    · obtain ⟨X,Y,hp,rfl⟩ := ht.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_left) _ (mem_union_right _ hs'.right)
        (.inr ((hs.span _ hp.2.1).2.trans_lt hs'.time))).ne ha.symm).elim
    · exact hu.exits _ h ha

theorem realize (ht : Tile k b D.A D.B D.V D.F e T H)
    (hj : D.src.image e.p ⊆ T.joints) (hf : ∀ w ∈ D.F, T.Admits (e.w w)) :
    D.Realized k b e T H :=
  ⟨ht.fits,ht.start,ht.finish,ht.first,ht.last,ht.vertices,hj,ht.lines,ht.top,
    ht.cost,hf,ht.extra,ht.entries,ht.exits⟩

end Tile
end Unbalanced
