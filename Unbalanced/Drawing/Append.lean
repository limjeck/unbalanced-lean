module

public import Unbalanced.Drawing.Blank

/-!
# Joining finite drawings at a free point

The signs on the neighbouring drawing suffice for all fixed wires.
For deferred chords we instead use the strict exterior test on the
combined vertex set.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {V : Finset Point} {P Q X : Point} {w : Wire} {e : Motion}

theorem Bent.weak (h : Bent V e) (hi : Set.InjOn Point.x ↑V) (hp : PairH V P Q)
    (hx : X ∈ V) (ht : X.x ≤ P.x ∨ Q.x ≤ X.x)
    (ht' : (e.p P).x < (e.p Q).x) :
    (e.p X).z ≤ height (e.p X).x (chord (e.p P) (e.p Q)) := by
  rcases ht with ht | ht
  · rcases ht.eq_or_lt with he | hl
    · rw [hi hx hp.1 he, chord_left]
    · exact (h.above P Q hp X hx (.inl hl)).le
  · rcases ht.eq_or_lt with he | hl
    · rw [← hi hp.2.1 hx he, chord_right ht'.ne]
    · exact (h.above P Q hp X hx (.inr hl)).le

namespace Picture

def append (D E : Picture) : Picture :=
  ⟨D.A,E.B,D.V ∪ E.V,D.F ∪ E.F,D.src ∪ E.src⟩

/-- All the exterior comparisons at a join on H. -/
structure Link (D E : Picture) : Prop where
  seam : D.B = E.A
  later : ∀ w ∈ D.F, ∀ P ∈ E.V, Flanks D.A P w
  earlier : ∀ w ∈ E.F, ∀ P ∈ D.V, Flanks P E.B w

variable {D E : Picture} {α L : ℚ} {k b c : ℕ} {T U : Chain} {H G : Finset Wire}

theorem Position.append (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    (D.append E).Position α L := by
  have hs := hd.span.join (show Stretch (-α) D.B E.B E.V by rw [hl.seam]; exact he.span)
  refine ⟨hd.range,hs,hd.start,he.finish,fun P hp => (mem_union.mp hp).elim
    (hd.under P) (he.under P),fun w hw => (mem_union.mp hw).elim (hd.flight w) (he.flight w),
    ?_,?_,?_,union_subset_union hd.sources he.sources⟩
  · intro w hw
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨P,hp,h⟩ := hd.contact w hw
      exact ⟨P,mem_union_left _ hp,h⟩
    · obtain ⟨P,hp,h⟩ := he.contact w hw
      exact ⟨P,mem_union_right _ hp,h⟩
  · intro P hp hP w hw hh v hv hv'
    rcases mem_union.mp hp with hp | hp
    · have h (u) (hu : u ∈ D.F ∪ E.F) (he' : height P.x u = P.z) : u ∈ D.F :=
        (mem_union.mp hu).resolve_right fun hu => (hl.earlier _ hu _ hp).free.1 he'
      exact hd.anchor _ hp hP w (h _ hw hh) hh v (h _ hv hv') hv'
    · have h (u) (hu : u ∈ D.F ∪ E.F) (he' : height P.x u = P.z) : u ∈ E.F :=
        (mem_union.mp hu).resolve_left fun hu => (hl.later _ hu _ hp).free.2 he'
      exact he.anchor _ hp hP w (h _ hw hh) hh v (h _ hv hv') hv'
  · intro w hw
    exact (mem_union.mp hw).elim (fun h => hl.later _ h _ he.span.right)
      fun h => hl.earlier _ h _ hd.span.left

theorem Realized.outside (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hi : Set.InjOn Point.x ↑V)
    (hsub : D.V ⊆ V) (hp : PairH V P Q) (ha : D.B.x ≤ P.x ∨ Q.x ≤ D.A.x) :
    T.Admits (chord (e.p P) (e.p Q)) := by
  have he (X) (hx : X ∈ D.V) : X.x ≤ P.x ∨ Q.x ≤ X.x :=
    ha.imp (fun h => (hd.span.span X hx).2.trans h) fun h => h.trans (hd.span.span X hx).1
  have hw (X) (hx : X ∈ D.V) := hv.bent.weak hi hp (hsub hx) (he X hx) (hv.before hp)
  apply Chain.Clears.admits (d := .upper) _ ht.fits
  refine ⟨by rw [ht.start]; exact hw _ hd.span.left,by rw [ht.finish]; exact hw _ hd.span.right,?_⟩
  intro Y hy
  obtain ⟨X,hx,rfl,h₁,h₂⟩ := ht.from_vertex hy
  apply hv.bent.above P Q hp X (hsub hx)
  rcases ha with ha | ha
  · have hh := (hd.span.span X hx).2.lt_of_ne (fun h => h₂.ne
      (congrArg (fun p => (e.p p).x) (hd.span.inj hx hd.span.right h)))
    exact .inl (hh.trans_le ha)
  · have hh := (hd.span.span X hx).1.lt_of_ne (fun h => h₁.ne
      (congrArg (fun p => (e.p p).x) (hd.span.inj hd.span.left hx h)))
    exact .inr (ha.trans_lt hh)

theorem Realized.later (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hsub : D.V ⊆ V) (hw : w ∈ F)
    (hh : ∀ P ∈ D.V, Flanks X P w) : T.Admits (e.w w) := by
  by_cases hs : Desc w
  · apply Chain.Clears.admits (d := .lower) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .lower (neg_lt_neg hl.2)
  · apply Chain.Clears.admits (d := .upper) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .upper hl.2

theorem Realized.earlier (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hsub : D.V ⊆ V) (hw : w ∈ F)
    (hh : ∀ P ∈ D.V, Flanks P X w) : T.Admits (e.w w) := by
  by_cases hs : Desc w
  · apply Chain.Clears.admits (d := .upper) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .upper hl.1
  · apply Chain.Clears.admits (d := .lower) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .lower (neg_lt_neg hl.1)

theorem Realized.append (ht : D.Realized k b e T H) (hu : E.Realized k c e U G)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E)
    (hv : View (D.append E).V (D.append E).F e) :
    (D.append E).Realized k (b+c) e (.cat T (e.p D.B) U) (H ∪ G) := by
  have hD := hv.mono (show D.V ⊆ (D.append E).V from subset_union_left)
    (show D.F ⊆ (D.append E).F from subset_union_left)
  have hE := hv.mono (show E.V ⊆ (D.append E).V from subset_union_right)
    (show E.F ⊆ (D.append E).F from subset_union_right)
  have hi := (hd.append he hl).span.inj
  have htime (X) (hx : X ∈ D.V) (Y) (hy : Y ∈ E.V) : X.x ≤ Y.x :=
    (hd.span.span X hx).2.trans (by rw [hl.seam]; exact (he.span.span Y hy).1)
  have hw (w) (hm : w ∈ (D.append E).F) :
      height (e.p D.B).x (e.w w) ≠ (e.p D.B).z := by
    rcases mem_union.mp hm with hm | hm
    · exact (hD.keeps.iff_hit hd.span.right hm).not.mpr (hd.free w hm).2
    · rw [hl.seam]
      exact (hE.keeps.iff_hit he.span.left hm).not.mpr (he.free w hm).1
  refine ⟨⟨ht.fits,hu.fits,ht.finish,by rw [hl.seam]; exact hu.start,fun _ => hu.first_width,?_⟩,
    ht.start,hu.finish,ht.first,hu.last,?_,?_,?_,?_,(card_union_le _ _).trans
      (Nat.add_le_add ht.cost hu.cost),?_,?_,?_,?_⟩
  · intro l hl' hcl r hr' hcr
    rw [ht.last]
    rw [hl.seam] at hcr
    exact Deferred.drop hv hi subset_union_left subset_union_right htime
      (ht.top _ (ht.last_top hd hD hl' hcl)) (hu.top _ (hu.first_top he hE hr' hcr))
  · simp only [Picture.append, image_union, Chain.inner]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hd.span.right))
      (union_subset_union ht.vertices hu.vertices)
  · simp only [Picture.append, image_union, Chain.joints]
    exact (union_subset_union ht.joints hu.joints).trans (subset_insert _ _)
  · intro w hw'
    simp only [Picture.append, image_union]
    rcases mem_union.mp hw' with hm | hm
    · exact (mem_union.mp (ht.lines hm)).elim
        (fun h => mem_union_left _ (mem_union_left _ h))
        (fun h => mem_union_right _ (mem_union_left _ h))
    · exact (mem_union.mp (hu.lines hm)).elim
        (fun h => mem_union_left _ (mem_union_right _ h))
        (fun h => mem_union_right _ (mem_union_right _ h))
  · intro w hw'
    exact (mem_union.mp hw').elim (fun h => (ht.top _ h).mono subset_union_left)
      fun h => (hu.top _ h).mono subset_union_right
  · intro w hm
    have hh : T.Allowed U (e.p D.B) (e.w w) := fun h => (hw w hm h).elim
    rcases mem_union.mp hm with h | h
    · exact ⟨ht.fixed w h,hu.later he hv subset_union_right hm (hl.later _ h),hh⟩
    · exact ⟨ht.earlier hd hv subset_union_left hm (hl.earlier _ h),hu.fixed w h,hh⟩
  · intro w hw'
    rcases mem_union.mp hw' with h | h
    · obtain ⟨P,Q,hp,rfl⟩ := ht.top _ h
      exact ⟨ht.extra _ h,hu.outside he hv hi subset_union_right (hp.mono subset_union_left)
        (.inr (htime _ hp.2.1 _ he.span.left)),fun hh hn => (hn (ht.exits _ h hh)).elim⟩
    · obtain ⟨P,Q,hp,rfl⟩ := hu.top _ h
      exact ⟨ht.outside hd hv hi subset_union_left (hp.mono subset_union_right)
        (.inl (htime _ hd.span.right _ hp.1)),hu.extra _ h,fun hh _ hn =>
          hn (hu.entries _ h (by rw [← hl.seam]; exact hh)) |>.elim⟩
  · intro w hw' ha
    rcases mem_union.mp hw' with h | h
    · exact ht.entries _ h ha
    · obtain ⟨P,Q,hp,rfl⟩ := hu.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_right) _ (mem_union_left _ hd.span.left)
        (.inl (hd.span.time.trans_le (htime _ hd.span.right _ hp.1)))).ne ha.symm).elim
  · intro w hw' ha
    rcases mem_union.mp hw' with h | h
    · obtain ⟨P,Q,hp,rfl⟩ := ht.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_left) _ (mem_union_right _ he.span.right)
        (.inr ((htime _ hp.2.1 _ he.span.left).trans_lt he.span.time))).ne ha.symm).elim
    · exact hu.exits _ h ha

theorem Flexible.append (ht : D.Flexible k b) (hu : E.Flexible k c)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    (D.append E).Flexible k (b+c) := by
  intro e hv
  obtain ⟨T,H,hT⟩ := ht e (hv.mono subset_union_left subset_union_left)
  obtain ⟨U,G,hU⟩ := hu e (hv.mono subset_union_right subset_union_right)
  exact ⟨_,_,hT.append hU hd he hl hv⟩

end Picture
end Unbalanced
