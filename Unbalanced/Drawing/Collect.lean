module

public import Unbalanced.Drawing.Gap

/-!
# Collecting a finite ordered family of copies

Insert one ordinary upper block in each gap. Even though a gap adds
many vertices, it needs no new fixed wire and consumes no source.
-/

@[expose] public section

namespace Unbalanced.Picture

open Finset

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {f : ι → ℚ} {E : ι → Picture}
  {α L τ : ℚ} {k : ℕ} {c : Counts} {D : Picture}

/-- Properties of the joined copies used in the next step. -/
structure Collected (E : ι → Picture) (I : Finset ι) (D : Picture)
    (k : ℕ) (c : Counts) (α L : ℚ) : Prop where
  pos : D.Position α L
  build : D.Flexible k (I.card * c.B + (I.card - 1) * chords k)
  first : ∃ i ∈ I, D.A = (E i).A
  last : ∃ i ∈ I, D.B = (E i).B
  vertices : ∀ P ∈ D.V, OnH P ∨ ∃ i ∈ I, P ∈ (E i).V
  wires : ∀ w ∈ D.F, ∃ i ∈ I, w ∈ (E i).F
  fixed : D.F.card ≤ I.card * c.T
  sources : D.src.card = I.card * c.m
  off : ∀ P ∈ D.src, ¬OnH P

theorem collect (hk : 0 < k) (hI : I.Nonempty) (hf : Set.InjOn f ↑I)
    (ha : ∀ i ∈ I, ∀ j ∈ I, f i < f j → (E i).Apart (E j))
    (hp : ∀ i ∈ I, (E i).Position α L)
    (hb : ∀ i ∈ I, (E i).Flexible k c.B)
    (ht : ∀ i ∈ I, (E i).F.card ≤ c.T)
    (hs : ∀ i ∈ I, (E i).src.card = c.m)
    (ho : ∀ i ∈ I, ∀ P ∈ (E i).src, ¬OnH P) :
    ∃ D, Collected E I D k c α L := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain ⟨i,hi,hmax⟩ := I.exists_max_image f hI
    let J := I.erase i
    have hcard := card_erase_add_one hi
    have hsub : J ⊆ I := erase_subset _ _
    by_cases hj : J.Nonempty
    · obtain ⟨D,hD⟩ := ih J (erase_ssubset hi) hj (hf.mono (coe_subset.mpr hsub))
        (fun j hj k hk => ha j (hsub hj) k (hsub hk)) (fun j hj => hp j (hsub hj))
        (fun j hj => hb j (hsub hj)) (fun j hj => ht j (hsub hj))
        (fun j hj => hs j (hsub hj)) (fun j hj => ho j (hsub hj))
      have hfar (j) (hj : j ∈ J) : (E j).Apart (E i) := by
        have hji := (mem_erase.mp hj).1
        exact ha j (hsub hj) i hi ((hmax j (hsub hj)).lt_of_ne fun h => hji (hf (hsub hj) hi h))
      obtain ⟨j,hj',heq⟩ := hD.last
      have hap : D.Apart (E i) := by
        intro X hx Y hy
        rcases hD.vertices X hx with hd | ⟨a,ha,hm⟩
        · have hh := hfar j hj' _ (hp _ (hsub hj')).span.right Y hy
          exact hh.extend_left (hp _ (hsub hj')).finish hd (heq ▸ (hD.pos.span.span X hx).2)
        · exact hfar a ha X hm Y hy
      have hpos := hp i hi
      obtain ⟨V,hV⟩ := Blank.make hk hD.pos.finish hpos.start
        (hap _ hD.pos.span.right _ hpos.span.left).1
      obtain ⟨hpos',hb'⟩ := connect_gap hD.pos hpos hD.build (hb i hi) hap hV
      have hc : I.card = J.card + 1 := hcard.symm
      refine ⟨D.connect (E i) V,hpos',hb'.mono ?_,?_,⟨i,hi,rfl⟩,?_,?_,?_,?_,?_⟩
      · rw [hc, Nat.add_sub_cancel, add_mul, one_mul]
        have hj₁ := card_pos.mpr hj
        have he : J.card * chords k = (J.card-1)*chords k + chords k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj₁]
        rw [he]
        omega
      · obtain ⟨a,ha,he⟩ := hD.first
        exact ⟨a,hsub ha,he⟩
      · intro P hP
        rcases mem_union.mp hP with hP | hP
        · rcases mem_union.mp hP with hP | hP
          · rcases hD.vertices P hP with hh | ⟨a,ha,hm⟩
            · exact .inl hh
            · exact .inr ⟨a,hsub ha,hm⟩
          · exact .inl (hV.onH _ hP)
        · exact .inr ⟨i,hi,hP⟩
      · intro w hw
        rw [connect_F] at hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨a,ha,hm⟩ := hD.wires w hw
          exact ⟨a,hsub ha,hm⟩
        · exact ⟨i,hi,hw⟩
      · rw [connect_F,hc,add_mul,one_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add hD.fixed (ht i hi))
      · rw [connect_src,card_union_of_disjoint (hap.disjoint hD.pos hpos),hD.sources,
          hs _ hi,hc,add_mul,one_mul]
      · intro P hP
        rw [connect_src] at hP
        exact (mem_union.mp hP).elim (hD.off P) (ho i hi P)
    · have hJ := not_nonempty_iff_eq_empty.mp hj
      have hcard' : I.card = 1 := by rw [← hcard, show I.erase i = ∅ from hJ, card_empty]
      refine ⟨E i,hp i hi,?_,⟨i,hi,rfl⟩,⟨i,hi,rfl⟩,fun _ hm => .inr ⟨i,hi,hm⟩,
        fun _ hm => ⟨i,hi,hm⟩,?_,?_,ho i hi⟩
      · simpa [hcard'] using hb i hi
      · simpa [hcard'] using ht i hi
      · simpa [hcard'] using hs i hi

omit [DecidableEq ι] in
theorem Collected.near (h : Collected E I D k c α L)
    (hp : ∀ i ∈ I, (E i).Position α L)
    (hn : ∀ i ∈ I, ∀ P ∈ (E i).V, |P.x| < τ ∧ |P.z| < τ) :
    ∀ P ∈ D.V, |P.x| < τ ∧ |P.z| < τ := by
  intro P hm
  rcases h.vertices P hm with hh | ⟨i,hi,hP⟩
  · obtain ⟨i,hi,he⟩ := h.first
    obtain ⟨j,hj,he'⟩ := h.last
    have ha := abs_lt.mp (hn i hi _ (hp i hi).span.left).1
    have hb := abs_lt.mp (hn j hj _ (hp j hj).span.right).1
    have hu := h.pos.span.span _ hm
    rw [he,he'] at hu
    have ht : |P.x| < τ := abs_lt.mpr ⟨ha.1.trans_le hu.1,hu.2.trans_lt hb.2⟩
    exact ⟨ht,by rwa [show P.z = P.x from hh]⟩
  · exact hn i hi P hP

end Unbalanced.Picture
