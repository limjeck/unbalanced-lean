module

public import Unbalanced.Bridge.Base

/-!
# Attaching an arc to the diagonal

Add the prescribed exits or entries one at a time in order of length.
Their anchors are strictly ordered because the common endpoint lies
strictly below H. Each new gap is an ordinary deferred subtree.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A panel with all its fixed chords through X and all vertices
other than X on H. -/
structure Attached (k : ℕ) (a l h : ℚ) (X P Q : Point) (V : Finset Point)
    (F : Finset Wire) : Prop where
  panel : Panel k a P Q V F
  onH : ∀ Y ∈ V, Y ≠ X → OnH Y
  root : ∃ w ∈ F, height P.x w = P.z ∧ height Q.x w = Q.z
  lines : ∀ w ∈ F, height X.x w = X.z ∧ l < w.slope ∧ w.slope < h
  cost : F.card ≤ k
  tips : ∀ u ∈ F, P.z ≤ height P.x u ∧ Q.z ≤ height Q.x u
  hull : ∀ w : Wire, (∀ u ∈ F, ∀ Y ∈ V, Y ≠ X → height Y.x u = Y.z → Y.z < height Y.x w) →
    ∀ Y ∈ V, Y ≠ X → Y.z < height Y.x w

namespace Attached

variable {k : ℕ} {a l h m : ℚ} {P Q X Y : Point} {F : Finset Wire}
  {V : Finset Point} {u w : Wire}

theorem anchor (s : Attached k a l h X P Q V F) (hx : X.z < X.x)
    (hd : OnH Y) (hu : u ∈ F) (h₁ : height Y.x u = Y.z)
    (hw : w ∈ F) (h₂ : height Y.x w = Y.z) : u = w := by
  have hn : X.x ≠ Y.x := by
    intro he
    have := (s.lines u hu).1
    rw [he,h₁] at this
    unfold OnH at hd
    linarith
  have he := (secant_eq hn (s.lines _ hu).1 h₁).symm.trans (secant_eq hn (s.lines _ hw).1 h₂)
  rw [← through_eq h₁, ← through_eq h₂, he]

theorem root_left (s : Attached k a l h X P X V F) :
    OnH P ∧ ∃ w ∈ F, height P.x w = P.z := by
  obtain ⟨w,hw,hp,_⟩ := s.root
  exact ⟨s.onH P s.panel.span.left (fun h => s.panel.span.time.ne (congrArg Point.x h)),w,hw,hp⟩

theorem root_right (s : Attached k a l h X X Q V F) :
    OnH Q ∧ ∃ w ∈ F, height Q.x w = Q.z := by
  obtain ⟨w,hw,_,hq⟩ := s.root
  exact ⟨s.onH Q s.panel.span.right (fun h => s.panel.span.time.ne' (congrArg Point.x h)),w,hw,hq⟩

private theorem between_H {A B : Point} (ha : OnH A) (hb : OnH B) (hy : OnH Y)
    (hl : A.x ≤ Y.x) (hr : Y.x ≤ B.x) (h₁ : A.z < height A.x w)
    (h₂ : B.z < height B.x w) : Y.z < height Y.x w := by
  unfold OnH at ha hb hy
  unfold height at *
  rcases le_total 1 w.slope with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

private theorem left_time (hx : X.z < X.x) (hd : OnH P) (hp : height P.x w = P.z)
    (hw : height X.x w = X.z) (hs : w.slope < 1) : P.x < X.x := by
  by_contra! h
  unfold height at hp hw
  unfold OnH at hd
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h)]

private theorem right_time (hx : X.z < X.x) (hd : OnH Q) (hq : height Q.x w = Q.z)
    (hw : height X.x w = X.z) (hs : 1 < w.slope) : X.x < Q.x := by
  by_contra! h
  unfold height at hq hw
  unfold OnH at hd
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h)]

theorem leave (hk : 0 < k) (hx : X.z < X.x) (ha : a ≤ 0) (hal : a < l) (hl : l < h)
    (hh : h ≤ 1) : ∃ P V F, Attached k a l h X P X V F := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,hm,hm'⟩ := exists_between hl
    let w := through X m
    let P := Grid.foot w
    have hw : w.slope < 1 := hm'.trans_le hh
    have hp : height P.x w = P.z := Grid.foot_on hw.ne
    have hd : OnH P := rfl
    have ht := left_time hx hd hp (height_through_self X m) hw
    have hs : a < w.slope := hal.trans hm
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨P,_,_,Panel.single ht hs hp (height_through_self X m),?_,
        ⟨w,mem_singleton_self _,hp,height_through_self X m⟩,?_,by simp,?_,?_⟩
      · intro Y hy hn
        simp [hn] at hy
        exact hy.symm ▸ hd
      · intro u hu
        obtain rfl : u = w := mem_singleton.mp hu
        exact ⟨height_through_self X m,hm,hm'⟩
      · intro v hv
        obtain rfl : v = w := mem_singleton.mp hv
        exact ⟨hp.ge,(height_through_self X m).ge⟩
      · intro v hv Y hy hn
        apply hv w (mem_singleton_self _) Y hy hn
        simp [hn] at hy
        subst Y
        assumption
    obtain ⟨C,V,F,hc⟩ := ih hk' hm hw.le
    obtain ⟨hd',u,hu,hu'⟩ := hc.root_left
    have hlt : P.x < C.x := by
      have hh' : height C.x w < height C.x u :=
        signed_earlier (d := .upper) hc.panel.span.time (hc.lines _ hu).2.2
          (by rw [(hc.lines _ hu).1]; exact (height_through_self X m).le)
      by_contra! h
      unfold height at hp hu' hh'
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
    obtain ⟨W,hW⟩ := Blank.make hk' hd hd' hlt
    have hdesc (u) (hu : u ∈ F) : Desc u := (hc.lines u hu).2.2.trans hw
    refine ⟨P,_,_,(hW.panel ha).fork hc.panel (by simp) hdesc hp (height_through_self X m),
      ?_,⟨w,mem_insert_self _ _,hp,height_through_self X m⟩,?_,?_,?_,?_⟩
    · intro Y hy hn
      exact (mem_union.mp hy).elim (hW.onH Y) (fun h => hc.onH Y h hn)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨height_through_self X m,hm,hm'⟩
      rw [empty_union] at hv
      obtain ⟨h₁,h₂,h₃⟩ := hc.lines v hv
      exact ⟨h₁,h₂,h₃.trans hm'⟩
    · rw [empty_union]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hc.cost)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨hp.ge,(height_through_self X m).ge⟩
      rw [empty_union] at hv
      obtain ⟨h₁,h₂⟩ := hc.tips _ hv
      have hs := (hdesc _ hv : v.slope < 1)
      refine ⟨?_,h₂⟩
      unfold height at h₁ ⊢
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hlt.le)]
    · intro v hv Y hy hn
      have hh := hc.hull v (fun z hz Z hZ hn he => hv z
        (mem_insert_of_mem (mem_union_right _ hz)) Z (mem_union_right _ hZ) hn he)
      rcases mem_union.mp hy with hy | hy
      · exact between_H hd hd' (hW.onH _ hy) (hW.span.span _ hy).1 (hW.span.span _ hy).2
          (hv w (mem_insert_self _ _) P (mem_union_left _ hW.span.left)
            (fun he => ht.ne (congrArg Point.x he)) hp)
          (hh C hc.panel.span.left (fun he => hc.panel.span.time.ne (congrArg Point.x he)))
      · exact hh _ hy hn

theorem returnToH (hk : 0 < k) (hx : X.z < X.x) (ha : a ≤ 0) (hl : 1 ≤ l)
    (hh : l < h) : ∃ Q V F, Attached k a l h X X Q V F := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,hm,hm'⟩ := exists_between hh
    let w := through X m
    let Q := Grid.foot w
    have hw : 1 < w.slope := hl.trans_lt hm
    have hq : height Q.x w = Q.z := Grid.foot_on hw.ne'
    have hd : OnH Q := rfl
    have ht := right_time hx hd hq (height_through_self X m) hw
    have hs : a < w.slope := by linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨Q,_,_,Panel.single ht hs (height_through_self X m) hq,?_,
        ⟨w,mem_singleton_self _,height_through_self X m,hq⟩,?_,by simp,?_,?_⟩
      · intro Y hy hn
        simp [hn] at hy
        exact hy.symm ▸ hd
      · intro u hu
        obtain rfl : u = w := mem_singleton.mp hu
        exact ⟨height_through_self X m,hm,hm'⟩
      · intro v hv
        obtain rfl : v = w := mem_singleton.mp hv
        exact ⟨(height_through_self X m).ge,hq.ge⟩
      · intro v hv Y hy hn
        apply hv w (mem_singleton_self _) Y hy hn
        simp [hn] at hy
        subst Y
        assumption
    obtain ⟨C,V,F,hc⟩ := ih hk' hw.le hm'
    obtain ⟨hd',u,hu,hu'⟩ := hc.root_right
    have hlt : C.x < Q.x := by
      have hh' : height C.x w < height C.x u :=
        signed_later (d := .upper) hc.panel.span.time (hc.lines _ hu).2.1
          (by rw [(hc.lines _ hu).1]; exact (height_through_self X m).le)
      by_contra! h
      unfold height at hq hu' hh'
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
    obtain ⟨W,hW⟩ := Blank.make hk' hd' hd hlt
    have hasc (u) (hu : u ∈ F) : ¬Desc u := not_lt.mpr (hw.trans (hc.lines u hu).2.1).le
    refine ⟨Q,_,_,hc.panel.fork (hW.panel ha) hasc (by simp) (height_through_self X m) hq,
      ?_,⟨w,mem_insert_self _ _,height_through_self X m,hq⟩,?_,?_,?_,?_⟩
    · intro Y hy hn
      exact (mem_union.mp hy).elim (fun h => hc.onH Y h hn) (hW.onH Y)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨height_through_self X m,hm,hm'⟩
      rw [union_empty] at hv
      obtain ⟨h₁,h₂,h₃⟩ := hc.lines v hv
      exact ⟨h₁,hm.trans h₂,h₃⟩
    · rw [union_empty]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hc.cost)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨(height_through_self X m).ge,hq.ge⟩
      rw [union_empty] at hv
      obtain ⟨h₁,h₂⟩ := hc.tips _ hv
      have hs : 1 ≤ v.slope := not_lt.mp (hasc _ hv)
      refine ⟨h₁,?_⟩
      unfold height at h₂ ⊢
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlt.le)]
    · intro v hv Y hy hn
      have hh := hc.hull v (fun z hz Z hZ hn he => hv z
        (mem_insert_of_mem (mem_union_left _ hz)) Z (mem_union_left _ hZ) hn he)
      rcases mem_union.mp hy with hy | hy
      · exact hh _ hy hn
      · exact between_H hd' hd (hW.onH _ hy) (hW.span.span _ hy).1 (hW.span.span _ hy).2
          (hh C hc.panel.span.right (fun he => hc.panel.span.time.ne' (congrArg Point.x he)))
          (hv w (mem_insert_self _ _) Q (mem_union_right _ hW.span.right)
            (fun he => ht.ne' (congrArg Point.x he)) hq)

end Attached
end Unbalanced
