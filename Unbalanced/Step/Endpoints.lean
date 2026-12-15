module

public import Unbalanced.Drawing.Descent

/-!
# Extending a concave list of sites

The endpoints can be chosen at prescribed times just outside the list.
The right endpoint may also be taken far along the ascent. A small slope
margin is enough for the new supporting lines.
-/

@[expose] public section

namespace Unbalanced

open Finset

namespace Supported

variable {l h m n : ℚ} {P Q : Point} {V : Finset Point}

theorem left (hv : Supported l h V) (hp : P ∈ V) (hmin : ∀ X ∈ V, P.x ≤ X.x)
    (ht : Q.x < P.x) (hh : h < m) (hm : m < n) (he : height Q.x (through P m) = Q.z) :
    Supported l n (insert Q V) := by
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨s,hs,hn⟩ := exists_between hm
    obtain ⟨v,hv',hv'',hP⟩ := hv _ hp
    refine ⟨s,hv'.trans (hv''.trans (hh.trans hs)),hn,?_⟩
    intro Y hy hne
    have hy' := (mem_insert.mp hy).resolve_left hne
    have h₁ : Y.z ≤ height Y.x (through P v) := by
      by_cases hh : Y = P
      · simp [hh]
      exact (hP Y hy' hh).le
    have h₂ : height P.x (through P v) < height P.x (through X s) := by
      rw [height_through_self, ← height_through_self P m]
      exact signed_later (d := .upper) ht hs (by rw [he,height_through_self])
    apply h₁.trans_lt
    rw [height_through,height_through] at h₂ ⊢
    linarith [mul_nonneg (sub_nonneg.mpr (hv''.trans (hh.trans hs)).le)
      (sub_nonneg.mpr (hmin Y hy'))]
  · obtain ⟨s,hl,hs,hX⟩ := hv _ hx
    refine ⟨s,hl,hs.trans (hh.trans hm),?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · have h₀ : P.z ≤ height P.x (through X s) := by
        by_cases hp' : P = X
        · simp [hp']
        exact (hX _ hp hp').le
      rw [← he]
      exact signed_earlier (d := .upper) ht (hs.trans hh) (by rw [height_through_self]; exact h₀)
    · exact hX Y hy hn

theorem right (hv : Supported l h V) (hp : P ∈ V) (hmax : ∀ X ∈ V, X.x ≤ P.x)
    (ht : P.x < Q.x) (hl : m < l) (hm : n < m) (he : height Q.x (through P m) = Q.z) :
    Supported n h (insert Q V) := by
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨s,hn,hs⟩ := exists_between hm
    obtain ⟨v,hv',hv'',hP⟩ := hv _ hp
    refine ⟨s,hn,hs.trans (hl.trans (hv'.trans hv'')),?_⟩
    intro Y hy hne
    have hy' := (mem_insert.mp hy).resolve_left hne
    have h₁ : Y.z ≤ height Y.x (through P v) := by
      by_cases hh : Y = P
      · simp [hh]
      exact (hP Y hy' hh).le
    have h₂ : height P.x (through P v) < height P.x (through X s) := by
      rw [height_through_self, ← height_through_self P m]
      exact signed_earlier (d := .upper) ht hs (by rw [he,height_through_self])
    apply h₁.trans_lt
    rw [height_through,height_through] at h₂ ⊢
    linarith [mul_nonneg (sub_nonneg.mpr (hs.trans (hl.trans hv')).le)
      (sub_nonneg.mpr (hmax Y hy'))]
  · obtain ⟨s,hs,hh,hX⟩ := hv _ hx
    refine ⟨s,hm.trans (hl.trans hs),hh,?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · have h₀ : P.z ≤ height P.x (through X s) := by
        by_cases hp' : P = X
        · simp [hp']
        exact (hX _ hp hp').le
      rw [← he]
      exact signed_later (d := .upper) ht (hl.trans hs) (by rw [height_through_self]; exact h₀)
    · exact hX Y hy hn

end Supported

namespace Step

variable {x m t y : ℚ} {V : Finset Point}

/-- Both endpoints together with the site and slope conditions for
interpolation. The right endpoint has time y. -/
structure EndsAt (x m t y : ℚ) (V : Finset Point) (A B : Point) : Prop where
  start : A.x = x - t/50
  close : |A.z| < t
  finish : B.x = y
  time : A.x < B.x
  shape : ConcaveSites (m-2*t) (m+2*t) (insert A (insert B V))
  inside : ∀ X ∈ V, A.x < X.x ∧ X.x < B.x

theorem Sites.endpoints (h : Sites x m t V) (ht : 0 < t) (ht' : t ≤ 1) (hm : |m| ≤ 3)
    (hy : x + t/50 ≤ y) : ∃ A B, EndsAt x m t y V A B := by
  have left (P) (hp : P ∈ V) : x - t/50 < P.x := by linarith [abs_lt.mp (h.near _ hp).1]
  have right (P) (hp : P ∈ V) : P.x < y := by linarith [abs_lt.mp (h.near _ hp).1]
  rcases V.eq_empty_or_nonempty with hv | hv
  · subst V
    let A : Point := ⟨x - t/50,0⟩
    let B : Point := ⟨y,height y (through A m)⟩
    have hab : A.x < B.x := by change x - t/50 < y; linarith
    refine ⟨A,B,rfl,by simpa [A] using ht,rfl,hab,Supported.concave ?_,by simp⟩
    intro X hx
    simp only [mem_insert, notMem_empty, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨m+t,by linarith,by linarith,?_⟩
      intro Y hy hn
      simp only [mem_insert, notMem_empty, or_false] at hy
      obtain rfl := hy.resolve_left hn
      exact signed_later (d := .upper) (u := through A m) (v := through A (m+t)) hab
        (by simp; linarith) (by simp)
    · refine ⟨m-t,by linarith,by linarith,?_⟩
      intro Y hy hn
      simp only [mem_insert, notMem_empty, or_false] at hy
      obtain rfl := hy.resolve_right hn
      have he : height B.x (through A m) = B.z := rfl
      rw [← height_through_self A m]
      exact signed_earlier (d := .upper) (u := through B (m-t)) (v := through A m) hab (by simp; linarith)
        (by rw [height_through_self, he])
  obtain ⟨P,hp,hmin⟩ := V.exists_min_image Point.x hv
  obtain ⟨Q,hq,hmax⟩ := V.exists_max_image Point.x hv
  let A : Point := ⟨x - t/50,height (x - t/50) (through P (m+3*t/2))⟩
  let B : Point := ⟨y,height y (through Q (m-3*t/2))⟩
  have hs : Supported (m-2*t) (m+t) (insert B V) :=
    (h.shape.supported (by linarith)).right hq hmax (right Q hq) (m := m-3*t/2)
      (by linarith) (by linarith) rfl
  have hs' : Supported (m-2*t) (m+2*t) (insert A (insert B V)) := by
    refine hs.left (P := P) (mem_insert_of_mem hp) ?_ (left P hp) (m := m+3*t/2)
      (by linarith) (by linarith) rfl
    intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (right P hp).le
    · exact hmin X hx
  refine ⟨A,B,rfl,?_,rfl,(left P hp).trans (right P hp),hs'.concave,
    fun X hx => ⟨left X hx,right X hx⟩⟩
  have hd : |x - t/50 - P.x| < t/20 := by
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp (h.near _ hp).1]
  have hb : |m+3*t/2| ≤ 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hm]
  dsimp only [A]
  rw [height_through]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (x - t/50 - P.x)),(h.near _ hp).2]

end Step
end Unbalanced
