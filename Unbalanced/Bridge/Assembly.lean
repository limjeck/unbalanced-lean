module

public import Unbalanced.Bridge.Middle

/-!
# The finite assembly lemma

The tests here refer only to the unbent drawing. The old picture ends
at the first anchor, and the final blank begins at the last anchor.
Both are free points for the individual pictures.
-/

@[expose] public section

namespace Unbalanced

open Finset

def Starts (P : Point) (w : Wire) :=
  if Desc w then P.z < height P.x w else height P.x w < P.z

def EndsAt (P : Point) (w : Wire) :=
  if Desc w then height P.x w < P.z else P.z < height P.x w

/-- All the local hypotheses for carrying out one finite attachment. -/
structure Assembly (k : ℕ) (α β L l₁ h₁ l₂ h₂ : ℚ) (D E : Picture)
    (V W : Finset Point) (P Q : Point) (T : Chain) (G H F : Finset Wire) : Prop where
  range : Range α L
  small : β ≤ α
  old : D.Position β L
  blank : E.Position β L
  empty : E.F = ∅
  flat : ∀ X ∈ E.V, OnH X
  left : Attached k (-α) l₁ h₁ P D.B P V G
  right : Attached k (-α) l₂ h₂ Q Q E.A W H
  low : ∀ u ∈ G, Desc u
  high : ∀ u ∈ H, 1 < u.slope
  middle : Middle k P Q G H F T
  below : ∀ X ∈ closedVerts P Q T.inner, X.z < X.x
  prev : D.F ⊆ F
  cover : F ⊆ D.F ∪ G ∪ T.lines ∪ H
  flight : ∀ w ∈ F, Flight α L w
  starts : ∀ w ∈ F, Starts D.A w
  front : ∀ w ∈ F, FrontPass D β P V G w
  rear : ∀ w ∈ F, BackPass Q W H w
  anchors : ∀ X ∈ D.V, OnH X → ∀ u ∈ F, height X.x u = X.z →
    ∀ w ∈ F, height X.x w = X.z → u = w

variable {α β L l₁ h₁ l₂ h₂ : ℚ} {D E : Picture} {e : Motion} {P Q X : Point}
  {F G H : Finset Wire} {S V W old : Finset Point} {T : Chain}
  {w : Wire} {k b c : ℕ}

theorem BackPass.end_test (hr : BackPass Q W H w)
    (hE : E.Position β L) (flat : ∀ P ∈ E.V, OnH P)
    (ht : Attached k (-α) l₂ h₂ Q Q E.A W H) (hi : ∀ u ∈ H, 1 < u.slope)
    (hx : X ∈ E.V) : w ∈ H ∧ X = E.A ∨ EndsAt X w := by
  have hn : E.A ≠ Q := fun he => ht.panel.span.time.ne' (congrArg Point.x he)
  have hz : X.z = X.x := flat X hx
  have ha : E.A.z = E.A.x := hE.start
  have htime := (hE.span.span _ hx).1
  rcases hr with hm | ⟨hp,hs⟩ | ⟨hp,hs⟩
  · rcases htime.eq_or_lt with he | h
    · exact .inl ⟨hm,hE.span.inj hE.span.left hx he |>.symm⟩
    · right
      have hh := hi w hm
      simp only [EndsAt, Desc, not_lt.mpr hh.le, ↓reduceIte]
      exact after_diagonal hh h hz.le ha (ht.tips w hm).2
  · right
    have hh : E.A.z < height E.A.x w := hp.2 _ ht.panel.span.right hn
    simp only [EndsAt, Desc, not_lt.mpr hs.le, ↓reduceIte]
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr htime)]
  · right
    have hh := neg_lt_neg_iff.mp (hp.2 _ ht.panel.span.right hn)
    simp only [EndsAt, hs, ↓reduceIte]
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr htime)]

namespace Assembly

variable (s : Assembly k α β L l₁ h₁ l₂ h₂ D E V W P Q T G H F)

include s

theorem spanL : Stretch (-α) D.A P (D.V ∪ V) :=
  (s.old.span.mono (neg_le_neg s.small)).join s.left.panel.span

theorem spanR : Stretch (-α) Q E.B (W ∪ E.V) :=
  s.right.panel.span.join (s.blank.span.mono (neg_le_neg s.small))

theorem spanM : Stretch (-α) P Q (closedVerts P Q T.inner) :=
  s.middle.fits.stretch s.middle.start s.middle.finish
    fun _ hw => (s.flight _ (s.middle.lines hw)).min s.range

theorem left_below : P.z < P.x := s.below P s.spanM.left
theorem right_below : Q.z < Q.x := s.below Q s.spanM.right

theorem position (ho : old ⊆ D.src) (hs : S ⊆ T.joints) :
    (assembled D E V W P Q T F old S).Position α L := by
  have hleft (X) (hx : X ∈ V) (hd : OnH X) (w) (hw : w ∈ F) (hh : height X.x w = X.z) :
      w ∈ G := by
    rcases s.front w hw with h | ⟨_,d,h⟩
    · exact h
    · have hn : X ≠ P := fun he => s.left_below.ne (he ▸ hd)
      exact ((h.2 X hx hn).ne (congrArg d.sign hh.symm)).elim
  have hright (X) (hx : X ∈ W ∪ E.V) (hd : OnH X) (w) (hw : w ∈ F)
      (hh : height X.x w = X.z) : w ∈ H := by
    have hn : X ≠ Q := fun he => s.right_below.ne (he ▸ hd)
    rcases mem_union.mp hx with hx | hx
    · rcases s.rear w hw with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact h
      · exact ((h.2 X hx hn).ne hh.symm).elim
      · exact ((neg_lt_neg_iff.mp (h.2 X hx hn)).ne hh).elim
    · rcases (s.rear w hw).end_test s.blank s.flat s.right s.high hx with he | he
      · exact he.1
      · unfold EndsAt at he
        split at he
        · exact (he.ne hh).elim
        · exact (he.ne hh.symm).elim
  refine ⟨s.range,(s.spanL.join s.spanM).join s.spanR,s.old.start,s.blank.finish,?_,
    s.flight,?_,?_,?_,?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact s.old.under _ hx
        · by_cases he : X = P
          · exact he.symm ▸ s.left_below.le
          · exact (s.left.onH _ hx he).le
      · exact (s.below _ hx).le
    · rcases mem_union.mp hx with hx | hx
      · by_cases he : X = Q
        · exact he.symm ▸ s.right_below.le
        · exact (s.right.onH _ hx he).le
      · exact s.blank.under _ hx
  · intro w hw
    rcases mem_union.mp (s.cover hw) with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · obtain ⟨X,hx,he⟩ := s.old.contact _ hw
          exact ⟨X,mem_union_left _ (mem_union_left _ (mem_union_left _ hx)),he⟩
        · exact ⟨P,mem_union_left _ (mem_union_right _ s.spanM.left),(s.left.lines _ hw).1⟩
      · obtain ⟨X,hx,he⟩ := s.middle.fits.contact s.middle.start s.middle.finish hw
        exact ⟨X,mem_union_left _ (mem_union_right _ hx),he⟩
    · exact ⟨Q,mem_union_left _ (mem_union_right _ s.spanM.right),(s.right.lines _ hw).1⟩
  · intro X hx hd u hu hh v hv hh'
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact s.anchors X hx hd u hu hh v hv hh'
        · exact s.left.anchor s.left_below hd (hleft X hx hd u hu hh) hh
            (hleft X hx hd v hv hh') hh'
      · exact ((s.below X hx).ne hd).elim
    · exact s.right.anchor s.right_below hd (hright X hx hd u hu hh) hh
        (hright X hx hd v hv hh') hh'
  · intro w hw
    have h₁ := s.starts _ hw
    have h₂ := ((s.rear _ hw).end_test s.blank s.flat s.right s.high s.blank.span.right).resolve_left
      (fun hh => s.blank.span.time.ne' (congrArg Point.x hh.2))
    by_cases hd : Desc w <;> simp only [Starts, EndsAt, Flanks, hd, ↓reduceIte] at h₁ h₂ ⊢ <;>
      exact ⟨h₁,h₂⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (s.old.sources (ho hx))))
    · exact mem_union_left _ (mem_union_right _ (by simp [T.joint_inner (hs hx)]))

theorem flexible (hd : D.Flexible k b) (he : E.Flexible k c) (ho : old ⊆ D.src)
    (hs : S ⊆ T.joints) :
    (assembled D E V W P Q T F old S).Flexible k (b + chords k + 0 + (chords k + c)) := by
  intro e hv
  obtain ⟨A,J,hA⟩ := Unbalanced.front s.old hd (neg_le_neg s.small) s.left s.left_below.ne
    s.prev s.middle.incoming (hv.mono (subset_union_left.trans subset_union_left) (Subset.refl _))
    s.low s.front
  obtain ⟨B,K,hB⟩ := Unbalanced.rear s.blank he (neg_le_neg s.small) s.right s.right_below.ne
    (by rw [s.empty]; exact empty_subset _) s.middle.outgoing (hv.mono subset_union_right (Subset.refl _))
    s.high s.flat s.rear
  exact s.middle.realize hA hB s.spanL s.spanM s.spanR hv ho hs

end Assembly
end Unbalanced
