module

public import Unbalanced.Step.Recursion

/-!
# Unbounded upper blocks

An ideal tip fixes all the slopes incident with it. At each split
choose a short bounded child with slopes in part of the given open
interval, leaving a smaller interval for the unbounded child. All
finite vertices can be confined to a prescribed time interval.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {n : ℕ} {l h s x : ℚ} {P Q : Point} {T : Tree} {d : Bend} {A B : Tip} {w : Wire}

theorem Dyadic.finite_hit (ht : Dyadic d n A B T) (hw : w ∈ T.lines) :
    ∃ Y, (A = .pt Y ∨ B = .pt Y ∨ Y ∈ T.inner) ∧ height Y.x w = Y.z := by
  induction ht with
  | @leaf A B u hf room ha hb =>
    obtain rfl : w = u := mem_singleton.mp hw
    obtain ⟨Y,hY|hY⟩ := hf
    · exact ⟨Y,.inl hY,by rw [hY] at ha; exact ha⟩
    · exact ⟨Y,.inr (.inl hY),by rw [hY] at hb; exact hb⟩
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    simp only [Tree.fork,mem_insert,mem_union] at hw ⊢
    rcases hw with rfl | hw | hw
    · obtain ⟨Y,hY|hY⟩ := hf
      · exact ⟨Y,.inl hY,by rw [hY] at ha; exact ha⟩
      · exact ⟨Y,.inr (.inl hY),by rw [hY] at hb; exact hb⟩
    · obtain ⟨Y,hY,he⟩ := ihl hw
      exact ⟨Y,by rcases hY with h | h | h <;> simp_all only [Tip.pt.injEq] <;> grind,he⟩
    · obtain ⟨Y,hY,he⟩ := ihr hw
      exact ⟨Y,by rcases hY with h | h | h <;> simp_all only [Tip.pt.injEq] <;> grind,he⟩

namespace Closing

/-- A slope that can be used as the root of a finite upper block. -/
theorem prescribed (hn : 0 < n) (hl : l < h) :
    ∃ m : ℚ, ∀ P Q : Point, P.x < Q.x → secant P Q = m →
      ∃ T, Dyadic .upper n (.pt P) (.pt Q) T ∧ ∀ w ∈ T.lines, l < w.slope ∧ w.slope < h := by
  let f (i : ℕ) := -slot (-h) (-l) (chords n) i
  have hp : Plan .upper (fun _ => True) (fun i _ => f i) 0 (0+chords n) :=
    Plan.slopes fun _ _ _ hij _ => neg_lt_neg (slot_strict (neg_lt_neg hl) hij)
  refine ⟨f (mid 0 n),?_⟩
  intro P Q ht he
  obtain ⟨T,ht⟩ := hp.build hn trivial trivial ht he
  obtain ⟨idx,_,hi⟩ := ht.tags
  refine ⟨T,ht.shape,?_⟩
  intro w hw
  obtain ⟨_,hi,Y,_,he⟩ := hi w hw
  have := slot_mem (neg_lt_neg hl) (show idx w < chords n by omega)
  rw [he,slope_through]
  unfold f
  constructor <;> linarith

theorem unbounded_left (hn : 0 < n) (hl : l < h) (hs : h ≤ s) (hx : x < Q.x) :
    ∃ T, Dyadic .upper n (.left s) (.pt Q) T ∧
      (∀ Y ∈ T.inner, x < Y.x) ∧ ∀ w ∈ T.lines, w.slope = s ∨ l < w.slope ∧ w.slope < h := by
  induction n generalizing l Q with
  | zero => omega
  | succ n ih =>
    let u := through Q s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Tree.leaf u,.leaf ⟨Q,.inr rfl⟩ ⟨x,trivial,hx⟩ rfl (by simp [u]),by simp [Tree.leaf],?_⟩
      simp [Tree.leaf,u]
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    obtain ⟨m,hm⟩ := prescribed hn hb
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    let C : Point := ⟨y,height y (through Q m)⟩
    have hc : secant C Q = m := secant_eq (show C.x ≠ Q.x from hy'.ne)
      (w := through Q m) rfl (by simp)
    obtain ⟨R,hr,hR⟩ := hm C Q hy' hc
    obtain ⟨L,hl,hxL,hL⟩ := ih hn hb' (show x < C.x from hy)
    have ho (v) (hv : v ∈ L.lines) (w) (hw : w ∈ R.lines) : w.slope < v.slope := by
      rcases hL _ hv with he | he <;> linarith [hR _ hw]
    refine ⟨Tree.fork C u L R,.fork ⟨Q,.inr rfl⟩ rfl (by simp [u]) hl hr ho,?_,?_⟩
    · intro Y hY
      simp only [Tree.fork,mem_insert,mem_union] at hY
      rcases hY with rfl | hY | hY
      · exact hy
      · exact hxL _ hY
      · exact hy.trans (Tip.before_pt.mp (hr.inner_inside _ hY).1)
    · intro w hw
      simp only [Tree.fork,mem_insert,mem_union] at hw
      rcases hw with rfl | hw | hw
      · exact .inl rfl
      · exact (hL _ hw).imp_right fun hh => ⟨hb.trans hh.1,hh.2⟩
      · exact .inr ⟨(hR _ hw).1,(hR _ hw).2.trans hb'⟩

theorem unbounded_right (hn : 0 < n) (hl : l < h) (hs : s ≤ l) (hx : P.x < x) :
    ∃ T, Dyadic .upper n (.pt P) (.right s) T ∧
      (∀ Y ∈ T.inner, Y.x < x) ∧ ∀ w ∈ T.lines, w.slope = s ∨ l < w.slope ∧ w.slope < h := by
  induction n generalizing h P with
  | zero => omega
  | succ n ih =>
    let u := through P s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Tree.leaf u,.leaf ⟨P,.inl rfl⟩ ⟨x,hx,trivial⟩ (by simp [u]) rfl,by simp [Tree.leaf],?_⟩
      simp [Tree.leaf,u]
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    obtain ⟨m,hm⟩ := prescribed hn hb'
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    let C : Point := ⟨y,height y (through P m)⟩
    have hc : secant P C = m := secant_eq (show P.x ≠ C.x from hy.ne)
      (w := through P m) (by simp) rfl
    obtain ⟨L,hl,hL⟩ := hm P C hy hc
    obtain ⟨R,hr,hxR,hR⟩ := ih hn hb (show C.x < x from hy')
    have ho (v) (hv : v ∈ L.lines) (w) (hw : w ∈ R.lines) : w.slope < v.slope := by
      rcases hR _ hw with he | he <;> linarith [hL _ hv]
    refine ⟨Tree.fork C u L R,.fork ⟨P,.inl rfl⟩ (by simp [u]) rfl hl hr ho,?_,?_⟩
    · intro Y hY
      simp only [Tree.fork,mem_insert,mem_union] at hY
      rcases hY with rfl | hY | hY
      · exact hy'
      · exact (Tip.after_pt.mp (hl.inner_inside _ hY).2).trans hy'
      · exact hxR _ hY
    · intro w hw
      simp only [Tree.fork,mem_insert,mem_union] at hw
      rcases hw with rfl | hw | hw
      · exact .inl rfl
      · exact .inr ⟨hb.trans (hL _ hw).1,(hL _ hw).2⟩
      · exact (hR _ hw).imp_right fun hh => ⟨hh.1,hh.2.trans hb'⟩

end Closing
end Unbalanced
