module

public import Unbalanced.Drawing.Copy

/-!
# Resetting the anchors of each affine copy

An anchor moves to the intersection of its own transformed line with
H. A free vertex on H keeps its new time. All other vertices retain
both coordinates of the affine image.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter
open scoped Topology

namespace Picture

def Anchored (D : Picture) (P : Point) := ∃ w ∈ D.F, height P.x w = P.z

noncomputable def anchor (D : Picture) (P : Point) : Wire := by
  classical
  exact if h : D.Anchored P then h.choose else ⟨0,0⟩

theorem anchor_spec {D : Picture} {P : Point} (h : D.Anchored P) :
    D.anchor P ∈ D.F ∧ height P.x (D.anchor P) = P.z := by
  unfold anchor
  rw [dite_eq_left h]
  exact h.choose_spec

theorem Position.anchor_eq {D : Picture} {P : Point} {w : Wire} {α L : ℚ}
    (h : D.Position α L) (hp : P ∈ D.V) (hd : OnH P) (hw : w ∈ D.F)
    (hh : height P.x w = P.z) : D.anchor P = w := by
  have ha := anchor_spec (D := D) (P := P) ⟨w,hw,hh⟩
  exact h.anchor P hp hd _ ha.1 ha.2 w hw hh

noncomputable def reset (D : Picture) (e : Motion) : Motion := by
  classical
  exact ⟨fun P => if P ∈ D.V ∧ OnH P then
      if D.Anchored P then Grid.foot (e.w (D.anchor P)) else diag (e.p P).x
    else e.p P, e.w⟩

@[simp] theorem reset_wire (D : Picture) (e : Motion) : (D.reset e).w = e.w := rfl

variable {D : Picture} {α β L M : ℚ} {f : ℚ → Motion} {e : Motion}

theorem reset_on (e : Motion) (P : Point) (hp : P ∈ D.V) (hh : OnH P) :
    OnH ((D.reset e).p P) := by
  simp only [reset, hp, hh, and_self, ↓reduceIte]
  split <;> rfl

theorem Position.reset_hits (h : D.Position α L) (hi : e.Incidences D.V D.F)
    (hn : ∀ w ∈ D.F, (e.w w).slope ≠ 1) : (D.reset e).Incidences D.V D.F := by
  intro P hp w hw hh
  by_cases hd : OnH P
  · have ha : D.Anchored P := ⟨w,hw,hh⟩
    simp only [reset, hp, hd, and_self, ha, ↓reduceIte, h.anchor_eq hp hd hw hh]
    exact Grid.foot_on (hn w hw)
  · simpa only [reset, hd, and_false, ↓reduceIte] using hi P hp w hw hh

theorem reset_eq (he : D.Change e) (h : (D.map e).Position β M) : D.reset e = e := by
  suffices hh : (D.reset e).p = e.p by
    exact congrArg (fun p => Motion.mk p e.w) hh
  funext P
  by_cases hc : P ∈ D.V ∧ OnH P
  · have hp := (he.onH _ hc.1).mpr hc.2
    simp only [reset, hc.1, hc.2, and_self, ↓reduceIte]
    split
    next ha =>
      obtain ⟨hw,hh⟩ := anchor_spec ha
      exact Grid.foot_eq ((h.flight _ (mem_image_of_mem _ hw)).transverse h.range) hp
        (he.keeps.hit _ hc.1 _ hw hh)
    next => apply Point.ext; exact rfl; exact hp.symm
  · simp [reset, hc]

theorem reset_varies (hv : Motion.Varies f D.V D.F)
    (h : (D.map (f 0)).Position β M) :
    Motion.Varies (fun t => D.reset (f t)) D.V D.F := by
  refine ⟨?_, hv.line⟩
  intro P hp
  have hP := hv.pt _ hp
  by_cases hd : OnH P
  · by_cases ha : D.Anchored P
    · have hw := (anchor_spec ha).1
      have hh := hv.line _ hw
      have hn := (h.flight _ (mem_image_of_mem _ hw)).transverse h.range
      have ht := hh.intercept.div (continuousAt_const.sub hh.slope) (sub_ne_zero.mpr hn.symm)
      simp only [reset, hp, hd, and_self, ha, ↓reduceIte]
      exact ⟨ht,ht⟩
    · simp only [reset, hp, hd, and_self, ha, ↓reduceIte]
      exact ⟨hP.x,hP.x⟩
  · simp only [reset, hd, and_false, ↓reduceIte]
    exact hP

theorem Position.stable_reset (h : D.Position α L) (hv : Motion.Varies f D.V D.F)
    (he : D.Change (f 0)) (h₀ : (D.map (f 0)).Position β M)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences D.V D.F) :
    ∀ᶠ t in smallPos, D.Change (D.reset (f t)) ∧ (D.map (D.reset (f t))).Position β M := by
  have hn : ∀ᶠ t in smallPos, ∀ w ∈ D.F, ((f t).w w).slope ≠ 1 := by
    refine (eventually_all_finset _).mpr fun w hw => eventually_small ?_
    exact (hv.line w hw).slope.eventually_ne
      ((h₀.flight _ (mem_image_of_mem _ hw)).transverse h₀.range)
  have heq := reset_eq he h₀
  apply h.stable (reset_varies hv h₀) (by rwa [heq]) (β := β) (M := M) (by rwa [heq])
  · filter_upwards [hi,hn] with t hi hn
    exact h.reset_hits hi hn
  · exact Eventually.of_forall fun _ => reset_on _

end Picture

namespace Grid.Packed

variable {q : ℕ} {ω τ β η L L' : ℚ} {hω : 0 < ω} {A B : Finset ℚ}
  {D : Picture} {i : Index} {r : ℚ}

noncomputable def resetCopy (D : Picture) (ω r ε : ℚ) (i : Index) :=
  D.reset ((copy ω ε i).motion r)

variable (hp : Packed q hω τ β L L' η A B) (h : D.Position η L') (hl : Range β L)

include hp h

theorem varies (hi : i ∈ A ×ˢ B) (r : ℚ) :
    Motion.Varies (fun ε => (copy ω ε i).motion r) D.V D.F := by
  have hc := copy_varies ω i continuousAt_id rfl
  have hg := hp.sep.good i hi
  refine ⟨fun P _ => hc.pt continuousAt_const P hg.pos.ne', ?_⟩
  exact fun w hw => hc.line continuousAt_const w
    (hg.time_pos (by linarith [(h.flight w hw).min h.range, h.range.small])).ne'

include hl

theorem base (hi : i ∈ A ×ˢ B) (hr : 0 < r) :
    D.Change ((copy ω 0 i).motion r) ∧ (D.map ((copy ω 0 i).motion r)).Position β L :=
  (hp.sep.good _ hi).base_change h hl hr (by rw [copy_zero]) (hp.bounds.low i hi)

theorem position (hi : i ∈ A ×ˢ B) (hr : 0 < r) :
    ∀ᶠ ε in smallPos, D.Change (resetCopy D ω r ε i) ∧
      (D.map (resetCopy D ω r ε i)).Position β L := by
  obtain ⟨he,h₀⟩ := hp.base h hl hi hr
  apply h.stable_reset (hp.varies h hi r) he h₀
  filter_upwards [eventually_small ((copy_varies ω i continuousAt_id rfl).good
    (by linarith [h.range.steep]) (hp.sep.good _ hi))] with ε hg
  exact (hg.keeps h hr).hit

theorem room :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos,
      Room (A ×ˢ B) D.V ω τ (fun i => (resetCopy D ω r ε i).p) := by
  apply hp.sep.room D.V (fun r ε i => (resetCopy D ω r ε i).p)
  · intro r hr i hi
    exact (Picture.reset_varies (hp.varies h hi r) (hp.base h hl hi hr).2).pt
  · intro r hr i hi P _
    obtain ⟨he,h₀⟩ := hp.base h hl hi hr
    rw [resetCopy, Picture.reset_eq he h₀]
    rfl

end Grid.Packed
end Unbalanced
