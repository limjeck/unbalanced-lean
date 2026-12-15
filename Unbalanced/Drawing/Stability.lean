module

public import Unbalanced.Drawing.Position
public import Unbalanced.Grid.Continuity

/-!
# Stability under small perturbations

Incidences are the only closed conditions to check when perturbing
a motion. The other comparisons are strict on finite sets.
-/

@[expose] public section

namespace Unbalanced

open Filter Finset
open scoped Topology

namespace Motion

def id : Motion := ⟨fun P => P, fun w => w⟩

theorem id_keeps (V : Finset Point) (F : Finset Wire) : id.Keeps V F :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

structure Varies (f : ℚ → Motion) (V : Finset Point) (F : Finset Wire) : Prop where
  pt : ∀ P ∈ V, Point.Continuous (fun t => (f t).p P) 0
  line : ∀ w ∈ F, Wire.Continuous (fun t => (f t).w w) 0

def Incidences (e : Motion) (V : Finset Point) (F : Finset Wire) : Prop :=
  ∀ P ∈ V, ∀ w ∈ F, height P.x w = P.z → height (e.p P).x (e.w w) = (e.p P).z

variable {V : Finset Point} {F : Finset Wire} {f : ℚ → Motion}

theorem Varies.keeps (h : Varies f V F) (h₀ : (f 0).Keeps V F)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences V F) :
    ∀ᶠ t in smallPos, (f t).Keeps V F := by
  have ht : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ V, ∀ Q ∈ V,
      P.x < Q.x → ((f t).p P).x < ((f t).p Q).x := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
    by_cases he : P.x < Q.x
    · exact ((h.pt P hp).x.eventually_lt (h.pt Q hq).x (h₀.time P hp Q hq he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hs : ∀ᶠ t in 𝓝 (0:ℚ), ∀ u ∈ F, ∀ v ∈ F,
      u.slope < v.slope → ((f t).w u).slope < ((f t).w v).slope := by
    refine (eventually_all_finset _).mpr fun u hu => (eventually_all_finset _).mpr fun v hv => ?_
    by_cases he : u.slope < v.slope
    · exact ((h.line u hu).slope.eventually_lt (h.line v hv).slope
        (h₀.slope u hu v hv he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hd : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ V, ∀ w ∈ F, ∀ d : Bend,
      d.sign P.z < d.sign (height P.x w) →
      d.sign ((f t).p P).z < d.sign (height ((f t).p P).x ((f t).w w)) := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun w hw => ?_
    have h' (d : Bend) : ∀ᶠ t in 𝓝 (0:ℚ), d.sign P.z < d.sign (height P.x w) →
        d.sign ((f t).p P).z < d.sign (height ((f t).p P).x ((f t).w w)) := by
      by_cases he : d.sign P.z < d.sign (height P.x w)
      · have hz := (h.pt P hp).z
        have hh := (h.line w hw).height (h.pt P hp).x
        have h₁ := h₀.side P hp w hw d he
        cases d
        · exact (hz.eventually_lt hh h₁).mono fun _ h _ => h
        · exact (hz.neg.eventually_lt hh.neg h₁).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (he h).elim
    filter_upwards [h' .upper,h' .lower] with t hu hl d
    cases d
    · exact hu
    · exact hl
  filter_upwards [eventually_small ht, eventually_small hs, hi, eventually_small hd] with t ht hs hi hd
  exact ⟨ht,hs,hi,hd⟩

end Motion

namespace Picture

variable {D : Picture} {α β L M : ℚ} {f : ℚ → Motion}

theorem change_id (D : Picture) : D.Change Motion.id :=
  ⟨Motion.id_keeps _ _, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

@[simp] theorem map_id (D : Picture) : D.map Motion.id = D := by
  simp [map, Motion.id]

theorem Position.stable (h : D.Position α L) (hv : Motion.Varies f D.V D.F)
    (he : D.Change (f 0)) (h₀ : (D.map (f 0)).Position β M)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences D.V D.F)
    (hh : ∀ᶠ t in smallPos, ∀ P ∈ D.V, OnH P → OnH ((f t).p P)) :
    ∀ᶠ t in smallPos, D.Change (f t) ∧ (D.map (f t)).Position β M := by
  have hu : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ D.V, ¬OnH P → ((f t).p P).z < ((f t).p P).x := by
    refine (eventually_all_finset _).mpr fun P hp => ?_
    by_cases hd : OnH P
    · exact Eventually.of_forall fun _ hn => (hn hd).elim
    have hl := (h₀.under _ (mem_image_of_mem _ hp)).lt_of_ne ((he.onH P hp).not.mpr hd)
    exact ((hv.pt P hp).z.eventually_lt (hv.pt P hp).x hl).mono fun _ h _ => h
  have hs : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ D.V, ∀ Q ∈ D.V,
      P.x < Q.x → -β < secant ((f t).p P) ((f t).p Q) := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
    by_cases ht : P.x < Q.x
    · have ht' := he.keeps.time P hp Q hq ht
      have hP := hv.pt _ hp
      have hQ := hv.pt _ hq
      have hc : ContinuousAt (fun t => secant ((f t).p P) ((f t).p Q)) 0 :=
        (hQ.z.sub hP.z).div (hQ.x.sub hP.x) (sub_ne_zero.mpr ht'.ne')
      exact (continuousAt_const.eventually_lt hc (h₀.span.rise _ (mem_image_of_mem _ hp)
        _ (mem_image_of_mem _ hq) ht')).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have hf : ∀ᶠ t in 𝓝 (0:ℚ), ∀ w ∈ D.F, (Desc ((f t).w w) ↔ Desc w) ∧
      Flight β M ((f t).w w) := by
    refine (eventually_all_finset _).mpr fun w hw => ?_
    have hl := h₀.flight _ (mem_image_of_mem _ hw)
    have hc := (hv.line w hw).slope
    by_cases hd : Desc w
    · filter_upwards [hc.abs.eventually_lt continuousAt_const
        (hl.low h₀.range.steep ((he.type _ hw).mpr hd))] with t ht
      exact ⟨iff_of_true ((le_abs_self _).trans_lt
        (ht.trans (by linarith [h₀.range.small] : β < 1))) hd, .inl ht⟩
    · filter_upwards [continuousAt_const.eventually_lt hc
        (hl.high h₀.range.small ((he.type _ hw).not.mpr hd))] with t ht
      exact ⟨iff_of_false (not_lt.mpr ((by linarith [h₀.range.steep] : 1 ≤ M).trans ht.le)) hd,
        .inr ht⟩
  filter_upwards [hv.keeps he.keeps hi, hh, eventually_small hu, eventually_small hs,
    eventually_small hf] with t hk hh hu hs hf
  have hd : D.Change (f t) := ⟨hk, fun P hp =>
    ⟨fun hh => by_contra fun hn => (hu P hp hn).ne hh, hh P hp⟩, fun w hw => (hf w hw).1⟩
  refine ⟨hd,h.transport h₀.range hd ?_ hs fun w hw => (hf w hw).2⟩
  intro P hp
  by_cases hn : OnH P
  · exact (hh P hp hn).le
  · exact (hu P hp hn).le

end Picture
end Unbalanced
