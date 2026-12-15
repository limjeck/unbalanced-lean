module

public import Unbalanced.Grid.Parameters

/-!
# Continuity of the affine copies

We work with coordinate functions so that all limits can be taken
inside the rationals. A sufficiently small change preserves the strict
inequalities controlling a whole interval of slopes.
-/

@[expose] public section

namespace Unbalanced

open Filter
open scoped Topology

variable {α : Type*} [TopologicalSpace α] {a : α}

structure Point.Continuous (f : α → Point) (a : α) : Prop where
  x : ContinuousAt (fun t => (f t).x) a
  z : ContinuousAt (fun t => (f t).z) a

structure Wire.Continuous (f : α → Wire) (a : α) : Prop where
  slope : ContinuousAt (fun t => (f t).slope) a
  intercept : ContinuousAt (fun t => (f t).intercept) a

theorem Wire.Continuous.height {f : α → Wire} {x : α → ℚ} (hf : Wire.Continuous f a)
    (hx : ContinuousAt x a) : ContinuousAt (fun t => Unbalanced.height (x t) (f t)) a :=
  (hf.slope.mul hx).add hf.intercept

namespace Grid.Map

structure Varies (f : α → Map) (a : α) : Prop where
  P : ContinuousAt (fun t => (f t).P) a
  R : ContinuousAt (fun t => (f t).R) a
  d : ContinuousAt (fun t => (f t).d) a
  c : ContinuousAt (fun t => (f t).c) a

namespace Varies

variable {f : α → Map} {L L' : ℚ} {m r : α → ℚ} (hf : Varies f a)

include hf

theorem det : ContinuousAt (fun t => (f t).det) a := by
  rcases hf with ⟨_,_,_,_⟩
  unfold Map.det
  fun_prop

theorem time (hm : ContinuousAt m a) : ContinuousAt (fun t => (f t).time (m t)) a := by
  rcases hf with ⟨_,_,_,_⟩
  unfold Map.time
  fun_prop

theorem slope (hm : ContinuousAt m a) (hn : (f a).time (m a) ≠ 0) :
    ContinuousAt (fun t => (f t).slope (m t)) a := by
  apply ContinuousAt.div _ (hf.time hm) hn
  have := hf.P
  unfold rise
  fun_prop

theorem line (hr : ContinuousAt r a) (w : Wire) (hn : (f a).time w.slope ≠ 0) :
    Wire.Continuous (fun t => (f t).line (r t) w) a := by
  refine ⟨hf.slope continuousAt_const hn, ?_⟩
  apply ContinuousAt.div _ (hf.time continuousAt_const) hn
  have := hf.c
  fun_prop

theorem pt (hr : ContinuousAt r a) (Q : Point) (hn : (f a).det ≠ 0) :
    Point.Continuous (fun t => (f t).pt (r t) Q) a := by
  have hd : ContinuousAt (fun t => ((f t).mat (r t) Q).det) a := by
    simpa only [mat_det] using hf.det
  have he : ((f a).mat (r a) Q).det ≠ 0 := by simpa only [mat_det] using hn
  rcases hf with ⟨_,_,_,_⟩
  constructor <;> apply ContinuousAt.div _ hd he <;> dsimp only [mat] <;> fun_prop

theorem good (hl : -1 ≤ L') (h : (f a).Good L L') :
    ∀ᶠ t in 𝓝 a, (f t).Good L L' := by
  filter_upwards [continuousAt_const.eventually_lt hf.det h.pos, hf.R.eventually_lt hf.d h.growth,
    continuousAt_const.eventually_lt (hf.time continuousAt_const) h.base,
    continuousAt_const.eventually_lt (hf.slope continuousAt_const (h.time_pos hl).ne') h.steep]
    with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Varies

theorem const (g : Map) : Varies (fun _ : α => g) a :=
  ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const⟩

end Grid.Map

namespace Grid

theorem grid_varies (a b : ℚ) :
    ContinuousAt (fun ε => (grid a b ε).det) 0 ∧
    ContinuousAt (fun ε => (grid a b ε).X) 0 ∧
    ContinuousAt (fun ε => (grid a b ε).Y) 0 := by
  have hd : ContinuousAt (fun ε => (grid a b ε).det) 0 := by
    dsimp only [Lin2.det, grid]
    fun_prop
  refine ⟨hd, ?_, ?_⟩ <;> apply ContinuousAt.div _ hd (by simp) <;> dsimp only [grid] <;> fun_prop

theorem copy_varies (ω : ℚ) (i : Index) {e : α → ℚ} (he : ContinuousAt e a) (hz : e a = 0) :
    Map.Varies (fun t => copy ω (e t) i) a := by
  obtain ⟨_, hx, hy⟩ := grid_varies i.1 i.2
  have hx' : ContinuousAt (fun t => (grid i.1 i.2 (e t)).X) a :=
    (show ContinuousAt (fun ε => (grid i.1 i.2 ε).X) (e a) from hz.symm ▸ hx).comp he
  have hy' : ContinuousAt (fun t => (grid i.1 i.2 (e t)).Y) a :=
    (show ContinuousAt (fun ε => (grid i.1 i.2 ε).Y) (e a) from hz.symm ▸ hy).comp he
  constructor <;> dsimp only [copy, affine] <;> fun_prop

theorem scale_varies (ω : ℚ) (i : Index) :
    Map.Varies (fun δ => copy ω 0 (scale δ i)) 0 := by
  constructor <;> simp only [copy_scale] <;> fun_prop

end Grid
end Unbalanced
