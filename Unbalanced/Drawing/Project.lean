module

public import Unbalanced.Drawing.Stability

/-!
# Separating slopes by a projectivity

Divide both coordinates by 1 + ξ(z − x). This fixes the diagonal and
preserves the incidence relation. A parallel pair of distinct fixed
wires separates for every sufficiently small nonzero ξ.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter
open scoped Topology

def project (ξ : ℚ) : Motion :=
  ⟨fun P => ⟨P.x / (1 + ξ * (P.z-P.x)), P.z / (1 + ξ * (P.z-P.x))⟩,
   fun w => ⟨(w.slope + ξ * w.intercept) / (1 + ξ * w.intercept),
     w.intercept / (1 + ξ * w.intercept)⟩⟩

namespace project

variable {ξ : ℚ} {P : Point} {u w : Wire}

@[simp] theorem zero : project 0 = Motion.id := by
  simp [project, Motion.id]

theorem fixed (h : OnH P) (ξ : ℚ) : (project ξ).p P = P := by
  simp [project, show P.z - P.x = 0 from sub_eq_zero.mpr h]

theorem hit (hp : 1 + ξ * (P.z - P.x) ≠ 0) (hw : 1 + ξ * w.intercept ≠ 0)
    (h : height P.x w = P.z) :
    height ((project ξ).p P).x ((project ξ).w w) = ((project ξ).p P).z := by
  unfold height at h
  dsimp only [project, height]
  generalize ha : 1 + ξ * (P.z - P.x) = A at *
  generalize hb : 1 + ξ * w.intercept = B at *
  field_simp
  rw [← ha, ← hb]
  linarith

theorem parallel (hu : 1 + ξ * u.intercept ≠ 0) (hw : 1 + ξ * w.intercept ≠ 0)
    (hξ : ξ ≠ 0) (hs : u.slope = w.slope) (hn : u.slope ≠ 1)
    (h : ((project ξ).w u).slope = ((project ξ).w w).slope) : u = w := by
  refine Wire.ext hs ?_
  have he := (div_eq_div_iff hu hw).mp h
  rw [← hs] at he
  apply sub_eq_zero.mp
  have hz : ξ * (1 - u.slope) * (u.intercept - w.intercept) = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hξ (sub_ne_zero.mpr hn.symm))

theorem varies (V : Finset Point) (F : Finset Wire) : Motion.Varies project V F := by
  constructor <;> intro X _ <;> constructor <;> dsimp only [project] <;> fun_prop (disch := simp)

theorem regular (V : Finset Point) (F : Finset Wire) :
    ∀ᶠ ξ in smallPos, (∀ P ∈ V, 1 + ξ * (P.z - P.x) ≠ 0) ∧
      (∀ w ∈ F, 1 + ξ * w.intercept ≠ 0) := by
  apply eventually_small
  rw [eventually_and]
  constructor <;> refine (eventually_all_finset _).mpr fun X _ => ?_ <;>
    apply ContinuousAt.eventually_ne <;> first | fun_prop | simp

end project

namespace Picture

/-- After a small projectivity all the fixed wires have distinct slopes.
Only the descending ones will be used to form the next array. -/
theorem Position.separate {D : Picture} {α L : ℚ} (h : D.Position α L) :
    ∃ e, D.Change e ∧ (D.map e).Position α L ∧ Set.InjOn Wire.slope ↑(D.map e).F := by
  have hi : ∀ᶠ ξ in smallPos, (project ξ).Incidences D.V D.F := by
    filter_upwards [project.regular D.V D.F] with ξ hξ P hp w hw
    exact project.hit (hξ.1 P hp) (hξ.2 w hw)
  have he := h.stable (project.varies D.V D.F) (by rw [project.zero]; exact D.change_id)
    (β := α) (M := L) (by simpa) hi (Eventually.of_forall fun ξ P _ hp => by
      rw [project.fixed hp]; exact hp)
  obtain ⟨ξ, ⟨hc, hp⟩, hξ, _, hw⟩ := (he.and (eventually_pos.and (project.regular D.V D.F))).exists
  refine ⟨project ξ,hc,hp,?_⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy u.slope v.slope with hs | hs | hs
  · exact ((hc.keeps.slope u hu v hv hs).ne he).elim
  · exact congrArg (project ξ).w (project.parallel (hw u hu) (hw v hv) hξ.ne' hs
      ((h.flight _ hu).transverse h.range) he)
  · exact ((hc.keeps.slope v hv u hu hs).ne he.symm).elim

end Picture
end Unbalanced
