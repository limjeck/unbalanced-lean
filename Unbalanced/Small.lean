module

public import Unbalanced.Basic

/-!
# Small rational parameters

Uniform choices for bounded slopes and successive small perturbations.
-/

@[expose] public section

namespace Unbalanced

open Filter
open scoped Topology

/-- Sufficiently small positive rational parameters. -/
abbrev smallPos : Filter ℚ := 𝓝[>] (0:ℚ)

theorem eventually_pos : ∀ᶠ x in smallPos, 0 < x := self_mem_nhdsWithin

theorem eventually_small {P : ℚ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℚ), P x) :
    ∀ᶠ x in smallPos, P x := h.filter_mono nhdsWithin_le_nhds

theorem eventually_abs {P : ℚ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℚ), P x) :
    ∀ᶠ η in smallPos, ∀ x : ℚ, |x| ≤ η → P x := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_small (gt_mem_nhds hu),
    eventually_small (gt_mem_nhds (neg_pos.mpr hl))] with η (h₁ : η < u) (h₂ : η < -l) x hx
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  apply hsub
  exact ⟨by linarith, hx₂.trans_lt h₁⟩

theorem eventually_box {P : ℚ → ℚ → Prop}
    (h : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), P t.1 t.2) :
    ∀ᶠ η in smallPos, ∀ x y : ℚ, |x| ≤ η → |y| ≤ η → P x y := by
  rw [nhds_prod_eq] at h
  obtain ⟨A, ha, B, hb, hab⟩ := eventually_prod_iff.mp h
  filter_upwards [eventually_abs ha, eventually_abs hb] with η ha' hb' x y hx hy
  exact hab (ha' x hx) (hb' y hy)

/-- A joint neighbourhood suffices when ε must be chosen after λ. -/
theorem eventually_two {P : ℚ × ℚ → Prop}
    (h : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), P t) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, P (r, ε) := by
  rw [nhds_prod_eq] at h
  exact eventually_curry_iff.mp (h.filter_mono
    (curry_le_prod.trans (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)))

end Unbalanced
