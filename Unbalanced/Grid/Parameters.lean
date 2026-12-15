module

public import Unbalanced.Grid.Concurrence

/-!
# Choosing the grid parameters

Widely spaced negative integers for the rows and consecutive positive
integers for the columns separate both linear forms without any
genericity assumption.
-/

@[expose] public section

namespace Unbalanced.Grid

open Finset Filter
open scoped Topology

abbrev Index := ℚ × ℚ

def sum (i : Index) := i.1 + i.2
def shear (i : Index) := i.1 + i.2/2
def drift (ω : ℚ) (i : Index) := i.1/ω - i.2/6

def scale (δ : ℚ) (i : Index) : Index := (δ*i.1, δ*i.2)

structure Coords (A B : Finset ℚ) : Prop where
  neg : ∀ a ∈ A, a < 0
  pos : ∀ b ∈ B, 0 < b
  first : Set.InjOn sum ↑(A ×ˢ B)
  second : Set.InjOn shear ↑(A ×ˢ B)

theorem coords (q : ℕ) : ∃ A B, A.card = q ∧ B.card = q ∧ Coords A B := by
  let row : ℕ → ℚ := fun i => -((q : ℚ) + 1) * (i + 1)
  let col : ℕ → ℚ := fun j => j + 1
  let A := (range q).image row
  let B := (range q).image col
  have hrow {i j : ℕ} (h : i < j) : row j + (q : ℚ) + 1 ≤ row i := by
    have hh : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
    unfold row
    linarith [mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ (q : ℚ) + 1)]
  have hri : Function.Injective row := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · linarith [hrow h, Nat.cast_nonneg (α := ℚ) q]
    · exact h
    · linarith [hrow h, Nat.cast_nonneg (α := ℚ) q]
  have hci : Function.Injective col := by
    intro i j he
    simpa [col] using he
  have hpos (b) (hb : b ∈ B) : 0 < b ∧ b ≤ q := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact ⟨by unfold col; positivity, by unfold col; exact_mod_cast mem_range.mp hj⟩
  have sep (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1) :
      Set.InjOn (fun i : Index => i.1 + i.2*t) ↑(A ×ˢ B) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    have bound (z) (hz : z ∈ B) : 0 < z*t ∧ z*t ≤ (q:ℚ) :=
      ⟨mul_pos (hpos _ hz).1 ht,
        (mul_le_of_le_one_right (hpos _ hz).1.le ht').trans (hpos _ hz).2⟩
    dsimp at he
    rcases lt_trichotomy i j with h | h | h
    · linarith [(bound b hb).1, (bound d hd).2, hrow h]
    · subst j
      exact Prod.ext rfl (mul_right_cancel₀ ht.ne' (add_left_cancel he))
    · linarith [(bound d hd).1, (bound b hb).2, hrow h]
  refine ⟨A, B, (card_image_of_injective _ hri).trans (card_range _),
    (card_image_of_injective _ hci).trans (card_range _), ?_, fun b hb => (hpos b hb).1, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    unfold row
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · simpa [Set.InjOn, sum] using sep 1 (by norm_num) le_rfl
  · simpa [Set.InjOn, shear, div_eq_mul_inv] using sep (1/2) (by norm_num) (by norm_num)

variable {ω δ : ℚ} {A B : Finset ℚ} {i j : Index}

theorem Coords.drift_neg (hc : Coords A B) (hω : 0 < ω) (hi : i ∈ A ×ˢ B) :
    drift ω i < 0 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (hc.neg _ ha) hω).trans
    (div_pos (hc.pos _ hb) (by norm_num)))

def copy (ω ε : ℚ) (i : Index) := affine ω i.1 i.2 ε
def centre (ω : ℚ) (i : Index) := sum i / (copy ω 0 i).det

theorem copy_zero (ω : ℚ) (i : Index) : copy ω 0 i = ⟨shear i, drift ω i, 0, sum i⟩ := by
  rw [copy, affine_zero]
  rfl

theorem copy_scale (ω δ : ℚ) (i : Index) :
    copy ω 0 (scale δ i) = ⟨δ * shear i, δ * drift ω i, 0, δ * sum i⟩ := by
  rw [copy_zero]
  dsimp only [scale, shear, drift, sum]
  congr 1 <;> ring

theorem centre_scale (ω δ : ℚ) (i : Index) :
    centre ω (scale δ i) = δ * (sum i / (1 + δ * shear i + δ * drift ω i)) := by
  rw [centre, copy_scale, Map.det]
  simp only [scale, sum, mul_zero, add_zero, mul_div_assoc', mul_add]

theorem slope_scale (ω δ : ℚ) (i : Index) :
    (copy ω 0 (scale δ i)).slope 0 = δ * (-shear i / (1 + δ * drift ω i)) := by
  rw [copy_scale, Map.slope, Map.time, Map.rise]
  simp only [zero_mul, zero_sub, sub_zero, mul_div_assoc', mul_neg]

theorem centre_pt (ω : ℚ) (i : Index) (Q : Point) :
    (copy ω 0 i).pt 0 Q = ⟨centre ω i, centre ω i⟩ := by
  rw [Map.centre (by rw [copy_zero]), centre, copy_zero]

theorem product_scaled {δ : ℚ} (A B : Finset ℚ) :
    (A.image (δ * ·)) ×ˢ (B.image (δ * ·)) = (A ×ˢ B).image (scale δ) := by
  ext ⟨a,b⟩
  simp [mem_product, mem_image, scale, Prod.exists]
  grind

end Unbalanced.Grid
