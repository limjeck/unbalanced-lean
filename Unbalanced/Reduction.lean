module

public import Unbalanced.Basic

/-!
# From a quantitative construction to all large cardinalities

We use the largest integer whose size budget fits, so the two logarithmic
inequalities come directly from consecutive budgets. Only an absolute
constant in the exponent is needed for Theorem 1.1.
-/

@[expose] public section

namespace Unbalanced

open Finset Real

/-- All spanned lines have imbalance at least `k`. -/
def IsUnbalanced (S : Finset (ℤ × ℤ)) (k : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → k ≤ imbalance S p q

private lemma card_erase_bounds (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ) :
    (S.erase a).card ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (S.erase a).card + 1 := by
  constructor
  · exact_mod_cast card_erase_le
  · by_cases ha : a ∈ S
    · exact_mod_cast (card_erase_add_one ha).symm.le
    · rw [erase_eq_of_notMem ha]
      simp

/-- Removing one point changes the difference of the side counts by at most one. -/
theorem imbalance_erase (S : Finset (ℤ × ℤ)) (a p q : ℤ × ℤ) :
    imbalance S p q - 1 ≤ imbalance (S.erase a) p q := by
  unfold imbalance
  rw [filter_erase, filter_erase]
  have h₁ := card_erase_bounds (S.filter fun r => 0 < orient p q r) a
  have h₂ := card_erase_bounds (S.filter fun r => orient p q r < 0) a
  rw [sub_le_comm]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith

theorem IsUnbalanced.erase {S : Finset (ℤ × ℤ)} {k : ℝ} (h : IsUnbalanced S k)
    (a : ℤ × ℤ) : IsUnbalanced (S.erase a) (k - 1) := by
  intro p hp q hq hpq
  exact (sub_le_sub (h p (mem_of_mem_erase hp) q (mem_of_mem_erase hq) hpq) (le_refl 1)).trans
    (imbalance_erase S a p q)

/-- Pad by pairs and delete at most one point to get the requested size. -/
theorem exact_size_of_pairs {m n : ℕ} {k : ℝ} (hmn : m ≤ n)
    (pairs : ∀ t : ℕ, ∃ S, S.card = m + 2 * t ∧ IsUnbalanced S k) :
    ∃ S, S.card = n ∧ IsUnbalanced S (k - 1) := by
  obtain ⟨S, hS, h⟩ := pairs ((n + 1 - m) / 2)
  have he : S.card = n ∨ S.card = n + 1 := by omega
  rcases he with he | he
  · refine ⟨S, he, fun p hp q hq hpq => ?_⟩
    exact (sub_le_self k zero_le_one).trans (h p hp q hq hpq)
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨S.erase a, by rw [card_erase_of_mem ha, he, Nat.add_sub_cancel], h.erase a⟩

/-- An upper bound of the form used in the proof of Theorem 1.1. -/
def sizeBound (A k : ℕ) : ℕ := 2 ^ (A * k ^ 2 * 2 ^ k)

private lemma lt_sizeBound {A k : ℕ} (hA : 2 ≤ A) (hk : 0 < k) : k < sizeBound A k := by
  have h := Nat.le_mul_of_pos_left (2 ^ k) (show 0 < A * k ^ 2 by positivity)
  exact (Nat.lt_two_pow_self.trans_le h).trans Nat.lt_two_pow_self

/-- Find consecutive budgets bracketing the desired cardinality. -/
theorem exists_sizeBound_interval {A n : ℕ} (hA : 2 ≤ A) (hn : sizeBound A 3 ≤ n) :
    ∃ k : ℕ, 3 ≤ k ∧ sizeBound A k ≤ n ∧ n < sizeBound A (k + 1) := by
  let P (k : ℕ) := sizeBound A k ≤ n
  let k := Nat.findGreatest P n
  have hn3 : 3 ≤ n := (lt_sizeBound hA (by decide : 0 < 3)).le.trans hn
  have hk : 3 ≤ k := Nat.le_findGreatest (P := P) hn3 hn
  have hkn : sizeBound A k ≤ n := Nat.findGreatest_spec (P := P) hn3 hn
  have hlt : k < n := (lt_sizeBound hA (by omega : 0 < k)).trans_le hkn
  exact ⟨k, hk, hkn, lt_of_not_ge (Nat.findGreatest_is_greatest (P := P)
    (show k < k + 1 by omega) hlt)⟩

private lemma logLog_sizeBound {A k : ℕ} (hA : 2 ≤ A) (hk : 0 < k) :
    logb 2 (logb 2 (sizeBound A k : ℝ)) = logb 2 A + 2 * logb 2 k + k := by
  unfold sizeBound
  push_cast
  rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  push_cast
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

private lemma logLog_mono {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n) :
    logb 2 (logb 2 (m : ℝ)) ≤ logb 2 (logb 2 (n : ℝ)) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  exact logb_le_logb_of_le hb (logb_pos hb hm')
    (logb_le_logb_of_le hb (by positivity) (by exact_mod_cast hmn))

/-- The factor `k²` in the exponent costs exactly the term `2 log₂ y`. -/
theorem bound_of_sizeBound_interval {A k n : ℕ} (hA : 2 ≤ A) (hk : 3 ≤ k)
    (hlo : sizeBound A k ≤ n) (hhi : n < sizeBound A (k + 1)) :
    let y := logb 2 (logb 2 (n : ℝ))
    y - 2 * logb 2 y - (logb 2 A + 2) ≤ (k : ℝ) - 1 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h1 : 1 < sizeBound A k := lt_trans (by omega : 1 < k) (lt_sizeBound hA (by omega))
  have hl := logLog_mono h1 hlo
  have hu := logLog_mono (h1.trans_le hlo) hhi.le
  rw [logLog_sizeBound hA (by omega)] at hl hu
  have hlogA := logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ A by exact_mod_cast hA)
  rw [logb_self_eq_one hb] at hlogA
  have hlogk := logb_nonneg hb (show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k))
  have hky : ((k + 1 : ℕ) : ℝ) ≤ logb 2 (logb 2 (n : ℝ)) := by push_cast; linarith
  have hlog := logb_le_logb_of_le hb (by positivity) hky
  dsimp only
  push_cast at hu hlog
  linarith

/-- The final reduction in the proof of Theorem 1.1. -/
theorem main_of_pairs {A : ℕ} (hA : 2 ≤ A)
    (build : ∀ k : ℕ, 3 ≤ k → ∃ m ≤ sizeBound A k,
      ∀ t : ℕ, ∃ S, S.card = m + 2 * t ∧ IsUnbalanced S k) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          let y := Real.logb 2 (Real.logb 2 (n : ℝ))
          y - 2 * Real.logb 2 y - C ≤ imbalance S p q := by
  refine ⟨logb 2 A + 2, sizeBound A 3, ?_⟩
  intro n hn
  obtain ⟨k, hk, hlo, hhi⟩ := exists_sizeBound_interval hA hn
  obtain ⟨m, hm, pairs⟩ := build k hk
  obtain ⟨S, hS, h⟩ := exact_size_of_pairs (hm.trans hlo) pairs
  exact ⟨S, hS, fun p hp q hq hpq =>
    (bound_of_sizeBound_interval hA hk hlo hhi).trans (h p hp q hq hpq)⟩

end Unbalanced
