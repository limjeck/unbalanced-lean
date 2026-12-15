module

public import Unbalanced.Trace

/-!
# Size after compensation

A polynomial loss in the number of wires costs only an additive constant
in the main theorem. We can therefore count all possible crossing times
and avoid carrying transit counts through the recursive construction.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Abscissa of the intersection of two nonparallel wires. -/
def meetTime (p q : Wire) : ℚ := (q.intercept - p.intercept) / (p.slope - q.slope)

theorem meetTime_eq {p q : Wire} {x : ℚ} (hne : p ≠ q) (he : height x p = height x q) :
    meetTime p q = x := by
  apply (div_eq_iff (sub_ne_zero.mpr (slope_ne_of_meet hne he))).mpr
  unfold height at he
  linarith

/-- A finite superset of the crossing times. It may also contain zero
from pairs of parallel or identical wires. -/
def times (S : Finset Wire) : Finset ℚ := (S ×ˢ S).image fun pair => meetTime pair.1 pair.2

theorem mem_times {S : Finset Wire} {x z : ℚ} (hi : 2 ≤ incident S (height x) z) :
    x ∈ times S := by
  obtain ⟨p, hp, q, hq, hpq, hpz, hqz⟩ := incident_ge_two.mp hi
  exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, meetTime_eq hpq (hpz.trans hqz.symm)⟩

open scoped Classical in
private noncomputable def timesIn (T : Finset ℚ) (D : Set ℚ) := T.filter (· ∈ D)

private lemma split_card (T : Finset ℚ) (D : Set ℚ) {x : ℚ} (hx : x ∈ D) (ht : x ∈ T) :
    (timesIn T {y ∈ D | y < x}).card + (timesIn T {y ∈ D | x < y}).card + 1 =
      (timesIn T D).card := by
  let L := timesIn T {y ∈ D | y < x}
  let R := timesIn T {y ∈ D | x < y}
  have hd : Disjoint L R := by
    simp only [disjoint_left, L, R, timesIn, mem_filter, Set.mem_ofPred]
    grind
  have he : timesIn T D = insert x (L ∪ R) := by
    ext y
    simp only [L, R, timesIn, mem_insert, mem_union, mem_filter, Set.mem_ofPred]
    grind
  rw [he, card_insert_of_notMem (by simp [L, R, timesIn]), card_union_of_disjoint hd]

private lemma variation_aux {S : Finset Wire} {k a b n : ℕ} {E : Band} {D : Set ℚ}
    (tr : Trace S k E D a b n) (hk : 3 ≤ k) :
    n ≤ 2 * S.card * (timesIn (times S) D).card := by
  classical
  induction tr with
  | block => exact Nat.zero_le _
  | @join D x z a b c d i j hx pin meet left right ihl ihr =>
    obtain ⟨hl, hh, ht⟩ := meet
    have hmem := mem_times (S := S) (x := x) (z := z) (by omega)
    have hcost : jump b c ≤ 2 * S.card := by
      have := counts_sum S (height x) z
      unfold centre at ht
      unfold jump
      omega
    rw [← split_card _ _ hx hmem, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.add_le_add ihl ihr) hcost

/-- A uniform cost bound depending only on the initial number of chords. -/
theorem Trace.variation_le {S : Finset Wire} {k a b n : ℕ} {E : Band} {D : Set ℚ}
    (tr : Trace S k E D a b n) (hk : 3 ≤ k) : n ≤ 2 * S.card ^ 3 := by
  classical
  have h : (times S).card ≤ S.card * S.card := card_image_le.trans (card_product S S).le
  calc
    _ ≤ _ := variation_aux tr hk
    _ ≤ 2 * S.card * (S.card * S.card) := by
      unfold timesIn
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans h)
    _ = _ := by ring

/-- A rational drawing with both ends in place, before adding transits. -/
def HasDrawing (k p : ℕ) : Prop :=
  ∃ (S : Finset Wire) (E : Band) (s : ℚ) (a b n : ℕ), S.card ≤ p ∧
    Trace S k E Set.univ a b n ∧ Ends S k s a b

theorem HasDrawing.mono {k p q : ℕ} (h : HasDrawing k p) (hp : p ≤ q) : HasDrawing k q := by
  obtain ⟨S, E, s, a, b, n, hS, tr, ends⟩ := h
  exact ⟨S, E, s, a, b, n, hS.trans hp, tr, ends⟩

theorem HasDrawing.sweep {k p : ℕ} (h : HasDrawing k p) (hk : 3 ≤ k) :
    ∃ (S : Finset Wire) (s : ℚ), S.card ≤ p + 2 * p ^ 3 ∧ GoodSweep S k ∧ Central S k s := by
  obtain ⟨S, E, s, a, b, n, hS, tr, ends⟩ := h
  obtain ⟨T, ht, hg, hc⟩ := tr.complete ends
  refine ⟨T, s, ?_, hg, hc⟩
  rw [ht]
  exact Nat.add_le_add hS ((tr.variation_le hk).trans (by gcongr))

private lemma compensation_size {k A : ℕ} (hk : 3 ≤ k) (hA : 2 ≤ A) :
    sizeBound A k + 2 * sizeBound A k ^ 3 ≤ sizeBound (4 * A) k := by
  have h4 : 4 ≤ sizeBound A k := by
    have h : 2 ≤ A * k ^ 2 * 2 ^ k :=
      hA.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < k ^ 2)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hpow : sizeBound (4 * A) k = sizeBound A k ^ 3 * sizeBound A k := by
    unfold sizeBound
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have h1 := Nat.le_self_pow (by decide : 3 ≠ 0) (sizeBound A k)
  rw [hpow]
  exact le_trans (by omega : _ ≤ sizeBound A k ^ 3 * 4) (Nat.mul_le_mul_left _ h4)

/-- It suffices to realize the blocks geometrically within the size budget.
The rank, compensation, rational duality and parity arguments are automatic. -/
theorem main_of_drawings {A : ℕ} (hA : 2 ≤ A)
    (build : ∀ k : ℕ, 3 ≤ k → HasDrawing k (sizeBound A k)) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          let y := Real.logb 2 (Real.logb 2 (n : ℝ))
          y - 2 * Real.logb 2 y - C ≤ imbalance S p q := by
  apply main_of_sweeps (A := 4 * A) (by omega)
  intro k hk
  obtain ⟨S, s, hcard, hg, hc⟩ := (build k hk).sweep hk
  exact ⟨S, s, hcard.trans (compensation_size hk hA), hg, hc⟩

end Unbalanced
