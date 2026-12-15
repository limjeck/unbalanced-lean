module

public import Unbalanced.Compensation

/-!
# Counting the available junctions (Section 6)

We retain the paper's `q` and floor formula for `M`. For Theorem 1.1 we
can afford a slightly longer iteration. We use `q²/J = 256 J⁵` additional
sources per old source as a lower bound. After every `J` iterations the
source count relative to `q²ⁱ` at least doubles, by the binomial inequality.
All budget calculations below take place in the natural numbers.
-/

@[expose] public section

namespace Unbalanced

/-- Number of chords in a dyadic block of width `w`. -/
def chords (w : ℕ) := 2 ^ w - 1

/-- Number of chords in a cell. -/
def J (k : ℕ) := 2 * chords k

/-- Number of chords in a narrow block. -/
def g (k : ℕ) := chords (k - 1)

theorem chords_succ (k : ℕ) : chords (k + 1) = 2 * chords k + 1 := by
  unfold chords
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem J_eq {k : ℕ} (hk : 0 < k) : J k = 4 * g k + 2 := by
  cases k with
  | zero => omega
  | succ k => simp only [J, g, Nat.add_sub_cancel, chords_succ]; omega

theorem le_J (k : ℕ) : k ≤ J k := by
  unfold J chords
  have := Nat.lt_two_pow_self (n := k)
  omega

theorem J_bounds {k : ℕ} (hk : 3 ≤ k) : 14 ≤ J k ∧ J k ≤ 2 ^ (k + 1) := by
  have h : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  unfold J chords
  rw [pow_succ]
  omega

/-- The actual number of available sources and upper bounds on the
numbers of fixed and deferred wires. -/
structure Counts where
  m : ℕ
  T : ℕ
  B : ℕ

namespace Counts

/-- Side length of the array, as a function of the cell size. -/
def q (j : ℕ) := 16 * j ^ 3

/-- An integral lower bound for the growth in excess of the copies. -/
def extra (j : ℕ) := 256 * j ^ 5

theorem q_sq (j : ℕ) : (q j) ^ 2 = j * extra j := by unfold q extra; ring

/-- The starting drawing in Section 5. We allow a separate gap after
    the last initial target, keeping both outer vertices free. -/
def initial (k : ℕ) : Counts where
  m := J k ^ 2
  T := g k * J k ^ 2 + 4 * J k + 2 * k
  B := chords k * (g k * J k ^ 2 + (J k - k) + 5)

/-- Number of narrow blocks to construct in the next step. -/
def narrow (k : ℕ) (c : Counts) : ℕ :=
  (q (J k) ^ 2 * c.m - (J k - k)) / g k

/-- Upper bound on the number of crossing sites needed in an internal step. -/
def demand (j : ℕ) (c : Counts) : ℕ := 2 * j * q j * c.T + 4 * j

/-- Budget after one internal step. -/
def next (k : ℕ) (c : Counts) : Counts where
  m := q (J k) ^ 2 * c.m + narrow k c
  T := q (J k) ^ 2 * (c.T + c.m) + 2 * J k * q (J k) * c.T + 5 * J k
  B := q (J k) ^ 2 * c.B + 3 * J k * q (J k) ^ 2

def atDepth (k : ℕ) : ℕ → Counts
  | 0 => initial k
  | i + 1 => next k (atDepth k i)

/-- A convenient depth for obtaining the required ratio of deferred
chords to available junctions. -/
def depth (k : ℕ) := J k * (4 * k + 12)

variable {j k i : ℕ} {c : Counts}

private lemma q_large (hj : 14 ≤ j) : 2 ≤ q j ^ 2 := by
  have h := Nat.le_self_pow (by decide : 3 ≠ 0) j
  have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (q j)
  unfold q at *
  omega

private lemma extra_large (hm : 1 ≤ c.m) :
    128 * j ≤ extra j * c.m := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ hm)
  have := Nat.le_self_pow (by decide : 5 ≠ 0) j
  unfold extra
  omega

/-- The assigned targets fit. We lose fewer than a factor of four
relative to using every available source in a narrow block. -/
theorem narrow_bounds (hk : 3 ≤ k) (hm : 1 ≤ c.m) :
    extra (J k) * c.m ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m ∧
    narrow k c ≤ q (J k) ^ 2 * c.m := by
  have hj := (J_bounds hk).1
  have hg := J_eq (by omega : 0 < k)
  have hp : 0 < g k := by omega
  have hx := extra_large hm (j := J k)
  have he : J k - k + extra (J k) * c.m * g k ≤ q (J k) ^ 2 * c.m := by
    rw [q_sq, mul_assoc (J k)]
    have h := Nat.mul_le_mul_right (extra (J k) * c.m) (show g k + 1 ≤ J k by omega)
    rw [add_mul, one_mul, mul_comm (g k)] at h
    omega
  have hl : extra (J k) * c.m ≤ narrow k c := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hr : g k * narrow k c ≤ q (J k) ^ 2 * c.m - (J k - k) := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have := Nat.le_mul_of_pos_left (narrow k c) hp
  exact ⟨hl, by omega, by omega⟩

private lemma array_cost (ht : c.T ≤ 4 * j * c.m) :
    2 * (2 * j * q j * c.T) ≤ extra j * c.m := by
  calc
    _ ≤ 2 * (2 * j * q j * (4 * j * c.m)) := by gcongr
    _ = _ := by unfold q extra; ring

theorem demand_le (hk : 3 ≤ k) (hm : 1 ≤ c.m) (ht : c.T ≤ 4 * J k * c.m) :
    demand (J k) c ≤ narrow k c := by
  have h := array_cost ht
  have hx := extra_large hm (j := J k)
  unfold demand
  exact le_trans (by omega : _ ≤ extra (J k) * c.m) (narrow_bounds hk hm).1

/-- Inductive bounds on all three resources. The `6j` term absorbs the
new connecting gaps at each step. -/
structure Bounds (j i : ℕ) (c : Counts) : Prop where
  lower : j ^ 2 * (q j ^ 2 + extra j) ^ i ≤ c.m
  upper : c.m ≤ j ^ 2 * (2 * q j ^ 2) ^ i
  fixed : c.T ≤ 4 * j * c.m
  deferred : c.B + 6 * j ≤ 2 * j ^ 4 * (q j ^ 2) ^ i

theorem Bounds.pos (h : Bounds j i c) (hj : 14 ≤ j) : 1 ≤ c.m := by
  have hq := q_large hj
  exact le_trans (by positivity : 0 < j ^ 2 * (q j ^ 2 + extra j) ^ i) h.lower

private lemma initial_arith (hj : 14 ≤ j) (hg : 4 * g k + 2 = j)
    (hj' : j = 2 * chords k) (hle : k ≤ j) :
    g k * j ^ 2 + 4 * j + 2 * k ≤ 4 * j * j ^ 2 ∧
    chords k * (g k * j ^ 2 + (j - k) + 5) + 6 * j ≤ 2 * j ^ 4 := by
  have h1 := Nat.mul_le_mul_right j hj
  have h2 := Nat.mul_le_mul_right (j ^ 2) (show g k + 1 ≤ j by omega)
  rw [add_mul, one_mul] at h2
  have h4 := Nat.mul_le_mul_right (j ^ 3) hj
  have ht := Nat.le_self_pow (by decide : 3 ≠ 0) j
  have hsub := Nat.sub_le j k
  have hB : g k * j ^ 2 + (j - k) + 5 ≤ j * j ^ 2 := by nlinarith
  have hb := Nat.mul_le_mul (show chords k ≤ j by omega) hB
  constructor <;> nlinarith

theorem initial_bounds (hk : 3 ≤ k) : Bounds (J k) 0 (initial k) := by
  have h := initial_arith (J_bounds hk).1 (J_eq (by omega : 0 < k)).symm rfl (le_J k)
  constructor <;> simp only [initial, pow_zero, mul_one, le_refl]
  · exact h.1
  · exact h.2

private theorem next_arith (hj : 14 ≤ j) (h : Bounds j i c) {M : ℕ}
    (hl : extra j * c.m ≤ M) (hu : M ≤ q j ^ 2 * c.m) :
    Bounds j (i + 1) ⟨q j ^ 2 * c.m + M,
      q j ^ 2 * (c.T + c.m) + 2 * j * q j * c.T + 5 * j,
      q j ^ 2 * c.B + 3 * j * q j ^ 2⟩ := by
  constructor
  · rw [pow_succ _ i, ← mul_assoc (j ^ 2), mul_comm _ (q j ^ 2 + extra j)]
    apply le_trans (Nat.mul_le_mul_left _ h.lower)
    rw [add_mul]
    exact Nat.add_le_add_left hl _
  · rw [pow_succ _ i, ← mul_assoc (j ^ 2), mul_comm _ (2 * q j ^ 2)]
    apply le_trans _ (Nat.mul_le_mul_left _ h.upper)
    dsimp only
    rw [mul_assoc, two_mul]
    omega
  · have hm := h.pos hj
    have hc := array_cost h.fixed
    have hx := extra_large hm (j := j)
    have hq : q j ^ 2 * c.m = j * (extra j * c.m) := by rw [q_sq, mul_assoc]
    have h1 := Nat.mul_le_mul_left (q j ^ 2) h.fixed
    have h2 := Nat.mul_le_mul_left j hl
    have h3 := Nat.le_mul_of_pos_left (extra j * c.m) (by omega : 0 < j)
    dsimp only
    linarith
  · have hq := q_large hj
    have h1 := Nat.mul_le_mul_left (q j ^ 2) h.deferred
    have h2 := Nat.mul_le_mul_right j hq
    dsimp only
    rw [pow_succ _ i]
    linarith

theorem bounds (k : ℕ) (hk : 3 ≤ k) (i : ℕ) : Bounds (J k) i (atDepth k i) := by
  induction i with
  | zero => exact initial_bounds hk
  | succ i ih =>
    have hj := (J_bounds hk).1
    obtain ⟨hl, _, hu⟩ := narrow_bounds hk (ih.pos hj)
    exact next_arith hj ih hl hu

/-- At every step, the chosen number of narrow blocks covers the
crossing demand and there are enough sources for all assigned chords. -/
theorem step_feasible (hk : 3 ≤ k) (i : ℕ) :
    let c := atDepth k i
    demand (J k) c ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m := by
  have h := bounds k hk i
  have hm := h.pos (J_bounds hk).1
  exact ⟨demand_le hk hm h.fixed, (narrow_bounds hk hm).2.1⟩

private lemma binomial_lower (a n : ℕ) :
    a ^ (n + 1) + n * a ^ n ≤ (a + 1) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a + 1) ih
    rw [pow_succ _ (n + 1), pow_succ (a + 1), pow_succ a n] at *
    nlinarith [Nat.zero_le (n * a ^ n)]

theorem double_growth (hj : 14 ≤ j) :
    2 * (q j ^ 2) ^ j ≤ (q j ^ 2 + extra j) ^ j := by
  have h : 2 * j ^ j ≤ (j + 1) ^ j := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j)
    have := binomial_lower j j
    rw [pow_succ] at this
    linarith
  rw [q_sq, ← add_one_mul, mul_pow, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem growth (hk : 3 ≤ k) :
    256 * J k ^ 4 * (q (J k) ^ 2) ^ depth k ≤
      (q (J k) ^ 2 + extra (J k)) ^ depth k := by
  have h : 256 * J k ^ 4 ≤ 2 ^ (4 * k + 12) := by
    calc
      _ ≤ 2 ^ 8 * (2 ^ (k + 1)) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (J_bounds hk).2 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  unfold depth
  rw [pow_mul, pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (double_growth (J_bounds hk).1) _

/-- The two smallness estimates needed at the last application of the array. -/
theorem final_ratios (hk : 3 ≤ k) :
    let c := atDepth k (depth k)
    64 * J k ^ 2 * c.B ≤ c.m ∧ 128 * J k ^ 6 * (q (J k) ^ 2) ^ depth k ≤ c.m := by
  have h := bounds k hk (depth k)
  have hlo := (Nat.mul_le_mul_left (J k ^ 2) (growth hk)).trans h.lower
  have hb := Nat.mul_le_mul_left (64 * J k ^ 2) h.deferred
  dsimp only
  constructor <;> linarith [Nat.zero_le (J k ^ 3)]

/-- Deferred chords drawn on the bent graph in the closing step. -/
def curved (j : ℕ) (c : Counts) := q j ^ 2 * c.B + 3 * j * q j ^ 2

/-- Last crossing demand, including the first unbounded cell. -/
def finalDemand (j : ℕ) (c : Counts) := j * (2 * q j * c.T + curved j c + j + 4)

/-- The last bound for `p` in the paper, before compensation. -/
def finalSize (k : ℕ) (c : Counts) := q (J k) ^ 2 * c.T + curved (J k) c + J k +
  finalDemand (J k) c + 3 * k + q (J k) ^ 2 * c.m

private lemma closing_cost (hj : 14 ≤ j) (ht : c.T ≤ 4 * j * c.m)
    (hb : 64 * j ^ 2 * c.B ≤ c.m) (hm : 128 * j ^ 6 ≤ c.m) :
    finalDemand j c ≤ extra j * c.m := by
  have ha := array_cost ht
  have h1 := Nat.mul_le_mul_left (extra j) hb
  have h2 := Nat.mul_le_mul_left (extra j) hm
  have hp : 0 < extra j := by unfold extra; positivity
  have hm3 := Nat.pow_le_pow_right (by omega : 0 < j) (by decide : 3 ≤ 6)
  have he := Nat.mul_le_mul_right (extra j) hm3
  have he' := Nat.le_mul_of_pos_right (j ^ 3) hp
  have hh : j * (j + 4) ≤ 2 * j ^ 3 := by nlinarith [Nat.mul_le_mul_right (j ^ 2) hj]
  unfold finalDemand curved
  rw [q_sq]
  linarith [Nat.zero_le (extra j * c.m)]

theorem finish_feasible (hk : 3 ≤ k) :
    let c := atDepth k (depth k)
    finalDemand (J k) c ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m := by
  have h := bounds k hk (depth k)
  have hj := (J_bounds hk).1
  obtain ⟨hb, hm⟩ := final_ratios hk
  have hm' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < q (J k) ^ 2 from
    lt_of_lt_of_le (by decide) (q_large hj)) (n := depth k))).trans hm
  obtain ⟨hl, hr, _⟩ := narrow_bounds hk (h.pos hj)
  exact ⟨(closing_cost hj h.fixed hb hm').trans hl, hr⟩

private lemma finalSize_le (hk : 3 ≤ k) (hm : 1 ≤ c.m) (ht : c.T ≤ 4 * J k * c.m)
    (hr : finalDemand (J k) c ≤ narrow k c) :
    finalSize k c ≤ 8 * J k * q (J k) ^ 2 * c.m := by
  have hj := (J_bounds hk).1
  have h1 := Nat.mul_le_mul_left (q (J k) ^ 2) ht
  have h2 := hr.trans (narrow_bounds hk hm).2.2
  have h3 : curved (J k) c + J k ≤ finalDemand (J k) c := by
    unfold finalDemand
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < J k))
    omega
  have h4 : 3 * k ≤ q (J k) ^ 2 * c.m := by
    rw [q_sq, mul_assoc]
    have := extra_large hm (j := J k)
    have := Nat.le_mul_of_pos_left (extra (J k) * c.m) (by omega : 0 < J k)
    have := le_J k
    omega
  have h5 := Nat.le_mul_of_pos_left (q (J k) ^ 2 * c.m) (by omega : 0 < J k)
  unfold finalSize
  linarith

private lemma exponent_bounds (hk : 3 ≤ k) :
    8 * J k ^ 3 * q (J k) ^ 2 ≤ 2 ^ (16 * k) ∧
    2 * q (J k) ^ 2 ≤ 2 ^ (11 * k) ∧ depth k ≤ 16 * k * 2 ^ k := by
  have hj := (J_bounds hk).2
  have hq : q (J k) ≤ 2 ^ (3 * k + 7) := calc
    _ ≤ 2 ^ 4 * (2 ^ (k + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 ^ 3 * (2 ^ (k + 1)) ^ 3 * (2 ^ (3 * k + 7)) ^ 2 := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2 ^ 1 * (2 ^ (3 * k + 7)) ^ 2 := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold depth
    calc
      _ ≤ 2 ^ (k + 1) * (8 * k) := Nat.mul_le_mul hj (by omega)
      _ = _ := by rw [pow_succ]; ring

/-- An absolute exponential budget for the complete uncompensated drawing. -/
theorem size_le (hk : 3 ≤ k) : finalSize k (atDepth k (depth k)) ≤ sizeBound 192 k := by
  have h := bounds k hk (depth k)
  have hm := h.pos (J_bounds hk).1
  obtain ⟨hj, hq, hd⟩ := exponent_bounds hk
  calc
    _ ≤ _ := finalSize_le hk hm h.fixed (finish_feasible hk).1
    _ ≤ 8 * J k * q (J k) ^ 2 * (J k ^ 2 * (2 * q (J k) ^ 2) ^ depth k) :=
      Nat.mul_le_mul_left _ h.upper
    _ = 8 * J k ^ 3 * q (J k) ^ 2 * (2 * q (J k) ^ 2) ^ depth k := by ring
    _ ≤ 2 ^ (16 * k) * (2 ^ (11 * k)) ^ (16 * k * 2 ^ k) :=
      Nat.mul_le_mul hj ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by positivity) hd))
    _ ≤ _ := by
      unfold sizeBound
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.le_mul_of_pos_right (k ^ 2) (Nat.two_pow_pos k)
      linarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]

/-- Interface to the geometry. A drawing property `P` includes the
freedom to request any admissible slope tolerances. The hypotheses here
are respectively the starting drawing, one finite step, and the closing
step with the two unbounded cells. -/
theorem iterate (hk : 3 ≤ k) (P : Counts → Prop)
    (start : P (initial k))
    (step : ∀ c, P c → demand (J k) c ≤ narrow k c →
      J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m → P (next k c))
    (finish : ∀ c, P c → finalDemand (J k) c ≤ narrow k c →
      J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m → HasDrawing k (finalSize k c)) :
    HasDrawing k (sizeBound 192 k) := by
  have ready : ∀ i, P (atDepth k i) := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      have h := step_feasible hk i
      exact step _ ih h.1 h.2
  have hf := finish_feasible hk
  exact (finish _ (ready (depth k)) hf.1 hf.2).mono (size_le hk)

end Counts
end Unbalanced
