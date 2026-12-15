module

public import Unbalanced.Lower

/-!
# Uniform choices for a geometric step

The two reference lines need only cut the thin strip before its right
end. We take ρ = −2ω/5, start the crossing interval at 3/2, and put K at
time 2 − ω/8. This allows the two limiting crossing times to differ.
No condition in the backwards construction requires them to coincide.
-/

@[expose] public section

namespace Unbalanced

/-- Rational interior division points of an open interval. -/
def slot (a b : ℚ) (k i : ℕ) := a + (b - a) * (i + 1 : ℚ) / (k + 1 : ℚ)

theorem slot_mem {a b : ℚ} {k i : ℕ} (hab : a < b) (hi : i < k) :
    a < slot a b k i ∧ slot a b k i < b := by
  have hh : (i : ℚ) < k := by exact_mod_cast hi
  unfold slot
  constructor
  · exact lt_add_of_pos_right _ (by have := sub_pos.mpr hab; positivity)
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)

theorem slot_strict {a b : ℚ} {k i j : ℕ} (hab : a < b) (hij : i < j) :
    slot a b k i < slot a b k j := by
  unfold slot
  gcongr

namespace Step

def strip (ω : ℚ) : Strip := ⟨-2 * ω / 5, ω / 1000⟩

def K (ω : ℚ) : Point :=
  let t := 2 - ω / 8
  ⟨t, (strip ω).ρ * t⟩

def entries (ω : ℚ) (k : ℕ) := slot (-2 * ω) (-19 * ω / 10) k

/-- Tolerance for the end of the first upper chain. -/
def NearW (ω : ℚ) (P : Point) := |P.x - 1| < 1 / 100 ∧ |P.z| < ω / 100

/-- Tests at W and D control the entire wire, including its extension. -/
def West (ω : ℚ) (w : Wire) :=
  |w.slope + ω| < ω / 100 ∧ |height 1 w| < ω / 100

def East (ω : ℚ) (w : Wire) :=
  |w.slope - 3| < 1 / 100 ∧ |height 2 w| < ω / 100

def Tiny (ω : ℚ) (P : Point) := |P.x| < ω / 10000 ∧ |P.z| < ω / 10000

variable {ω : ℚ} {P Q C : Point} {w : Wire} {k M : ℕ}

theorem K_region (h : 0 < ω) (h' : ω ≤ 1) :
    (strip ω).Region (K ω) ∧ 15 / 8 ≤ (K ω).x ∧ (K ω).x < 2 := by
  simp only [Strip.Region, Strip.Has, K, strip, sub_self, abs_zero]
  constructor <;> constructor <;> linarith

theorem Tiny.source (h : Tiny ω P) (hω : 0 < ω) (h₁ : ω ≤ 1) : (strip ω).Source P := by
  rcases h with ⟨hx, hz⟩
  have hpx := abs_lt.mp hx
  refine ⟨by linarith, ?_⟩
  apply le_trans (abs_sub _ _)
  have hr : |(strip ω).ρ| ≤ 1 := by rw [abs_le]; dsimp [strip]; constructor <;> linarith
  rw [abs_mul]
  change _ ≤ ω / 1000
  linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg P.x)]

theorem entries_mem (h : 0 < ω) {i : ℕ} (hi : i < k) :
    -2 * ω < entries ω k i ∧ entries ω k i < -19 * ω / 10 :=
  slot_mem (by linarith) hi

theorem West.pending (hw : West ω w) (hω : 0 < ω) (h₁ : ω ≤ 1) :
    (strip ω).Pending (3/2) (K ω) w := by
  left
  obtain ⟨ht, hu⟩ := abs_lt.mp hw.1
  obtain ⟨hv, hx⟩ := abs_lt.mp hw.2
  have hk := (K_region hω h₁).2.1
  have hm := mul_le_mul_of_nonneg_right hu.le (by linarith : 0 ≤ (K ω).x - 1)
  have hn := mul_le_mul_of_nonneg_left hk hω.le
  change _ ∧ _ ∧ height (K ω).x w < -2 * ω / 5 * (K ω).x
  dsimp only [strip, height] at *
  refine ⟨by linarith, by linarith, by linarith⟩

theorem East.pending (hw : East ω w) (hω : 0 < ω) (h₁ : ω ≤ 1) :
    (strip ω).Pending (3/2) (K ω) w := by
  right
  obtain ⟨ht, hu⟩ := abs_lt.mp hw.1
  obtain ⟨hv, hx⟩ := abs_lt.mp hw.2
  have hk := (K_region hω h₁).2.1
  have hm := mul_le_mul_of_nonneg_right hu.le hω.le
  have hn := mul_le_mul_of_nonneg_left hk hω.le
  dsimp only [strip, K, height] at *
  refine ⟨by linarith, by linarith, by linarith⟩

theorem NearW.straddle (hw : NearW ω P) (hω : 0 < ω) (h₁ : ω ≤ 1)
    (hk : 0 < k) (hc : (strip ω).Region C) (ht : 3/2 < C.x) (hu : C.x ≤ (K ω).x) :
    entries ω k (k - 1) < secant P C ∧ secant P C < (strip ω).ρ - 8 * (strip ω).τ := by
  obtain ⟨hpx, hpx'⟩ := abs_lt.mp hw.1
  obtain ⟨hpz, hpz'⟩ := abs_lt.mp hw.2
  obtain ⟨hl, hh⟩ := abs_le.mp hc.2
  have hc' := hu.trans (K_region hω h₁).2.2.le
  have hd : 0 < C.x - P.x := by linarith
  have h₃ := mul_le_mul_of_nonneg_left ht.le hω.le
  have h₄ := mul_le_mul_of_nonneg_left hc' hω.le
  have h₅ := mul_le_mul_of_nonneg_left hpx.le hω.le
  have h₆ := mul_le_mul_of_nonneg_left hpx'.le hω.le
  dsimp only [strip] at *
  constructor
  · apply (entries_mem hω (by omega : k - 1 < k)).2.trans
    rw [secant, lt_div_iff₀ hd]
    linarith
  · rw [secant, div_lt_iff₀ hd]
    linarith

/-- The backwards construction applies to any number of wires and
any strictly reverse-ordered source list satisfying the tolerance tests. -/
theorem lower (hω : 0 < ω) (h₁ : ω ≤ 1) (hk : 3 ≤ k)
    {F : Finset Wire} (hM : 0 < M) (hF : F.card ≤ M)
    {u : ℕ → Point} (hs : ∀ i < J k - k + M * g k, Tiny ω (u i))
    (ho : ∀ i j, i < j → j < J k - k + M * g k →
      (u j).x < (u i).x ∧ -ω / 100 < secant (u j) (u i))
    (hp : NearW ω P) (hw : ∀ w ∈ F, (West ω w ∧ P.z ≤ height P.x w) ∨ East ω w) :
    ∃ T : Chain, LowerChain (strip ω) k M u (entries ω k) P (K ω) F T := by
  obtain ⟨hreg, hmin, _⟩ := K_region hω h₁
  obtain ⟨hpx, hpx'⟩ := abs_lt.mp hp.1
  apply LowerData.build (a := 3/2)
  refine ⟨hk, hM, hF, by linarith, by linarith, hreg, by linarith, ?_, ?_, ?_,
    fun _ => hp.straddle hω h₁ (by omega), ?_, ?_⟩
  · refine ⟨fun i _ hi => (hs i hi).source hω h₁, ?_⟩
    intro i j _ hij hj
    obtain ⟨hl, hr⟩ := ho i j hij hj
    exact ⟨hl, by dsimp [strip]; linarith⟩
  · intro i _
    exact slot_strict (by linarith) (Nat.lt_succ_self _)
  · intro i hi
    have := (entries_mem hω hi).2
    dsimp [strip]
    linarith
  · intro v hv
    exact (hw v hv).elim (fun h => h.1.pending hω h₁) (fun h => h.pending hω h₁)
  · intro v hv hlt
    rcases hw v hv with h | h
    · exact h.2
    · have := abs_lt.mp h.1
      dsimp [strip] at hlt
      linarith

end Step
end Unbalanced
