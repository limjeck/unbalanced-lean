module

public import Unbalanced.Targets

/-!
# Drawing the lower chain backwards (Section 4)

The order in which the upper wires are met is an output. At each step
take the largest remaining intersection time, and remove every wire met
there. Once no wire remains, a midpoint on the prescribed ray suffices.
All positions and slopes in this argument are rational.
-/

@[expose] public section

namespace Unbalanced

open Finset

theorem height_meetTime {u v : Wire} (hs : u.slope ≠ v.slope) :
    height (meetTime u v) u = height (meetTime u v) v := by
  have he : meetTime u v * (u.slope - v.slope) = v.intercept - u.intercept :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hs)
  unfold height
  linarith

namespace Strip

variable {s : Strip} {F : Finset Wire} {a : ℚ} {U Q : Point} {w : Wire}

/-- The line is still to be crossed when sweeping backwards from `Q`.
The two alternatives encode the two families of upper wires. -/
def Pending (s : Strip) (a : ℚ) (Q : Point) (w : Wire) : Prop :=
  (w.slope < s.ρ - 8 * s.τ ∧ s.ρ * a + s.τ < height a w ∧ height Q.x w < Q.z) ∨
  (s.ρ + 8 * s.τ < w.slope ∧ height a w < s.ρ * a - s.τ ∧ Q.z < height Q.x w)

private theorem next_time (hu : s.Source U) (hq : s.Region Q) (ha : 1 / 2 ≤ a)
    (ht : a < Q.x) (hw : s.Pending a Q w) :
    let v := through Q (secant U Q)
    let t := meetTime w v
    a < t ∧ t < Q.x ∧ height t w = height t v ∧
      ∀ y > t, s.Pending a ⟨y, height y v⟩ w := by
  intro v t
  have hs : |v.slope - s.ρ| ≤ 8 * s.τ := slope_bound hu hq
  have hline : height Q.x v = Q.z := height_through_self _ _
  have hstrip := (ray_stays (C := ⟨a, height a v⟩) hu hq ha ht.le rfl).2
  change |height a v - s.ρ * a| ≤ s.τ at hstrip
  rw [abs_le] at hs hstrip
  rcases hw with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩
  · have hlt : w.slope < v.slope := by linarith
    have he : height t w = height t v := height_meetTime hlt.ne
    refine ⟨?_, ?_, he, fun y hy => .inl ⟨h, hl, ?_⟩⟩
    · by_contra! hta
      rcases hta.eq_or_lt with h' | h'
      · rw [h'] at he
        linarith
      · have : height a w < height a v := signed_later (d := .upper) h' hlt he.le
        linarith
    · by_contra! hqt
      rcases hqt.eq_or_lt with h' | h'
      · rw [← h'] at he
        linarith
      · have : height Q.x v < height Q.x w := signed_earlier (d := .upper) h' hlt he.ge
        linarith
    · exact signed_later (d := .upper) hy hlt he.le
  · have hlt : v.slope < w.slope := by linarith
    have he : height t w = height t v := height_meetTime hlt.ne'
    refine ⟨?_, ?_, he, fun y hy => .inr ⟨h, hl, ?_⟩⟩
    · by_contra! hta
      rcases hta.eq_or_lt with h' | h'
      · rw [h'] at he
        linarith
      · have : height a v < height a w := signed_later (d := .upper) h' hlt he.ge
        linarith
    · by_contra! hqt
      rcases hqt.eq_or_lt with h' | h'
      · rw [← h'] at he
        linarith
      · have : height Q.x w < height Q.x v := signed_earlier (d := .upper) h' hlt he.le
        linarith
    · exact signed_later (d := .upper) hy hlt he.ge

/-- Move a positive distance to the left on the prescribed ray. If a
crossing remains, there are strictly fewer remaining wires afterwards. -/
theorem step (hu : s.Source U) (hq : s.Region Q) (ha : 1 / 2 ≤ a)
    (ht : a < Q.x) (hw : ∀ w ∈ F, s.Pending a Q w) :
    ∃ (C : Point) (G : Finset Wire), a < C.x ∧ C.x < Q.x ∧ s.Region C ∧
      secant C Q = secant U C ∧ (F.Nonempty → G.card < F.card) ∧ G ⊆ F ∧
      (∀ w ∈ G, s.Pending a C w) ∧ (∀ w ∈ F, w ∈ G ∨ height C.x w = C.z) := by
  let v := through Q (secant U Q)
  have cut : ∃ t : ℚ, a < t ∧ t < Q.x ∧
      (∀ w ∈ F, meetTime w v ≤ t) ∧ (F.Nonempty → ∃ w ∈ F, meetTime w v = t) := by
    rcases F.eq_empty_or_nonempty with h | h
    · obtain ⟨t, h₁, h₂⟩ := exists_between ht
      exact ⟨t, h₁, h₂, by simp [h], by simp [h]⟩
    · obtain ⟨w, hw', hm⟩ := F.exists_max_image (fun w => meetTime w v) h
      have hh := next_time hu hq ha ht (hw w hw')
      exact ⟨meetTime w v, hh.1, hh.2.1, hm, fun _ => ⟨w, hw', rfl⟩⟩
  obtain ⟨t, hl, hr, hmax, hex⟩ := cut
  let C : Point := ⟨t, height t v⟩
  let G := F.filter fun w => meetTime w v < t
  have hc : s.Region C := ray_stays hu hq (ha.trans hl.le) hr.le rfl
  have hg : G ⊆ F := filter_subset _ _
  refine ⟨C, G, hl, hr, hc, ?_, ?_, hg, ?_, ?_⟩
  · exact (secant_eq (P := C) (Q := Q) (w := v) hr.ne rfl (height_through_self _ _)).trans
      (consistent hu hq hc rfl)
  · intro hn
    obtain ⟨w, hw', he⟩ := hex hn
    exact card_lt_card ⟨hg, fun h => (mem_filter.mp (h hw')).2.ne he⟩
  · intro w hw'
    exact (next_time hu hq ha ht (hw w (hg hw'))).2.2.2 t (mem_filter.mp hw').2
  · intro w hw'
    rcases (hmax _ hw').eq_or_lt with he | h
    · right
      change height t w = height t v
      rw [← he]
      exact (next_time hu hq ha ht (hw w hw')).2.2.1
    · exact .inl (mem_filter.mpr ⟨hw', h⟩)

/-- The junctions `p 0, …, p M` in chronological order. Each nonfinal
vertex is available for further transits. -/
structure Stops (s : Strip) (a : ℚ) (Q : Point) (U : ℕ → Point)
    (M : ℕ) (p : ℕ → Point) : Prop where
  last : p M = Q
  region : ∀ i ≤ M, s.Region (p i)
  left : ∀ i ≤ M, a < (p i).x
  increasing : ∀ i < M, (p i).x < (p (i + 1)).x
  ray : ∀ i < M, secant (p i) (p (i + 1)) = secant (U i) (p i)

theorem backwards {M : ℕ} {u : ℕ → Point} (hu : ∀ i < M, s.Source (u i))
    (hq : s.Region Q) (ha : 1 / 2 ≤ a) (ht : a < Q.x)
    (hw : ∀ w ∈ F, s.Pending a Q w) (hm : F.card ≤ M) :
    ∃ p, s.Stops a Q u M p ∧ ∀ w ∈ F, ∃ i < M, height (p i).x w = (p i).z := by
  induction M generalizing Q F with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨fun _ => Q, ⟨rfl, fun _ _ => hq, fun _ _ => ht,
      fun i hi => by omega, fun i hi => by omega⟩, by simp [he]⟩
  | succ M ih =>
    obtain ⟨C, G, hl, hr, hc, hs, hdec, hsub, hg, hex⟩ :=
      step (hu M (by omega)) hq ha ht hw
    have hgm : G.card ≤ M := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact le_trans (card_le_card hsub) (by simp [h])
      · have := hdec h
        omega
    obtain ⟨p, hp, hall⟩ := ih (fun i hi => hu i (by omega)) hc hl hg hgm
    let r (i : ℕ) := if i ≤ M then p i else Q
    have he (i) (hi : i ≤ M) : r i = p i := by simp [r, hi]
    have hc' : r M = C := (he M le_rfl).trans hp.last
    have hq' : r (M + 1) = Q := by simp [r]
    refine ⟨r, ⟨hq', ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · rwa [hq']
      · rw [he i (by omega)]; exact hp.region i (by omega)
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · rwa [hq']
      · rw [he i (by omega)]; exact hp.left i (by omega)
    · intro i hi
      by_cases h : i = M
      · rwa [h, hc', hq']
      · rw [he i (by omega), he (i+1) (by omega)]
        exact hp.increasing _ (by omega)
    · intro i hi
      by_cases h : i = M
      · rwa [h, hc', hq']
      · rw [he i (by omega), he (i+1) (by omega)]
        exact hp.ray _ (by omega)
    · intro w hw'
      rcases hex w hw' with h | h
      · obtain ⟨i, hi, hh⟩ := hall w h
        exact ⟨i, by omega, by rwa [he i hi.le]⟩
      · exact ⟨M, by omega, by rwa [hc']⟩

end Strip
end Unbalanced
