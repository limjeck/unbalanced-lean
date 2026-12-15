module

public import Unbalanced.Join

/-!
# Gluing the envelopes of consecutive blocks

Take a common bound `M` strictly larger than all absolute wire slopes.
The two edges of the band lie in the cone of slope bound `M` from each
finite tip. These inequalities concatenate across a finite junction by
the triangle inequality. This gives the global secant bounds needed to
add steep compensating wires.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Two vertices are within the given absolute slope bound. -/
def Near (M : ℚ) (P Q : Point) := |Q.z - P.z| ≤ M * |Q.x - P.x|

/-- Both edges satisfy the secant bound from a finite tip. -/
def Band.Bounded (E : Band) (M : ℚ) (P : Point) (x : ℚ) :=
  |E.lo x - P.z| ≤ M * |x - P.x| ∧ |E.hi x - P.z| ≤ M * |x - P.x|

variable {S : Finset Wire} {E : Band} {F : Block} {M x : ℚ} {P Q C : Point}
  {a b c d k : ℕ} {A B : Tip}

theorem Near.symm (h : Near M P Q) : Near M Q P := by
  unfold Near at *
  rwa [abs_sub_comm Q.z, abs_sub_comm Q.x] at h

private theorem abs_join {p q z : ℚ} (h : p ≤ q ∧ q ≤ z ∨ z ≤ q ∧ q ≤ p) :
    |z - p| = |z - q| + |q - p| := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.trans h')), abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.trans h')), abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h')]
    ring

theorem Near.join (hp : Near M P C) (hq : Near M C Q)
    (ht : P.x ≤ C.x ∧ C.x ≤ Q.x ∨ Q.x ≤ C.x ∧ C.x ≤ P.x) : Near M P Q := by
  unfold Near at *
  rw [abs_join ht, mul_add]
  exact (abs_sub_le Q.z C.z P.z).trans (add_le_add hq hp)

theorem Band.Bounded.extend (hc : E.Bounded M C x) (hp : Near M P C)
    (ht : P.x ≤ C.x ∧ C.x ≤ x ∨ x ≤ C.x ∧ C.x ≤ P.x) : E.Bounded M P x :=
  ⟨hp.join (Q := ⟨x, E.lo x⟩) hc.1 ht, hp.join (Q := ⟨x, E.hi x⟩) hc.2 ht⟩

private theorem bounds_of_sandwich {l h : ℚ} (ord : l ≤ h)
    (low : P.z - M * |x - P.x| < l) (high : h < P.z + M * |x - P.x|) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem Block.Covers.from_start {l h : ℚ} (cov : F.Covers x l h)
    (hs : ∀ w ∈ F.T.lines, |w.slope| < M) (ha : F.A = .pt P) (hx : P.x < x) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  apply bounds_of_sandwich cov.ordered
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.lower.sign w.slope <
        Bend.lower.sign (through P (-M)).slope := neg_lt_neg (abs_lt.mp (hs w hw)).1
    have hc := (F.shape.clear_from_left (v := through P (-M)) (d := .lower)
      (by simp [ha]) hh).1
    have := cov.low _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_pos (sub_pos.mpr hx)]
    linarith
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.upper.sign w.slope <
        Bend.upper.sign (through P M).slope := (abs_lt.mp (hs w hw)).2
    have hc := (F.shape.clear_from_left (v := through P M) (d := .upper)
      (by simp [ha]) hh).1
    have := cov.high _ (fun h => (hh _ h).false) hc
    rwa [height_through, ← abs_of_pos (sub_pos.mpr hx)] at this

theorem Block.Covers.from_finish {l h : ℚ} (cov : F.Covers x l h)
    (hs : ∀ w ∈ F.T.lines, |w.slope| < M) (hb : F.B = .pt P) (hx : x < P.x) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  apply bounds_of_sandwich cov.ordered
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.lower.sign (through P M).slope <
        Bend.lower.sign w.slope := neg_lt_neg (abs_lt.mp (hs w hw)).2
    have hc := (F.shape.clear_from_right (v := through P M) (d := .lower)
      (by simp [hb]) hh).1
    have := cov.low _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.upper.sign (through P (-M)).slope <
        Bend.upper.sign w.slope := (abs_lt.mp (hs w hw)).1
    have hc := (F.shape.clear_from_right (v := through P (-M)) (d := .upper)
      (by simp [hb]) hh).1
    have := cov.high _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith

/-- A trace on an open interval. We can replace the band outside the
interval provided both endpoint cones continue to contain it. -/
structure Span (S : Finset Wire) (k : ℕ) (M : ℚ) (A B : Tip) (a b : ℕ) : Prop where
  room : ∃ t, Inside A B t
  ends : ∀ P Q, A = .pt P → B = .pt Q → Near M P Q
  band : ∃ E : Band,
    (∀ t, Inside A B t → ∀ P, A = .pt P ∨ B = .pt P → E.Bounded M P t) ∧
    ∀ E' : Band,
      (∀ t, Inside A B t → E'.lo t = E.lo t ∧ E'.hi t = E.hi t) →
      (∀ P, A = .pt P ∨ B = .pt P → ∀ t, E'.Bounded M P t) →
      ∃ n, Trace S k E' {t | Inside A B t} a b n

theorem Block.span (hp : F.Protected S) (hw : F.Width k)
    (hs : ∀ w ∈ S, |w.slope| < M) : Span S k M F.A F.B (F.rank S) (F.rank S) := by
  have hm (w) (hw : w ∈ F.T.lines) := hs w (hp.subset hw)
  refine ⟨F.shape.room, ?_, ?_⟩
  · intro P Q ha hb
    have h₁ := F.shape.start
    have h₂ := F.shape.finish
    rw [ha] at h₁
    rw [hb] at h₂
    have he : Q.z - P.z = F.T.root.slope * (Q.x - P.x) := by
      rw [← show height Q.x F.T.root = Q.z from h₂, ← show height P.x F.T.root = P.z from h₁]
      unfold height
      ring
    unfold Near
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm _ F.shape.root_mem).le (abs_nonneg _)
  · choose! l h ht using (fun t (ht : Inside F.A F.B t) => slice hw hp ht)
    refine ⟨⟨l, h⟩, ?_, ?_⟩
    · intro t h' P he
      rcases he with ha | hb
      · have hb := h'.1
        rw [ha] at hb
        exact (ht t h').1.from_start hm ha hb
      · have ha := h'.2
        rw [hb] at ha
        exact (ht t h').1.from_finish hm hb ha
    · intro E' he _
      refine ⟨0, .block ?_⟩
      intro t ht'
      rw [(he t ht').1, (he t ht').2]
      exact (ht t ht').2

private theorem tip_position (hl : ∃ t, Inside A (.pt C) t) (hr : ∃ t, Inside (.pt C) B t) :
    Inside A B C.x := by
  obtain ⟨_, ha, hx⟩ := hl
  obtain ⟨_, hy, hb⟩ := hr
  exact ⟨ha.mono (Tip.after_pt.mp hx).le, hb.mono (Tip.before_pt.mp hy).le⟩

private theorem pin_middle (pos : Inside A B C.x)
    (left : ∀ P, A = .pt P → Near M P C) (right : ∀ Q, B = .pt Q → Near M C Q)
    (ext : ∀ P, A = .pt P ∨ B = .pt P → ∀ t, E.Bounded M P t)
    (mid : ∀ t, Inside A B t → E.Bounded M C t) : ∀ t, E.Bounded M C t := by
  intro t
  by_cases ha : A.Before t
  · by_cases hb : B.After t
    · exact mid t ⟨ha, hb⟩
    cases B with
    | left => exact pos.2.elim
    | pt P =>
      exact (ext P (.inr rfl) t).extend (right P rfl)
        (.inl ⟨(Tip.after_pt.mp pos.2).le, le_of_not_gt hb⟩)
    | right => exact (hb trivial).elim
  · cases A with
    | left => exact (ha trivial).elim
    | pt P =>
      exact (ext P (.inl rfl) t).extend (left P rfl).symm
        (.inr ⟨le_of_not_gt ha, (Tip.before_pt.mp pos.1).le⟩)
    | right => exact pos.1.elim

def Band.splice (L R : Band) (C : Point) : Band where
  lo t := if t < C.x then L.lo t else if C.x < t then R.lo t else C.z
  hi t := if t < C.x then L.hi t else if C.x < t then R.hi t else C.z

theorem Span.join (L : Span S k M A (.pt C) a b) (R : Span S k M (.pt C) B c d)
    (j : Junction S k b c C.x C.z) : Span S k M A B a d := by
  have pos := tip_position L.room R.room
  have left (P) (ha : A = .pt P) := L.ends P C ha rfl
  have right (P) (hb : B = .pt P) := R.ends C P rfl hb
  have le (P) (ha : A = .pt P) : P.x ≤ C.x :=
    (Tip.before_pt.mp (ha ▸ pos.1)).le
  have ge (Q) (hb : B = .pt Q) : C.x ≤ Q.x :=
    (Tip.after_pt.mp (hb ▸ pos.2)).le
  refine ⟨⟨C.x, pos⟩, fun P Q ha hb =>
    (left P ha).join (right Q hb) (.inl ⟨le P ha, ge Q hb⟩), ?_⟩
  obtain ⟨EL, hL, trL⟩ := L.band
  obtain ⟨ER, hR, trR⟩ := R.band
  let E := EL.splice ER C
  have el (t) (ht : t < C.x) : E.lo t = EL.lo t ∧ E.hi t = EL.hi t := by
    simp [E, Band.splice, ht]
  have er (t) (ht : C.x < t) : E.lo t = ER.lo t ∧ E.hi t = ER.hi t := by
    simp [E, Band.splice, ht, ht.not_gt]
  have leftBound (t) (ht : Inside A B t) (h : t < C.x)
      (P) (hp : A = .pt P ∨ Tip.pt C = .pt P) : E.Bounded M P t := by
    unfold Band.Bounded
    rw [(el t h).1, (el t h).2]
    exact hL t ⟨ht.1, h⟩ P hp
  have rightBound (t) (ht : Inside A B t) (h : C.x < t)
      (P) (hp : Tip.pt C = .pt P ∨ B = .pt P) : E.Bounded M P t := by
    unfold Band.Bounded
    rw [(er t h).1, (er t h).2]
    exact hR t ⟨h, ht.2⟩ P hp
  have atC (t) (ht : Inside A B t) : E.Bounded M C t := by
    rcases lt_trichotomy t C.x with h | h | h
    · exact leftBound t ht h C (.inr rfl)
    · simp [E, Band.splice, Band.Bounded, h]
    · exact rightBound t ht h C (.inl rfl)
  refine ⟨E, ?_, ?_⟩
  · intro t ht P hp
    rcases hp with ha | hb
    · rcases lt_or_ge t C.x with h | h
      · exact leftBound t ht h P (.inl ha)
      · exact (atC t ht).extend (left P ha) (.inl ⟨le P ha, h⟩)
    · rcases lt_or_ge C.x t with h | h
      · exact rightBound t ht h P (.inr hb)
      · exact (atC t ht).extend (right P hb).symm (.inr ⟨h, ge P hb⟩)
  · intro E' he ext
    have bound : ∀ t, E'.Bounded M C t := by
      apply pin_middle pos left right ext
      intro t ht
      unfold Band.Bounded
      rw [(he t ht).1, (he t ht).2]
      exact atC t ht
    have hC (P : Point) (heq : Tip.pt C = .pt P) (t : ℚ) : E'.Bounded M P t := by
      have hh := Tip.pt.inj heq
      subst P
      exact bound t
    obtain ⟨i, ti⟩ := trL E' (by
      intro t ht
      have h := Tip.after_pt.mp ht.2
      have he' := he t ⟨ht.1, pos.2.mono h.le⟩
      exact ⟨he'.1.trans (el _ h).1, he'.2.trans (el _ h).2⟩)
      (fun P hp => hp.elim (fun h => ext P (.inl h)) (hC P))
    obtain ⟨j', tj⟩ := trR E' (by
      intro t ht
      have h := Tip.before_pt.mp ht.1
      have he' := he t ⟨pos.1.mono h.le, ht.2⟩
      exact ⟨he'.1.trans (er _ h).1, he'.2.trans (er _ h).2⟩)
      (fun P hp => hp.elim (hC P) (fun h => ext P (.inr h)))
    have e₁ : {y : ℚ | Inside A B y ∧ y < C.x} = {y | Inside A (.pt C) y} := by
      ext t
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, pos.2.mono (Tip.after_pt.mp h.2).le⟩, h.2⟩⟩
    have e₂ : {y : ℚ | Inside A B y ∧ C.x < y} = {y | Inside (.pt C) B y} := by
      ext t
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨pos.1.mono (Tip.before_pt.mp h.1).le, h.2⟩, h.1⟩⟩
    rw [← e₁] at ti
    rw [← e₂] at tj
    exact ⟨_, Trace.join (D := {t | Inside A B t}) pos ⟨M, bound⟩ j ti tj⟩

end Unbalanced
