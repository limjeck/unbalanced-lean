module

public import Unbalanced.StepGeometry

/-!
# Filling upper arcs with cells

The interior sites need only form a finite strictly concave set. We
choose disjoint slope intervals around consecutive secants and realize
a complete upper cell in each interval.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- An upper arc of width k whose slopes all lie in the open interval
`(l,h)`. The upper arcs used in the array step have finite endpoints. -/
structure Arc (k : ℕ) (l h : ℚ) (P Q : Point) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt Q
  curved : T.Curved .upper
  widths : T.Widths k
  slopes : ∀ w ∈ T.lines, l < w.slope ∧ w.slope < h

namespace Arc

variable {k : ℕ} {l h m : ℚ} {P Q C : Point} {T L R : Chain}

theorem fits (a : Arc k l h P Q T) : T.Fits k := a.curved.fits a.widths

theorem time (a : Arc k l h P Q T) : P.x < Q.x := by
  obtain ⟨_, h₁, h₂⟩ := a.fits.room
  rw [a.start, Tip.before_pt] at h₁
  rw [a.finish, Tip.after_pt] at h₂
  exact h₁.trans h₂

theorem widen (a : Arc k l h P Q T) {l' h' : ℚ} (hl : l' ≤ l) (hh : h ≤ h') :
    Arc k l' h' P Q T :=
  ⟨a.start, a.finish, a.curved, a.widths, fun w hw =>
    ⟨hl.trans_lt (a.slopes w hw).1, (a.slopes w hw).2.trans_le hh⟩⟩

theorem cat (a : Arc k m h P C L) (b : Arc k l m C Q R) :
    Arc k l h P Q (.cat L C R) := by
  have hm := a.slopes _ L.first_root
  have hm' := b.slopes _ R.first_root
  have hm₁ := hm.1.trans hm.2
  have hm₂ := hm'.1.trans hm'.2
  refine ⟨a.start, b.finish, .cat a.curved b.curved a.finish b.start
    (fun u hu v hv => (b.slopes v hv).2.trans (a.slopes u hu).1), ⟨a.widths, b.widths⟩, ?_⟩
  intro w hw
  exact (mem_union.mp hw).elim ((a.widen hm₂.le le_rfl).slopes w)
    ((b.widen le_rfl hm₁.le).slopes w)

private def prescription (l m h : ℚ) (k i : ℕ) : ℚ :=
  if i < chords k then -slot (-h) (-m) (chords k) i
  else -slot (-m) (-l) (chords k) (i - chords k)

private lemma prescribed (hl : l < m) (hh : m < h) (k : ℕ) :
    (∀ i < chords k, m < prescription l m h k i ∧ prescription l m h k i < h) ∧
    (∀ i, chords k ≤ i → i < J k → l < prescription l m h k i ∧ prescription l m h k i < m) ∧
    (∀ i j, i < j → j < J k → prescription l m h k j < prescription l m h k i) := by
  have h₁ (i) (hi : i < chords k) :
      m < prescription l m h k i ∧ prescription l m h k i < h := by
    have := slot_mem (neg_lt_neg hh) hi
    simp only [prescription, hi, ↓reduceIte]
    constructor <;> linarith
  have h₂ (i) (hi : chords k ≤ i) (hi' : i < J k) :
      l < prescription l m h k i ∧ prescription l m h k i < m := by
    have := slot_mem (neg_lt_neg hl) (show i - chords k < chords k by unfold J at hi'; omega)
    simp only [prescription, not_lt.mpr hi, ↓reduceIte]
    constructor <;> linarith
  refine ⟨h₁, h₂, ?_⟩
  intro i j hij hj
  by_cases hj' : j < chords k
  · simp only [prescription, hj', hij.trans hj', ↓reduceIte, neg_lt_neg_iff]
    exact slot_strict (neg_lt_neg hh) hij
  by_cases hi : i < chords k
  · exact (h₂ _ (by omega) hj).2.trans (h₁ i hi).1
  simp only [prescription, hi, hj', ↓reduceIte, neg_lt_neg_iff]
  exact slot_strict (neg_lt_neg hl) (by omega)

/-- A full cell between two fixed sites. There is no chord between
the two endpoints, even if a different wire uses their secant. -/
theorem cell (hk : 0 < k) (ht : P.x < Q.x) (hl : l < secant P Q) (hh : secant P Q < h) :
    ∃ T : Chain, Arc k l h P Q T ∧ T.lines.card = J k := by
  let f := prescription l (secant P Q) h k
  obtain ⟨h₁, h₂, h₃⟩ := prescribed hl hh k
  have plan : Plan .upper (fun _ => True) (fun i _ => f i) 0 (0 + J k) :=
    Plan.slopes fun i j _ hij hj => h₃ i j hij (by omega)
  have hml := mid_bounds 0 hk
  have hmr := mid_bounds (0 + chords k) hk
  have he : J k = 2 * chords k := rfl
  obtain ⟨C, L, R, hpc, hcq, _, hL, hR, ho, ha⟩ :=
    plan.cell hk trivial trivial ht (h₁ (mid 0 k) (by omega)).1
      (h₂ (mid (0 + chords k) k) (by omega) (by omega)).2
  let A : Block := ⟨.pt P, .pt C, .upper, k, L, hL.shape⟩
  let B : Block := ⟨.pt C, .pt Q, .upper, k, R, hR.shape⟩
  have hcurve : Chain.Curved .upper (.cat (.one A) C (.one B)) :=
    .cat (.one rfl) (.one rfl) rfl rfl ho
  refine ⟨.cat (.one A) C (.one B), ⟨rfl, rfl, hcurve, ⟨.inl rfl, .inl rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨idx, _, hp⟩ := ha
    intro w hw
    obtain ⟨_, hi, V, _, hev⟩ := hp w hw
    have hwe : w.slope = f (idx w) := congrArg Wire.slope hev
    rw [hwe]
    rcases lt_or_ge (idx w) (chords k) with hc | hc
    · exact ⟨hl.trans (h₁ _ hc).1, (h₁ _ hc).2⟩
    · obtain ⟨h₄, h₅⟩ := h₂ _ hc (by omega)
      exact ⟨h₄, h₅.trans hh⟩
  · rw [Chain.lines, card_union_of_disjoint hcurve.disjoint]
    change L.lines.card + R.lines.card = J k
    rw [hL.shape.card, hR.shape.card, J, two_mul]

end Arc

/-- Three-point version of strict concavity of a finite graph. -/
structure ConcaveSites (l h : ℚ) (V : Finset Point) : Prop where
  times : Set.InjOn Point.x V
  slopes : ∀ P ∈ V, ∀ Q ∈ V, P.x < Q.x → l < secant P Q ∧ secant P Q < h
  bend : ∀ P ∈ V, ∀ Q ∈ V, ∀ R ∈ V, P.x < Q.x → Q.x < R.x → secant Q R < secant P Q

namespace ConcaveSites

variable {l h : ℚ} {V W : Finset Point} {P Q : Point} {k : ℕ}

theorem restrict (hv : ConcaveSites l h V) (hs : W ⊆ V) : ConcaveSites l h W :=
  ⟨hv.times.mono hs, fun _ hp _ hq => hv.slopes _ (hs hp) _ (hs hq),
    fun _ hp _ hq _ hr => hv.bend _ (hs hp) _ (hs hq) _ (hs hr)⟩

private theorem next_slope {C : Point} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hc : C ∈ V) (ht : P.x < C.x)
    (hw : W ⊆ V) (hn : W.Nonempty) (hx : ∀ X ∈ W, C.x < X.x) :
    ∃ m : ℚ, m < secant P C ∧ ConcaveSites l m (insert C W) := by
  obtain ⟨X, hX, hmax⟩ := W.exists_max_image (secant C) hn
  obtain ⟨m, hm, hm'⟩ := exists_between (hv.bend _ hp _ hc _ (hw hX) ht (hx _ hX))
  have sub : insert C W ⊆ V := insert_subset hc hw
  have hh := hv.restrict sub
  refine ⟨m, hm', hh.times, ?_, hh.bend⟩
  intro A hA B hB hab
  refine ⟨(hh.slopes A hA B hB hab).1, ?_⟩
  have hB' : B ∈ W := by
    rcases mem_insert.mp hB with rfl | hb
    · rcases mem_insert.mp hA with rfl | ha
      · exact hab.false.elim
      · exact (hab.not_gt (hx _ ha)).elim
    · exact hb
  rcases mem_insert.mp hA with rfl | ha
  · exact (hmax _ hB').trans_lt hm
  · exact (hv.bend _ hc _ (hw ha) _ (hw hB') (hx _ ha) hab).trans
      ((hmax _ ha).trans_lt hm)

/-- Every designated interior point becomes a junction. -/
theorem fill (hk : 0 < k) (ht : P.x < Q.x) (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x) :
    ∃ T : Chain, Arc k l h P Q T ∧ V ⊆ T.joints ∧ T.lines.card = (V.card + 1) * J k := by
  induction V using Finset.strongInductionOn generalizing P h with
  | _ V ih =>
    have hp : P ∈ insert P (insert Q V) := mem_insert_self _ _
    have hq : Q ∈ insert P (insert Q V) := mem_insert_of_mem (mem_insert_self _ _)
    rcases V.eq_empty_or_nonempty with hem | hn
    · obtain ⟨hl, hh⟩ := hv.slopes _ hp _ hq ht
      obtain ⟨T, ha, hc⟩ := Arc.cell hk ht hl hh
      subst V
      exact ⟨T, ha, empty_subset _, by simpa using hc⟩
    obtain ⟨C, hc, hmin⟩ := V.exists_min_image Point.x hn
    have hc' : C ∈ insert P (insert Q V) := mem_insert_of_mem (mem_insert_of_mem hc)
    have hpc := (hx C hc).1
    have hcq := (hx C hc).2
    have he (X) (hX : X ∈ V.erase C) : C.x < X.x := by
      obtain ⟨hne, hX⟩ := mem_erase.mp hX
      exact (hmin _ hX).lt_of_ne (fun h => hne (hv.times (mem_insert_of_mem
        (mem_insert_of_mem hX)) hc' h.symm))
    have hsub : insert Q (V.erase C) ⊆ insert P (insert Q V) :=
      (insert_subset_insert Q (erase_subset _ _)).trans (subset_insert _ _)
    obtain ⟨m, hm, hsites⟩ := hv.next_slope hp hc' hpc hsub (insert_nonempty _ _)
      (by
        intro X hX
        rcases mem_insert.mp hX with rfl | hX
        · exact hcq
        · exact he _ hX)
    obtain ⟨L, hl, hcard⟩ := Arc.cell hk hpc hm (hv.slopes _ hp _ hc' hpc).2
    obtain ⟨R, hr, hR, hcard'⟩ := ih (V.erase C) (erase_ssubset hc) hcq hsites
      (fun X hX => ⟨he X hX, (hx _ (mem_of_mem_erase hX)).2⟩)
    have hcat := hl.cat hr
    refine ⟨.cat L C R, hcat, ?_, ?_⟩
    · intro X hX
      by_cases h : X = C
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_union_right _ (hR (mem_erase.mpr ⟨h, hX⟩)))
    · rw [Chain.lines, card_union_of_disjoint hcat.curved.disjoint, hcard, hcard',
        card_erase_add_one hc]
      ring

end ConcaveSites

end Unbalanced
