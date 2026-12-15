module

public import Unbalanced.Dyadic

/-!
# Splitting a block with prescribed incidences

The prescription is indexed from zero in midpoint order. It may be a
fixed slope or a slope to a target, as seen from the current vertex. We
only compare two prescriptions at the *same* vertex. The right child's
line keeps the new vertex in the allowed region.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A slope, or the slope to a target, evaluated at a vertex. -/
abbrev Aim := ℕ → Point → ℚ

/-- Conditions for splitting inside a region `D` with indices in `[i,j)`. -/
structure Plan (d : Bend) (D : Point → Prop) (f : Aim) (i j : ℕ) : Prop where
  ordered : ∀ P, D P → ∀ a b, i ≤ a → a < b → b < j →
    d.sign (f b P) < d.sign (f a P)
  consistent : ∀ a, i ≤ a → a < j → ∀ P Q, D P → D Q →
    height Q.x (through P (f a P)) = Q.z → f a P = f a Q
  stays : ∀ a, i ≤ a → a < j → ∀ P Q C, D P → D Q → P.x < C.x → C.x < Q.x →
    height C.x (through Q (f a Q)) = C.z → D C

variable {d : Bend} {D : Point → Prop} {f : Aim} {i j n : ℕ} {P Q C : Point}

theorem Plan.restrict (h : Plan d D f i j) {a b : ℕ} (ha : i ≤ a) (hb : b ≤ j) :
    Plan d D f a b where
  ordered P hp l r hl hlr hr := h.ordered P hp l r (ha.trans hl) hlr (hr.trans_le hb)
  consistent t ht ht' := h.consistent t (ha.trans ht) (ht'.trans_le hb)
  stays t ht ht' := h.stays t (ha.trans ht) (ht'.trans_le hb)

theorem Plan.antitone (h : Plan d D f i j) (hp : D P) {a b : ℕ}
    (ha : i ≤ a) (hab : a ≤ b) (hb : b < j) : d.sign (f b P) ≤ d.sign (f a P) := by
  rcases hab.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact (h.ordered P hp a b ha hl hb).le

/-- The two prescribed lines intersect strictly between the endpoints
when the slopes straddle the full secant. -/
theorem split_between {l r : ℚ} (ht : P.x < Q.x)
    (hl : d.sign (secant P Q) < d.sign l) (hr : d.sign r < d.sign (secant P Q)) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧
      height C.x (through P l) = C.z ∧ height C.x (through Q r) = C.z := by
  have hn : l ≠ r := fun he => (hr.trans hl).ne (by rw [he])
  let t := meetTime (through P l) (through Q r)
  have he : height t (through P l) = height t (through Q r) := by
    have hmul : t * (l - r) = (through Q r).intercept - (through P l).intercept :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    simp only [height, slope_through]
    linarith
  have e : secant P Q * (Q.x - P.x) = Q.z - P.z :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  have h₁ : (l - r) * (t - P.x) = (secant P Q - r) * (Q.x - P.x) := by
    rw [height_through, height_through] at he
    linarith
  have h₂ : (l - r) * (Q.x - t) = (l - secant P Q) * (Q.x - P.x) := by linarith
  refine ⟨⟨t, height t (through P l)⟩, ?_, ?_, rfl, he.symm⟩
  · change P.x < t
    cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hl hr
    · exact sub_pos.mp (pos_of_mul_pos_right (h₁.symm ▸
        mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)) (sub_pos.mpr (hr.trans hl)).le)
    · by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl.trans hr).le)
        (sub_nonpos.mpr h), mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr ht)]
  · change t < Q.x
    cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hl hr
    · by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hr.trans hl)).le
        (sub_nonpos.mpr h), mul_pos (sub_pos.mpr hl) (sub_pos.mpr ht)]
    · by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl.trans hr).le)
        (sub_nonpos.mpr h), mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr ht)]

/-- `i` is the index of the first chord of a subtree, and `n` its width. -/
def mid (i n : ℕ) := i + chords (n - 1)

theorem mid_bounds (i : ℕ) (hn : 0 < n) :
    i ≤ mid i n ∧ mid i n < i + chords n := by
  cases n with
  | zero => omega
  | succ n => simp only [mid, Nat.add_sub_cancel, chords_succ]; omega

/-- The assignments of chord indices are injective. This is needed
when the prescribed targets are anchors on the temporary line. -/
def Assigned (D : Point → Prop) (f : Aim) (i j : ℕ) (W : Finset Wire) : Prop :=
  ∃ idx : Wire → ℕ, Set.InjOn idx W ∧ ∀ w ∈ W, i ≤ idx w ∧ idx w < j ∧
    ∃ P, D P ∧ w = through P (f (idx w) P)

theorem Assigned.union {m : ℕ} {U V : Finset Wire} (h : Assigned D f i m U)
    (h' : Assigned D f m j V) (him : i ≤ m) (hmj : m ≤ j) : Assigned D f i j (U ∪ V) := by
  obtain ⟨l, hl, hL⟩ := h
  obtain ⟨r, hr, hR⟩ := h'
  let a := fun w => if w ∈ U then l w else r w
  refine ⟨a, ?_, ?_⟩
  · intro p hp q hq he
    change p ∈ U ∪ V at hp
    change q ∈ U ∪ V at hq
    by_cases h₁ : p ∈ U <;> by_cases h₂ : q ∈ U <;> simp only [a, h₁, h₂, ↓reduceIte] at he
    · exact hl h₁ h₂ he
    · exact ((hL p h₁).2.1.not_ge (he.symm ▸ (hR q ((mem_union.mp hq).resolve_left h₂)).1)).elim
    · exact ((hL q h₂).2.1.not_ge (he ▸ (hR p ((mem_union.mp hp).resolve_left h₁)).1)).elim
    · exact hr ((mem_union.mp hp).resolve_left h₁) ((mem_union.mp hq).resolve_left h₂) he
  · intro w hw
    by_cases h : w ∈ U
    · obtain ⟨hi, hm, hv⟩ := hL _ h
      simpa [a, h] using And.intro hi (And.intro (hm.trans_le hmj) hv)
    · obtain ⟨hm, hj, hv⟩ := hR _ ((mem_union.mp hw).resolve_left h)
      simpa [a, h] using And.intro (him.trans hm) (And.intro hj hv)

theorem Assigned.one (hp : D P) (i : ℕ) :
    Assigned D f i (i + 1) {through P (f i P)} := by
  refine ⟨fun _ => i, ?_, ?_⟩
  · intro p hp q hq _
    exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
  · intro w hw
    exact ⟨le_rfl, Nat.lt_succ_self _, P, hp, mem_singleton.mp hw⟩

/-- A realized block. The extremal slopes occur at the first and last
unit chords, and all its vertices stay in the prescribed region. -/
structure Built (d : Bend) (D : Point → Prop) (f : Aim) (i n : ℕ) (P Q : Point) (T : Tree) :
    Prop where
  shape : Dyadic d n (.pt P) (.pt Q) T
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f i (i + chords n) T.lines
  slopes : ∀ w ∈ T.lines,
    d.sign (f (i + chords n - 1) Q) ≤ d.sign w.slope ∧ d.sign w.slope ≤ d.sign (f i P)

/-- Splitting lemma with either slope or target prescriptions. -/
theorem Plan.build (hn : 0 < n) (plan : Plan d D f i (i + chords n))
    (hP : D P) (hQ : D Q) (ht : P.x < Q.x) (root : secant P Q = f (mid i n) P) :
    ∃ T : Tree, Built d D f i n P Q T := by
  induction n generalizing i P Q with
  | zero => omega
  | succ n ih =>
    have hr : height Q.x (through P (f (mid i (n + 1)) P)) = Q.z := by
      rw [← root]
      exact chord_right ht.ne
    have hr' := plan.consistent _ (mid_bounds i hn).1 (mid_bounds i hn).2 P Q hP hQ hr
    cases Nat.eq_zero_or_pos n with
    | inl he =>
      subst n
      have hm : mid i 1 = i := rfl
      have hc : chords 1 = 1 := rfl
      rw [hm] at hr hr'
      refine ⟨Tree.leaf (through P (f i P)), ?_⟩
      refine ⟨.leaf ⟨P, .inl rfl⟩ ?_ (height_through_self _ _) hr, by simp [Tree.leaf],
        Assigned.one hP i, ?_⟩
      · obtain ⟨x, hx, hx'⟩ := exists_between ht
        exact ⟨x, hx, hx'⟩
      · intro w hw
        have he : w = through P (f i P) := mem_singleton.mp hw
        simp [he, hc, hr']
    | inr h =>
      let m := i + chords n
      have he : mid i (n + 1) = m := rfl
      have he' : i + chords (n + 1) = m + 1 + chords n := by
        dsimp [m]; rw [chords_succ]; omega
      rw [he] at root hr hr'
      rw [he'] at plan
      have hl := mid_bounds i h
      have hrs := mid_bounds (m + 1) h
      have hli : i ≤ m := Nat.le_add_right _ _
      have hfi : mid i n < m := hl.2
      have hri : m < mid (m + 1) n := hrs.1
      have hsl := plan.ordered P hP _ _ hl.1 hfi (by omega)
      have hsr := plan.ordered Q hQ _ _ hli hri hrs.2
      obtain ⟨C, hpc, hcq, e₁, e₂⟩ := split_between ht (root ▸ hsl)
        (show d.sign (f (mid (m + 1) n) Q) < d.sign (secant P Q) by rw [root, hr']; exact hsr)
      have hC := plan.stays _ (by omega) hrs.2 P Q C hP hQ hpc hcq e₂
      have sl := secant_eq hpc.ne (height_through_self _ _) e₁
      have sr := secant_eq hcq.ne e₂ (height_through_self _ _)
      rw [slope_through] at sl sr
      rw [plan.consistent _ (by omega) hrs.2 Q C hQ hC e₂] at sr
      obtain ⟨L, hL⟩ := ih h (plan.restrict (a := i) le_rfl (by omega)) hP hC hpc sl
      obtain ⟨R, hR⟩ := ih h (plan.restrict (a := m + 1) (by omega) le_rfl) hC hQ hcq sr
      have hsep := plan.ordered C hC (m - 1) (m + 1) (by omega) (by omega) (by omega)
      have ho (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
          d.sign r.slope < d.sign l.slope :=
        lt_of_le_of_lt (hR.slopes r hr).2 (hsep.trans_le (hL.slopes l hl).1)
      let w := through P (f m P)
      refine ⟨Tree.fork C w L R, .fork ⟨P, .inl rfl⟩ (height_through_self _ _) hr
        hL.shape hR.shape ho, ?_, ?_, ?_⟩
      · intro V hv
        rcases mem_insert.mp hv with rfl | hv
        · exact hC
        exact (mem_union.mp hv).elim (hL.inside V) (hR.inside V)
      · rw [he']
        have htags := (hL.tags.union (Assigned.one (f := f) hP m) hli (by omega)).union
          hR.tags (by omega) (by omega)
        simpa only [Tree.fork, w, union_assoc, singleton_union, union_insert] using htags
      · intro v hv
        rw [he']
        rcases mem_insert.mp hv with rfl | hv
        · change _ ≤ d.sign (f m P) ∧ d.sign (f m P) ≤ _
          constructor
          · rw [hr']
            exact plan.antitone hQ hli (by omega) (by omega)
          · exact plan.antitone hP le_rfl hli (by omega)
        rcases mem_union.mp hv with hv | hv
        · exact ⟨(ho _ hv _ hR.shape.root_mem).le.trans' (hR.slopes _ hR.shape.root_mem).1,
            (hL.slopes v hv).2⟩
        · exact ⟨(hR.slopes v hv).1, (ho _ hL.shape.root_mem _ hv).le.trans
            (hL.slopes _ hL.shape.root_mem).2⟩

/-- The two halves of a cell may be prescribed independently. A cell
has no chord joining its extreme endpoints. -/
theorem Plan.cell (hn : 0 < n) (plan : Plan d D f i (i + J n))
    (hP : D P) (hQ : D Q) (ht : P.x < Q.x)
    (hl : d.sign (secant P Q) < d.sign (f (mid i n) P))
    (hr : d.sign (f (mid (i + chords n) n) Q) < d.sign (secant P Q)) :
    ∃ (C : Point) (L R : Tree), P.x < C.x ∧ C.x < Q.x ∧ D C ∧
      Built d D f i n P C L ∧ Built d D f (i + chords n) n C Q R ∧
      (∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) ∧
      Assigned D f i (i + J n) (L.lines ∪ R.lines) := by
  obtain ⟨C, h₁, h₂, e₁, e₂⟩ := split_between ht hl hr
  have he : i + J n = i + chords n + chords n := by unfold J; omega
  have hm := mid_bounds (i + chords n) hn
  have hm' := mid_bounds i hn
  have hC := plan.stays _ (by omega) (by rw [he]; exact hm.2) P Q C hP hQ h₁ h₂ e₂
  have sl := secant_eq h₁.ne (height_through_self _ _) e₁
  have sr := secant_eq h₂.ne e₂ (height_through_self _ _)
  rw [slope_through] at sl sr
  rw [plan.consistent _ (by omega) (by omega) Q C hQ hC e₂] at sr
  obtain ⟨L, hL⟩ := (plan.restrict (a := i) le_rfl (by omega)).build hn hP hC h₁ sl
  obtain ⟨R, hR⟩ := (plan.restrict (a := i + chords n) (by omega) he.ge).build hn hC hQ h₂ sr
  have hsep := plan.ordered C hC (i + chords n - 1) (i + chords n) (by omega) (by omega) (by omega)
  refine ⟨C, L, R, h₁, h₂, hC, hL, hR, ?_, ?_⟩
  · intro l hl r hr
    exact lt_of_le_of_lt (hR.slopes r hr).2 (hsep.trans_le (hL.slopes l hl).1)
  · rw [he]
    exact hL.tags.union hR.tags (by omega) (by omega)

theorem Plan.slopes {a : ℕ → ℚ} (ho : ∀ l r, i ≤ l → l < r → r < j →
    d.sign (a r) < d.sign (a l)) : Plan d (fun _ => True) (fun l _ => a l) i j where
  ordered _ _ := ho
  consistent _ _ _ _ _ _ _ _ := rfl
  stays _ _ _ _ _ _ _ _ _ _ _ := trivial

end Unbalanced
