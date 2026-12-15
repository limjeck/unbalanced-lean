module

public import Unbalanced.Entries
public import Unbalanced.Convex

/-!
# The complete lower chain

The construction first chooses all the crossing sites by going backwards.
It then fills every narrow block by aiming at sources in reverse order.
The initial cell has exceptional entries. Its other wires and every
narrow chord are indexed injectively by sources.
-/

@[expose] public section

namespace Unbalanced

open Finset

theorem Strip.Stops.increasing_on {s : Strip} {a : ℚ} {K : Point} {u p : ℕ → Point}
    {M : ℕ} (h : s.Stops a K u M p) {i j : ℕ} (hij : i < j) (hj : j ≤ M) :
    (p i).x < (p j).x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | h'
    · exact h.increasing _ hj
    · exact (ih h' (by omega)).trans (h.increasing _ hj)

/-- Inputs to the backwards construction expressed by strict strip
and slope inequalities. Here `P` is the point called W₁ in the paper. -/
structure LowerData (s : Strip) (k M : ℕ) (u : ℕ → Point) (e : ℕ → ℚ)
    (P K : Point) (a : ℚ) (F : Finset Wire) : Prop where
  width : 3 ≤ k
  blocks : 0 < M
  enough : F.card ≤ M
  start : 1 / 2 ≤ P.x
  before : P.x < a
  finish : s.Region K
  room : a < K.x
  sources : s.Sources u 0 (J k - k + M * g k)
  entries : ∀ i, i + 1 < k → e i < e (i + 1)
  gap : ∀ i < k, e i < s.ρ - 8 * s.τ
  straddle : ∀ C, s.Region C → a < C.x → C.x ≤ K.x →
    e (k - 1) < secant P C ∧ secant P C < s.ρ - 8 * s.τ
  pending : ∀ w ∈ F, s.Pending a K w
  above : ∀ w ∈ F, w.slope < s.ρ - 8 * s.τ → P.z ≤ height P.x w

/-- A convex chain with its new sources, special entries and contacts. -/
structure LowerChain (s : Strip) (k M : ℕ) (u : ℕ → Point) (e : ℕ → ℚ)
    (P K : Point) (F : Finset Wire) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt K
  curved : T.Curved .lower
  widths : T.Widths k
  first : T.first.n = k
  inside : ∀ C ∈ T.inner, s.Region C
  tags : Assigned s.Region (Strip.aim u) 0 (J k - k + M * g k) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < k, v.slope = e i
  card : T.lines.card = J k + M * g k
  sites : ∃ V : Finset Point, V.card = M ∧ V ⊆ T.joints ∧ Set.InjOn Point.x V ∧
    ∀ w ∈ F, ∃ C ∈ V, height C.x w = C.z
  admits : ∀ w ∈ F, T.Admits w

namespace LowerData

variable {s : Strip} {P K : Point} {k M : ℕ} {a : ℚ} {u : ℕ → Point} {e : ℕ → ℚ}
  {F : Finset Wire}

theorem entryPlan (h : LowerData s k M u e P K a F) :
    EntryPlan .lower s.Region (Strip.aim u) e P k (J k - k + M * g k) := by
  refine ⟨h.sources.plan, fun i hi => neg_lt_neg (h.entries i hi), ?_, ?_⟩
  · intro Q hQ i hi j hj
    have hh := (abs_le.mp (Strip.slope_bound (h.sources.near j (Nat.zero_le _) hj) hQ)).1
    have hh' := h.gap i hi
    exact neg_lt_neg (show e i < secant (u j) Q by linarith)
  · intro Q C hq h₁ h₂ j hj he
    exact Strip.ray_stays (h.sources.near j (Nat.zero_le _) hj) hq
      (h.start.trans h₁.le) h₂.le he

/-- The selected rays produce a single ordered string, with a large
enough supply of distinct new sources. -/
private theorem right_part (h : LowerData s k M u e P K a F) :
    ∃ (C : Point) (R : Chain) (V : Finset Point),
      s.Region C ∧ a < C.x ∧ C.x < K.x ∧ R.start = .pt C ∧ R.finish = .pt K ∧
      R.Curved .lower ∧ R.Widths k ∧ (∀ X ∈ R.inner, s.Region X) ∧
      Assigned s.Region (Strip.aim u) (J k - k) (J k - k + M * g k) R.lines ∧
      (∀ w ∈ R.lines, Strip.aim u (J k - k) C ≤ w.slope) ∧
      R.lines.card = M * g k ∧ V.card = M ∧ V ⊆ insert C R.joints ∧ Set.InjOn Point.x V ∧
      (∀ w ∈ F, ∃ X ∈ V, height X.x w = X.z) := by
  have hs : s.Sources u (J k - k) (J k - k + M * g k) :=
    ⟨fun i _ hi => h.sources.near i (by omega) hi,
      fun i j _ hij hj => h.sources.order i j (by omega) hij hj⟩
  obtain ⟨p, R, hp, hr, hall⟩ := Strip.narrow h.width h.blocks hs h.finish
    (h.start.trans h.before.le) h.room h.pending h.enough
  have hlt : (p 0).x < K.x := by
    simpa only [hp.last] using hp.increasing_on h.blocks le_rfl
  have hinj : Set.InjOn (fun i => (p i).x) (range M) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with ht | ht | ht
    · exact ((hp.increasing_on ht hj'.le).ne he).elim
    · exact ht
    · exact ((hp.increasing_on ht hi'.le).ne he.symm).elim
  have hinj' : Set.InjOn p (range M) := fun _ hi _ hj he => hinj hi hj (congrArg Point.x he)
  refine ⟨p 0, R, (range M).image p, hp.region _ (by omega), hp.left _ (by omega), hlt,
    hr.start, by rw [hr.finish, hp.last], hr.curved, hr.widths, hr.inside,
    hr.tags, fun w hw => neg_le_neg_iff.mp (hr.slopes w hw).2, hr.card, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj', card_range]
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hr.joints i hi' (mem_range.mp hi))
  · intro X hX Y hY he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hY
    exact congrArg p (hinj hi hj he)
  · intro w hw
    obtain ⟨i, hi, he⟩ := hall w hw
    exact ⟨p i, mem_image_of_mem p (mem_range.mpr hi), he⟩

private theorem crossing {C : Point} {L R : Chain} (h : LowerData s k M u e P K a F)
    (hL : L.Curved .lower) (hwL : L.Widths k) (hwR : R.Fits k)
    (hP : L.start = .pt P) (hC : L.finish = .pt C) (hC' : R.start = .pt C)
    (hleft : ∀ v ∈ L.lines, v.slope ≤ s.ρ + 8 * s.τ)
    (hlast : s.ρ - 8 * s.τ ≤ L.last.T.root.slope)
    (hright : ∀ v ∈ R.lines, |v.slope - s.ρ| ≤ 8 * s.τ)
    {w : Wire} (hw : w ∈ F) (meet : ∃ X ∈ insert C R.joints, height X.x w = X.z) :
    (Chain.cat L C R).Admits w := by
  obtain ⟨X, hx, he⟩ := meet
  rcases h.pending w hw with ⟨hs, _, _⟩ | ⟨hs, _, _⟩
  · have hh (v) (hv : v ∈ R.lines) : Bend.lower.sign v.slope < Bend.lower.sign w.slope := by
      have := (abs_le.mp (hright v hv)).1
      exact neg_lt_neg (by linarith)
    have hR : R.Admits w ∧ C.z ≤ height C.x w := by
      rcases mem_insert.mp hx with rfl | hx
      · have hc := hwR.clear_from_left (w := w) (by rw [hC']; simp [he]) hh
        exact ⟨hc.1.admits hwR, he.ge⟩
      · obtain ⟨ha, he, _⟩ := hwR.crossing hx he hh
        rw [hC'] at he
        exact ⟨ha, (neg_lt_neg_iff.mp he).le⟩
    have hc := hL.clear_of_lower (w := w) hwL
      (by rw [hP]; exact h.above w hw hs) (by rw [hC]; exact hR.2)
    exact ⟨hc.admits (hL.fits hwL), hR.1, fun _ _ _ =>
      .inl ⟨hs.trans_le hlast, neg_lt_neg_iff.mp (hh _ R.first_root)⟩⟩
  · have hh (v) (hv : v ∈ R.lines) : Bend.upper.sign v.slope < Bend.upper.sign w.slope := by
      have := (abs_le.mp (hright v hv)).2
      change v.slope < w.slope
      linarith
    have hR : R.Admits w ∧ height C.x w ≤ C.z := by
      rcases mem_insert.mp hx with rfl | hx
      · have hc := hwR.clear_from_left (w := w) (by rw [hC']; simp [he]) hh
        exact ⟨hc.1.admits hwR, he.le⟩
      · obtain ⟨ha, he, _⟩ := hwR.crossing hx he hh
        rw [hC'] at he
        exact ⟨ha, he.le⟩
    have hc := (hL.fits hwL).clear_from_right (d := .lower) (w := w)
      (by rw [hC]; exact neg_le_neg hR.2)
      (fun v hv => neg_lt_neg ((hleft v hv).trans_lt hs))
    exact ⟨hc.1.admits (hL.fits hwL), hR.1, fun _ _ _ =>
      .inr ⟨(hleft _ L.last_root).trans_lt hs, hh _ R.first_root⟩⟩

private theorem tag_bound {W : Finset Wire} {i j : ℕ} (h : LowerData s k M u e P K a F)
    (hN : j ≤ J k - k + M * g k) (tags : Assigned s.Region (Strip.aim u) i j W) :
    ∀ v ∈ W, |v.slope - s.ρ| ≤ 8 * s.τ := by
  obtain ⟨idx, _, hidx⟩ := tags
  intro v hv
  obtain ⟨_, hj, Q, hq, he⟩ := hidx _ hv
  have hh := Strip.slope_bound (h.sources.near _ (Nat.zero_le _) (hj.trans_le hN)) hq
  rw [he]
  exact hh

/-- The backwards construction with explicit quantitative hypotheses.
In particular, no separation of the times in the two crossing families
is assumed. -/
theorem build (h : LowerData s k M u e P K a F) :
    ∃ T : Chain, LowerChain s k M u e P K F T := by
  obtain ⟨C, R, V, hc, h₁, h₂, hsR, heR, curveR, hwR, hiR, tagsR, hsr,
    cardR, hV, hv, hinj, hall⟩ := h.right_part
  obtain ⟨hl, hr⟩ := h.straddle C hc h₁ h₂.le
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.width
  have hj : J k - k < J k - k + M * g k := by
    have hm := h.blocks
    have hj := (J_bounds h.width).1
    have := J_eq hk
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hm (by omega))
  have hm := (mid_bounds (freeCount k) hk).2
  rw [← nonentry_count] at hm
  have hh := (abs_le.mp (Strip.slope_bound
    (h.sources.near _ (Nat.zero_le _) (hm.trans hj)) hc)).1
  obtain ⟨L, hL⟩ := h.entryPlan.cell hk hj.le hc (h.before.trans h₁) (neg_lt_neg hl)
    (neg_lt_neg (show secant P C < secant (u (mid (freeCount k) k)) C by linarith))
  have order (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
      Bend.lower.sign r.slope < Bend.lower.sign l.slope :=
    lt_of_le_of_lt (neg_le_neg (hsr _ hr)) (hL.after l hl _ le_rfl hj)
  have curve : Chain.Curved .lower (.cat L C R) := .cat hL.curved curveR hL.finish hsR order
  have widths : (Chain.cat L C R).Widths k := ⟨hL.widths, hwR⟩
  have no (w) (hw : w ∈ R.lines) : height P.x w ≠ P.z := by
    have hn := curve.right_not_start widths hw
    rw [hL.start] at hn
    exact hn
  have htag := h.tag_bound hj.le hL.tags
  have htag' := h.tag_bound le_rfl tagsR
  have hleft (v) (hv : v ∈ L.lines) : v.slope ≤ s.ρ + 8 * s.τ := by
    have hb := (abs_le.mp (htag' _ R.first_root)).2
    have hs := neg_lt_neg_iff.mp (order v hv _ R.first_root)
    linarith
  have hlast : s.ρ - 8 * s.τ ≤ L.last.T.root.slope := by
    have hn : height P.x L.last.T.root ≠ P.z := by
      intro he
      have ht : L.finish.eval L.last.T.root = L.finish.level := L.last.shape.finish
      rw [hL.finish] at ht
      have hev := secant_eq (h.before.trans h₁).ne he ht
      obtain ⟨i, hi, he'⟩ := hL.entries _ L.last_root he
      have he'' := h.gap i hi
      have hie : e i ≤ e (k - 1) := by
        have hle : i ≤ k - 1 := by omega
        have H (j : ℕ) (hij : i ≤ j) (hj : j < k) : e i ≤ e j := by
          induction j, hij using Nat.le_induction with
          | base => exact le_rfl
          | succ j _ ih => exact (ih (by omega)).trans (h.entries j hj).le
        exact H _ hle (by omega)
      linarith
    have := (abs_le.mp (htag _ (mem_filter.mpr ⟨L.last_root, hn⟩))).1
    linarith
  refine ⟨.cat L C R, hL.start, heR, curve, widths, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hL.first_width
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact hc
    exact (mem_union.mp hX).elim (hL.inside X) (hiR X)
  · rw [Chain.lines, nonentries_union _ _ _ no]
    exact hL.tags.union tagsR (by omega) hj.le
  · intro w hw he
    rcases mem_union.mp hw with hh | hh
    · exact hL.entries w hh he
    · exact (no w hh he).elim
  · rw [Chain.lines, card_union_of_disjoint curve.disjoint, hL.card, cardR]
  · refine ⟨V, hV, ?_, hinj, hall⟩
    intro X hX
    rcases mem_insert.mp (hv hX) with rfl | hh
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ hh)
  · intro w hw
    obtain ⟨X, hX, he⟩ := hall w hw
    exact h.crossing hL.curved hL.widths (curveR.fits hwR) hL.start hL.finish hsR
      hleft hlast htag' hw ⟨X, hv hX, he⟩

end LowerData
end Unbalanced
