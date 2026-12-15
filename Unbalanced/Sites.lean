module

public import Unbalanced.Upper

/-!
# Finite strictly concave graphs

A strict supporting slope at each point is equivalent to strict
concavity. This criterion is stable under small rational perturbations,
and avoids interpolating a graph over the reals.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter
open scoped Topology

/-- Each site has a line of slope in `(l,h)` strictly above all others. -/
def Supported (l h : ℚ) (V : Finset Point) : Prop :=
  ∀ P ∈ V, ∃ m : ℚ, l < m ∧ m < h ∧ ∀ Q ∈ V, Q ≠ P → Q.z < height Q.x (through P m)

variable {P Q : Point} {m l h : ℚ} {V : Finset Point}

theorem secant_lt_iff (ht : P.x < Q.x) :
    secant P Q < m ↔ Q.z < height Q.x (through P m) := by
  rw [secant, div_lt_iff₀ (sub_pos.mpr ht), height_through]
  constructor <;> intro <;> linarith

theorem lt_secant_iff (ht : P.x < Q.x) :
    m < secant P Q ↔ P.z < height P.x (through Q m) := by
  rw [secant, lt_div_iff₀ (sub_pos.mpr ht), height_through]
  constructor <;> intro <;> linarith

theorem Supported.concave (hV : Supported l h V) : ConcaveSites l h V := by
  constructor
  · intro P hp Q hq he
    by_contra hn
    obtain ⟨m, _, _, hm⟩ := hV P hp
    obtain ⟨n, _, _, hn'⟩ := hV Q hq
    have h₁ := hm Q hq (Ne.symm hn)
    have h₂ := hn' P hp hn
    simp only [← he, height_through_self] at h₁
    simp only [he, height_through_self] at h₂
    linarith
  · intro P hp Q hq ht
    obtain ⟨m, _, hm, hP⟩ := hV P hp
    obtain ⟨n, hn, _, hQ⟩ := hV Q hq
    have he : P ≠ Q := fun he => ht.ne (congrArg Point.x he)
    exact ⟨hn.trans ((lt_secant_iff ht).mpr (hQ P hp he)),
      ((secant_lt_iff ht).mpr (hP Q hq he.symm)).trans hm⟩
  · intro P hp Q hq R hr ht hu
    obtain ⟨m, _, _, hm⟩ := hV Q hq
    have hp' : P ≠ Q := fun he => ht.ne (congrArg Point.x he)
    have hr' : R ≠ Q := fun he => hu.ne (congrArg Point.x he.symm)
    exact ((secant_lt_iff hu).mpr (hm R hr hr')).trans ((lt_secant_iff ht).mpr (hm P hp hp'))

/-- Strictly separate two finite sets of rationals. -/
theorem finite_gap {A B : Finset ℚ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ m : ℚ, (∀ a ∈ A, a < m) ∧ (∀ b ∈ B, m < b) := by
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image id ha
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image id hb
  obtain ⟨m, hl, hr⟩ := exists_between (h a ha b hb)
  exact ⟨m, fun x hx => lt_of_le_of_lt (hmax _ hx) hl,
    fun x hx => lt_of_lt_of_le hr (hmin _ hx)⟩

theorem ConcaveSites.supported (hv : ConcaveSites l h V) (hlh : l < h) : Supported l h V := by
  intro P hp
  let A := insert l ((V.filter fun Q => P.x < Q.x).image (secant P))
  let B := insert h ((V.filter fun Q => Q.x < P.x).image fun Q => secant Q P)
  have hlo : l ∈ A := mem_insert_self _ _
  have hhi : h ∈ B := mem_insert_self _ _
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ B) : a < b := by
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact hlh
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp hb
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      exact (hv.slopes Q hq P hp ht).1
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp ha
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      exact (hv.slopes P hp Q hq ht).2
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp ha
      obtain ⟨R, hr, rfl⟩ := mem_image.mp hb
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      obtain ⟨hr, hu⟩ := mem_filter.mp hr
      exact hv.bend R hr P hp Q hq hu ht
  obtain ⟨m, ha, hb⟩ := finite_gap ⟨l, hlo⟩ ⟨h, hhi⟩ sep
  refine ⟨m, ha _ hlo, hb _ hhi, ?_⟩
  intro Q hq hn
  rcases lt_trichotomy P.x Q.x with ht | ht | ht
  · exact (secant_lt_iff ht).mp (ha _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨hq, ht⟩))))
  · exact (hn (hv.times hq hp ht.symm)).elim
  · exact (lt_secant_iff ht).mp (hb _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨hq, ht⟩))))

/-- Local interpolation at a chord. Old supporting lines are strictly
above every interior point of the chord. -/
private theorem old_support {R : Point} (hp : P ∈ V) (hq : Q ∈ V)
    (ht : P.x < R.x) (hu : R.x < Q.x) (he : height R.x (chord P Q) = R.z)
    (X : Point) (hs : ∀ Y ∈ V, Y ≠ X → Y.z < height Y.x (through X m)) :
    R.z < height R.x (through X m) := by
  have hw (Y) (hy : Y ∈ V) : Y.z ≤ height Y.x (through X m) := by
    by_cases h : Y = X
    · simp [h]
    · exact (hs Y hy h).le
  have hn : chord P Q ≠ through X m := by
    intro h
    have ep := chord_left P Q
    have eq := chord_right (ht.trans hu).ne
    rw [h] at ep eq
    by_cases hx : P = X
    · have hq' : Q ≠ X := fun e => (ht.trans hu).ne (congrArg Point.x (hx.trans e.symm))
      exact (hs Q hq hq').ne eq.symm
    · exact (hs P hp hx).ne ep.symm
  rw [← he]
  exact endpoint_test (d := .upper) (A := .pt P) (B := .pt Q) (x := R.x) ⟨ht, hu⟩
    ⟨P, .inl rfl⟩ hn (by rw [Tip.eval_pt, chord_left]; exact hw _ hp)
    (by rw [Tip.eval_pt, chord_right (ht.trans hu).ne]; exact hw _ hq)

/-- Add a new site on a prescribed wire crossing an edge. Move a
rational distance along the wire so the site is strictly above the
chord. This deals with either direction of crossing. -/
theorem ConcaveSites.lift_crossing {w : Wire} {R : Point} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hq : Q ∈ V) (ht : P.x < R.x) (hu : R.x < Q.x)
    (adj : ∀ X ∈ V, X.x ≤ P.x ∨ Q.x ≤ X.x)
    (he : height R.x (chord P Q) = R.z) (hw : height R.x w = R.z)
    (hne : w.slope ≠ secant P Q) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧ height C.x w = C.z ∧
      ConcaveSites l h (insert C V) := by
  let m := secant P Q
  have hm := hv.slopes P hp Q hq (ht.trans hu)
  have old := hv.supported (hm.1.trans hm.2)
  let t (r : ℚ) := R.x + r * (w.slope - m)
  have hlim : Tendsto t (𝓝[>] 0) (𝓝 R.x) := by
    have hc : Continuous t := by unfold t; fun_prop
    simpa [t] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℚ), ∀ X ∈ V, ∃ b : ℚ, l < b ∧ b < h ∧
      (∀ Y ∈ V, Y ≠ X → Y.z < height Y.x (through X b)) ∧
      height (t r) w < height (t r) (through X b) := by
    refine (eventually_all_finset V).mpr fun X hx => ?_
    obtain ⟨b, hb, hb', ho⟩ := old X hx
    have h₁ : height R.x w < height R.x (through X b) := by
      rw [hw]; exact old_support hp hq ht hu he X ho
    have htend (v : Wire) : Tendsto (fun r => height (t r) v) (𝓝[>] 0) (𝓝 (height R.x v)) :=
      (hlim.const_mul v.slope).add_const _
    filter_upwards [(htend w).eventually_lt (htend (through X b)) h₁] with r hr
    exact ⟨b, hb, hb', ho, hr⟩
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℚ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h₁, h₂, all⟩ := (pos.and ((hlim.eventually_const_lt ht).and
    ((hlim.eventually_lt_const hu).and ev))).exists
  let C : Point := ⟨t r, height (t r) w⟩
  have high : height C.x (chord P Q) < C.z := by
    have hs : 0 < r * (w.slope - m) ^ 2 := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    change height (t r) (chord P Q) < height (t r) w
    dsimp [t, m, height, chord, through] at *
    linarith
  refine ⟨C, h₁, h₂, rfl, Supported.concave ?_⟩
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨m, hm.1, hm.2, ?_⟩
    intro Y hy hn
    have hy' := (mem_insert.mp hy).resolve_left hn
    have below : Y.z ≤ height Y.x (chord P Q) := by
      rcases adj Y hy' with hY | hY
      · rcases hY.eq_or_lt with h' | h'
        · rw [hv.times hy' hp h', chord_left]
        · exact ((lt_secant_iff h').mp (hv.bend Y hy' P hp Q hq h' (ht.trans hu))).le
      · rcases hY.eq_or_lt with h' | h'
        · rw [← hv.times hq hy' h', chord_right (ht.trans hu).ne]
        · have hb := (secant_lt_iff h').mp (hv.bend P hp Q hq Y hy' (ht.trans hu) h')
          have hc : through Q m = chord P Q := through_eq (chord_right (ht.trans hu).ne)
          rw [chord, ← show through Q (secant P Q) = through P (secant P Q) from hc]
          exact hb.le
    apply lt_of_le_of_lt below
    dsimp [height, chord, through, m] at high ⊢
    linarith
  · obtain ⟨b, hb, hb', ho, ht'⟩ := all X hx
    refine ⟨b, hb, hb', ?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · exact ht'
    · exact ho _ hy hn

/-- Include a single downward crossing. An existing contact is reused
without adding a duplicate vertex. -/
theorem ConcaveSites.cross {w : Wire} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hq : Q ∈ V) (hs : w.slope < l)
    (hP : P.z < height P.x w) (hQ : height Q.x w < Q.z) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧ height C.x w = C.z ∧
      ConcaveSites l h (insert C V) := by
  have dec (A) (ha : A ∈ V) (B) (hb : B ∈ V) (ht : A.x < B.x) :
      height B.x w - B.z < height A.x w - A.z := by
    have := mul_lt_mul_of_pos_right (hs.trans (hv.slopes A ha B hb ht).1) (sub_pos.mpr ht)
    rw [secant_mul ht.ne] at this
    unfold height
    linarith
  have ord (A) (ha : A ∈ V) (B) (hb : B ∈ V)
      (h : height B.x w - B.z < height A.x w - A.z) : A.x < B.x := by
    rcases lt_trichotomy A.x B.x with ht | ht | ht
    · exact ht
    · exact (h.ne (by rw [hv.times ha hb ht])).elim
    · exact (dec _ hb _ ha ht).not_gt h |>.elim
  by_cases hex : ∃ C ∈ V, height C.x w = C.z
  · obtain ⟨C, hc, he⟩ := hex
    exact ⟨C, ord P hp C hc (by linarith), ord C hc Q hq (by linarith), he,
      by rwa [insert_eq_of_mem hc]⟩
  let A := V.filter fun X => X.z < height X.x w
  let B := V.filter fun X => height X.x w < X.z
  have hp' : P ∈ A := mem_filter.mpr ⟨hp, hP⟩
  have hq' : Q ∈ B := mem_filter.mpr ⟨hq, hQ⟩
  obtain ⟨U, hu, hU⟩ := A.exists_max_image Point.x ⟨P, hp'⟩
  obtain ⟨W, hw, hW⟩ := B.exists_min_image Point.x ⟨Q, hq'⟩
  obtain ⟨hu', h₁⟩ := mem_filter.mp hu
  obtain ⟨hw', h₂⟩ := mem_filter.mp hw
  have huw := ord U hu' W hw' (by linarith)
  have adj (X) (hx : X ∈ V) : X.x ≤ U.x ∨ W.x ≤ X.x := by
    rcases lt_trichotomy X.z (height X.x w) with h | h | h
    · exact .inl (hU X (mem_filter.mpr ⟨hx, h⟩))
    · exact (hex ⟨X, hx, h.symm⟩).elim
    · exact .inr (hW X (mem_filter.mpr ⟨hx, h⟩))
  let v := chord U W
  let t := meetTime w v
  have hlt : w.slope < v.slope := hs.trans (hv.slopes U hu' W hw' huw).1
  have he : height t w = height t v := height_meetTime hlt.ne
  have hleft : U.x < t := by
    by_contra! h
    have hv : height U.x v = U.z := chord_left U W
    unfold height at h₁ hv he
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hlt).le]
  have hright : t < W.x := by
    by_contra! h
    have hv : height W.x v = W.z := chord_right huw.ne
    unfold height at h₂ hv he
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hlt).le]
  obtain ⟨C, h₃, h₄, h₅, h₆⟩ := hv.lift_crossing (R := ⟨t, height t v⟩) hu' hw'
    hleft hright adj rfl he hlt.ne
  exact ⟨C, (hU _ hp').trans_lt h₃, h₄.trans_le (hW _ hq'), h₅, h₆⟩

/-- Add all extra downward crossings of the final upper arc. Collisions
cost at most one new junction per wire. -/
theorem ConcaveSites.cross_all {F : Finset Wire}
    (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x)
    (hf : ∀ w ∈ F, w.slope < l ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ W : Finset Point, V ⊆ W ∧ W.card ≤ V.card + F.card ∧
      ConcaveSites l h (insert P (insert Q W)) ∧ (∀ X ∈ W, P.x < X.x ∧ X.x < Q.x) ∧
      ∀ w ∈ F, ∃ X ∈ W, height X.x w = X.z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨V, Subset.refl _, by simp, hv, hx, by simp⟩
  | @insert w F hn ih =>
    obtain ⟨W, hsub, hc, he, ht, hall⟩ := ih fun u hu => hf u (mem_insert_of_mem hu)
    obtain ⟨hs, hp, hq⟩ := hf w (mem_insert_self _ _)
    obtain ⟨C, h₁, h₂, hz, hh⟩ := he.cross (P := P) (Q := Q) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) hs hp hq
    refine ⟨insert C W, hsub.trans (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn]
      have := card_insert_le C W
      omega
    · rwa [insert_comm Q C, insert_comm P C]
    · intro X hX
      rcases mem_insert.mp hX with rfl | hX
      · exact ⟨h₁, h₂⟩
      · exact ht X hX
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨C, mem_insert_self _ _, hz⟩
      obtain ⟨X, hX, he⟩ := hall v hv
      exact ⟨X, mem_insert_of_mem hX, he⟩

/-- Upper chain with both prescribed sites and additional crossings. -/
theorem ConcaveSites.arc {k : ℕ} {F : Finset Wire} (hk : 0 < k) (ht : P.x < Q.x)
    (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x)
    (hf : ∀ w ∈ F, w.slope < l ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ T : Chain, Arc k l h P Q T ∧ V ⊆ T.joints ∧
      T.lines.card ≤ (V.card + F.card + 1) * J k ∧ ∀ w ∈ F, T.Admits w := by
  obtain ⟨W, hsub, hc, hs, htime, hall⟩ := hv.cross_all hx hf
  obtain ⟨T, ha, hW, hcard⟩ := hs.fill hk ht htime
  refine ⟨T, ha, hsub.trans hW, by rw [hcard]; gcongr, ?_⟩
  intro w hw
  obtain ⟨X, hX, he⟩ := hall w hw
  exact (ha.fits.crossing (d := .lower) (hW hX) he fun v hV =>
    neg_lt_neg ((hf _ hw).1.trans (ha.slopes _ hV).1)).1

end Unbalanced
