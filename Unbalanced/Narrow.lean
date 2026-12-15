module

public import Unbalanced.Backwards
public import Unbalanced.Chain

/-!
# Realizing the succession of narrow blocks

The root of each block is prescribed by the median index of its group.
The slope inequality at the common endpoint orders all chords across
successive blocks, even when the widths in time are very different.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A nonempty string of blocks of common width, with a consecutive
range of assigned indices, starting at `i`. -/
structure Row (d : Bend) (D : Point → Prop) (f : Aim) (i n k M : ℕ)
    (p : ℕ → Point) (T : Chain) : Prop where
  start : T.start = .pt (p 0)
  finish : T.finish = .pt (p M)
  curved : T.Curved d
  widths : T.Widths k
  joints : ∀ r, 0 < r → r < M → p r ∈ T.joints
  inside : ∀ P ∈ T.inner, D P
  tags : Assigned D f i (i + M * chords n) T.lines
  slopes : ∀ w ∈ T.lines,
    d.sign (f (i + M * chords n - 1) (p M)) ≤ d.sign w.slope ∧
    d.sign w.slope ≤ d.sign (f i (p 0))
  card : T.lines.card = M * chords n

variable {d : Bend} {D : Point → Prop} {f : Aim} {i n k M : ℕ} {p : ℕ → Point}

def offset (i n r : ℕ) := i + r * chords n

theorem Plan.row (hn : 0 < n) (hw : n = k ∨ (d = .lower ∧ n + 1 = k)) (hm : 0 < M)
    (plan : Plan d D f i (i + M * chords n)) (hp : ∀ r ≤ M, D (p r))
    (ht : ∀ r < M, (p r).x < (p (r+1)).x)
    (hs : ∀ r < M, secant (p r) (p (r+1)) = f (mid (offset i n r) n) (p r)) :
    ∃ T : Chain, Row d D f i n k M p T := by
  induction M with
  | zero => omega
  | succ M ih =>
    let j := offset i n M
    have hj : i + (M + 1) * chords n = j + chords n := by
      unfold j offset
      ring
    have hjm : j = i + M * chords n := rfl
    have hij : i ≤ j := Nat.le_add_right _ _
    have hq := hp M (by omega)
    have hq' := hp (M + 1) le_rfl
    obtain ⟨R, hR⟩ := (plan.restrict hij hj.ge).build hn hq hq' (ht M (by omega)) (hs M (by omega))
    let B : Block := ⟨.pt (p M), .pt (p (M+1)), d, n, R, hR.shape⟩
    by_cases hz : M = 0
    · subst M
      have hji : j = i := by simp [j, offset]
      refine ⟨.one B, rfl, rfl, .one rfl, hw, fun r h₁ h₂ => by omega, hR.inside, ?_, ?_, ?_⟩
      · rw [hj, ← hji]
        exact hR.tags
      · rw [hj, ← hji]; exact hR.slopes
      · rw [zero_add, one_mul]; exact hR.shape.card
    obtain ⟨L, hL⟩ := ih (by omega) (plan.restrict le_rfl (by omega)) (fun r hr => hp r (by omega))
      (fun r hr => ht r (by omega)) (fun r hr => hs r (by omega))
    have hj' : i < j := by
      have hc : 0 < chords n := by have := mid_bounds 0 hn; omega
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hc)
    have hsep := plan.ordered (p M) hq (j - 1) j (by omega) (by omega)
      (by have := mid_bounds j hn; omega)
    have ho (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
        d.sign r.slope < d.sign l.slope :=
      lt_of_le_of_lt (hR.slopes _ hr).2 (hsep.trans_le (hL.slopes _ hl).1)
    have hcurve : Chain.Curved d (.cat L (p M) (.one B)) :=
      .cat hL.curved (.one rfl) hL.finish rfl ho
    refine ⟨.cat L (p M) (.one B), hL.start, rfl, hcurve, ⟨hL.widths, hw⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hr'
      rcases (Nat.le_of_lt_succ hr').eq_or_lt with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (hL.joints r hr h))
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hq
      exact (mem_union.mp hP).elim (hL.inside _) (hR.inside _)
    · rw [hj]
      exact hL.tags.union hR.tags hij (by omega)
    · intro v hv
      rw [hj]
      rcases mem_union.mp hv with hv | hv
      · exact ⟨(hR.slopes _ hR.shape.root_mem).1.trans (ho _ hv _ hR.shape.root_mem).le,
          (hL.slopes _ hv).2⟩
      · exact ⟨(hR.slopes _ hv).1, (ho _ L.last_root _ hv).le.trans (hL.slopes _ L.last_root).2⟩
    · rw [Chain.lines, card_union_of_disjoint hcurve.disjoint, hL.card]
      change _ + R.lines.card = _
      rw [hR.shape.card, add_mul, one_mul]

namespace Strip

/-- All the narrow blocks from `p 0` to `K`, with crossings at the
recorded vertices. The first point becomes a junction when the initial
lower cell is prepended. -/
theorem narrow {s : Strip} {a : ℚ} {K : Point} {u : ℕ → Point} {F : Finset Wire}
    (hk : 3 ≤ k) (hm : 0 < M) (hsrc : s.Sources u i (i + M * g k))
    (hq : s.Region K) (ha : 1 / 2 ≤ a) (ht : a < K.x)
    (hw : ∀ w ∈ F, s.Pending a K w) (hF : F.card ≤ M) :
    ∃ p T, s.Stops a K (fun r => u (mid (offset i (k - 1) r) (k - 1))) M p ∧
      Row .lower s.Region (aim u) i (k - 1) k M p T ∧
      (∀ w ∈ F, ∃ r < M, height (p r).x w = (p r).z) := by
  have hn : 0 < k - 1 := by omega
  let roots (r) := u (mid (offset i (k - 1) r) (k - 1))
  have hs (r) (hr : r < M) : s.Source (roots r) := by
    obtain ⟨h₁, h₂⟩ := mid_bounds (offset i (k - 1) r) hn
    have h₃ := Nat.mul_le_mul_right (g k) (show r + 1 ≤ M from hr)
    rw [add_mul, one_mul] at h₃
    change s.Source (u (mid (i + r * chords (k - 1)) (k - 1)))
    unfold offset at *
    unfold g at *
    exact hsrc.near _ (by omega) (by omega)
  obtain ⟨p, hp, hall⟩ := backwards hs hq ha ht hw hF
  obtain ⟨T, ht⟩ := hsrc.plan.row (k := k) hn (.inr ⟨rfl, by omega⟩) hm hp.region hp.increasing hp.ray
  exact ⟨p, T, hp, ht, hall⟩

end Strip
end Unbalanced
