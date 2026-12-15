module

public import Unbalanced.Block

/-!
# Junctions of protected blocks

At a joint, an incident outside wire belongs to the lower outside set of
the left block iff its slope exceeds the left root slope. The test on the
right is reversed. This gives the two rank equations by counting once
per wire, independently of any ordering among the transits themselves.
-/

@[expose] public section

namespace Unbalanced.Block

open Finset

variable {F G : Block} {P : Point} {S : Finset Wire} {w : Wire} {k : ℕ}

theorem endpoint_rank (hp : F.Protected S) {A : Tip} (ha : A = F.A ∨ A = F.B) :
    F.rank S = below S A.eval A.level + incident (F.lows S) A.eval A.level := by
  have ht : Dyadic.AtTip F.d F.n A F.T :=
    ha.elim (fun h => h.symm ▸ F.shape.at_tips.1) (fun h => h.symm ▸ F.shape.at_tips.2)
  have hlo : below (S \ F.T.lines) A.eval A.level = below (F.lows S) A.eval A.level := by
    refine congrArg card ?_
    ext v
    simp only [mem_filter, mem_sdiff, mem_lows]
    constructor
    · rintro ⟨⟨hv, hn⟩, hlt⟩
      rcases low_or_high hp hv hn with h | h
      · exact ⟨mem_lows.mp h.1, hlt⟩
      · rcases ha with rfl | rfl
        · exact (hlt.not_ge h.2.1).elim
        · exact (hlt.not_ge h.2.2.1).elim
    · tauto
  have hhi : above (F.lows S) A.eval A.level = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨h, hgt⟩ := mem_filter.mp hv
    obtain ⟨_, _, h₁, h₂⟩ := mem_lows.mp h
    rcases ha with rfl | rfl
    · exact hgt.not_ge h₁
    · exact hgt.not_ge h₂
  have hn : below F.T.lines A.eval A.level =
      if F.d = .upper then 0 else F.T.lines.card - F.n := by
    rcases ht with ⟨hs, hc⟩
    cases hd : F.d
    · rw [hd] at hs
      exact below_zero hs
    · rw [hd] at hs
      have hh : above F.T.lines A.eval A.level = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hm, hv⟩ := mem_filter.mp hv
        exact hv.not_ge (neg_le_neg_iff.mp (hs v hm))
      have := counts_sum F.T.lines A.eval A.level
      simp only [reduceCtorEq, ↓reduceIte]
      omega
  have hd : Disjoint (S \ F.T.lines) F.T.lines :=
    disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  have hb : below S A.eval A.level =
      below (S \ F.T.lines) A.eval A.level + below F.T.lines A.eval A.level := by
    unfold below
    conv_lhs => rw [← sdiff_union_of_subset hp.subset, count_union hd]
  have := counts_sum (F.lows S) A.eval A.level
  unfold rank
  omega

theorem lows_at_finish (he : F.B = .pt P) (hw : w ∈ S) (hz : height P.x w = P.z) :
    w ∈ F.lows S ↔ w ∉ F.T.lines ∧ F.T.root.slope < w.slope := by
  have hr := F.shape.finish
  rw [he] at hr
  have heq : height P.x w = height P.x F.T.root := hz.trans hr.symm
  obtain ⟨x, hax, hxb⟩ := F.shape.room
  rw [he, Tip.after_pt] at hxb
  have ha := hax.mono hxb.le
  rw [mem_lows, he, Tip.eval_pt, Tip.level_pt]
  constructor
  · rintro ⟨_, hn, hl, _⟩
    have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
    refine ⟨hn, ?_⟩
    rcases (slope_ne_of_meet ne heq).lt_or_gt with h | h
    · have hlt : F.A.eval F.T.root < F.A.eval w := tip_earlier (d := .upper) ha h heq.ge
      rw [F.shape.start] at hlt
      exact (hlt.not_ge hl).elim
    · exact h
  · rintro ⟨hn, hs⟩
    have hlt : F.A.eval w < F.A.eval F.T.root := tip_earlier (d := .upper) ha hs heq.le
    rw [F.shape.start] at hlt
    exact ⟨hw, hn, hlt.le, hz.le⟩

theorem lows_at_start (he : F.A = .pt P) (hw : w ∈ S) (hz : height P.x w = P.z) :
    w ∈ F.lows S ↔ w ∉ F.T.lines ∧ w.slope < F.T.root.slope := by
  have hr := F.shape.start
  rw [he] at hr
  have heq : height P.x w = height P.x F.T.root := hz.trans hr.symm
  obtain ⟨x, hax, hxb⟩ := F.shape.room
  rw [he, Tip.before_pt] at hax
  have hb := hxb.mono hax.le
  rw [mem_lows, he, Tip.eval_pt, Tip.level_pt]
  constructor
  · rintro ⟨_, hn, _, hl⟩
    have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
    refine ⟨hn, ?_⟩
    rcases (slope_ne_of_meet ne heq).lt_or_gt with h | h
    · exact h
    · have hlt : F.B.eval F.T.root < F.B.eval w := tip_later (d := .upper) hb h heq.ge
      rw [F.shape.finish] at hlt
      exact (hlt.not_ge hl).elim
  · rintro ⟨hn, hs⟩
    have hlt : F.B.eval w < F.B.eval F.T.root := tip_later (d := .upper) hb hs heq.le
    rw [F.shape.finish] at hlt
    exact ⟨hw, hn, hz.le, hlt.le⟩

/-- The order conditions at a joint. It suffices to compare transits
with the two roots, since the blocks are independently protected. -/
structure Join (F G : Block) (S : Finset Wire) (k : ℕ) (P : Point) : Prop where
  finish : F.B = .pt P
  start : G.A = .pt P
  width : F.d = .upper → G.n = k
  order : ∀ l ∈ F.T.lines, height P.x l = P.z →
    ∀ r ∈ G.T.lines, height P.x r = P.z → F.d.sign r.slope < F.d.sign l.slope
  transit : ∀ w ∈ S, height P.x w = P.z → w ∉ F.T.lines → w ∉ G.T.lines →
    (w.slope < F.T.root.slope ∧ w.slope < G.T.root.slope) ∨
    (F.T.root.slope < w.slope ∧ G.T.root.slope < w.slope)

private theorem incident_sum {T : Finset Wire} (ht : T ⊆ S) (P : Point) :
    incident T (height P.x) P.z =
      ∑ w ∈ S, if height P.x w = P.z ∧ w ∈ T then 1 else 0 := by
  rw [← card_filter]
  apply congrArg card
  ext v
  simp only [mem_filter]
  exact ⟨fun ⟨hv, hz⟩ => ⟨ht hv, hz, hv⟩, fun ⟨_, hz, hv⟩ => ⟨hv, hz⟩⟩

/-- The geometric joint conditions imply the rank identity. The
variation can be nonzero until the compensation step. -/
theorem Join.junction (j : Join F G S k P) (hw : F.Width k)
    (hf : F.Protected S) (hg : G.Protected S) :
    Junction S k (F.rank S) (G.rank S) P.x P.z := by
  have hl := endpoint_rank hf (.inr j.finish.symm)
  have hr := endpoint_rank hg (.inl j.start.symm)
  have hL := F.shape.at_tips.2.count
  have hR := G.shape.at_tips.1.count
  have hfl := F.shape.finish
  have hgr := G.shape.start
  rw [j.finish] at hL hfl
  rw [j.start] at hR hgr
  have hproj : (Tip.pt P).eval = height P.x := rfl
  simp only [hproj, Tip.level_pt] at hl hr hL hR hfl hgr
  have h₁ : F.lows S ⊆ S := fun _ h => (mem_lows.mp h).1
  have h₂ : G.lows S ⊆ S := fun _ h => (mem_lows.mp h).1
  have hdis : Disjoint F.T.lines (F.lows S) :=
    disjoint_left.mpr fun _ h h' => (mem_lows.mp h').2.1 h
  have hi : F.n + incident (F.lows S) (height P.x) P.z ≤ incident S (height P.x) P.z := by
    rw [← hL]
    unfold incident
    rw [← count_union hdis]
    exact card_le_card (filter_subset_filter _ (union_subset hf.subset h₁))
  have he : incident S (height P.x) P.z =
      incident (F.lows S) (height P.x) P.z + incident (G.lows S) (height P.x) P.z +
      if F.d = .upper then F.n + G.n else 0 := by
    rw [← hL, ← hR, incident_sum h₁ P, incident_sum h₂ P, incident_sum hf.subset P,
      incident_sum hg.subset P, incident_sum (Subset.refl S) P]
    have aux (w : Wire) (hm : w ∈ S) (hz : height P.x w = P.z) :
        (1 : ℕ) = (if w ∈ F.lows S then 1 else 0) + (if w ∈ G.lows S then 1 else 0) +
          if F.d = .upper then (if w ∈ F.T.lines then 1 else 0) +
            (if w ∈ G.T.lines then 1 else 0) else 0 := by
      simp only [lows_at_finish j.finish hm hz, lows_at_start j.start hm hz]
      by_cases hl' : w ∈ F.T.lines
      · have ho := j.order w hl' hz _ G.shape.root_mem hgr
        have hn : w ∉ G.T.lines := fun h => (j.order w hl' hz w h hz).false
        cases hd : F.d <;> simp [hd] at ho <;> simp [hl', hn, ho, ho.not_gt]
      by_cases hr' : w ∈ G.T.lines
      · have ho := j.order _ F.shape.root_mem hfl w hr' hz
        cases hd : F.d <;> simp [hd] at ho <;> simp [hl', hr', ho, ho.not_gt]
      rcases j.transit w hm hz hl' hr' with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp [h, h', h.not_gt, h'.not_gt, hl', hr']
    cases hd : F.d <;> simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, ← sum_add_distrib] <;>
      refine sum_congr rfl fun w hm => ?_ <;>
      by_cases hz : height P.x w = P.z
    all_goals first | simp [hz]; done | simpa [hz, hm, hd] using aux w hm hz
  unfold Width at hw
  constructor
  · omega
  · omega
  · unfold centre
    split at he
    · rename_i hd
      have := j.width hd
      have hf' : F.n = k := hw.resolve_right fun h => by simp [hd] at h
      right; omega
    · left; omega

end Unbalanced.Block
