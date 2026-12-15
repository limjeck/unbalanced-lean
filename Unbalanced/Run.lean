module

public import Unbalanced.Span

/-!
# Rank lemma for a sweep of dyadic blocks

This is the interface between the geometric construction and the rank
calculation. A run checks only the width and vertex signs of each block,
the incident slopes at joins, and the parallel class at infinity. It does
not impose numerical balance of transits.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter

/-- A nonempty string of blocks in the common arrangement `S`. The two
indices are its first and last blocks. -/
inductive Run (S : Finset Wire) (k : ℕ) : Block → Block → Prop
  | single {F : Block} (w : F.Width k) (p : F.Protected S) : Run S k F F
  | join {F L R G : Block} {P : Point} (left : Run S k F L) (right : Run S k R G)
      (j : L.Join R S k P) : Run S k F G

/-- Conditions on the parallel class at the ends. -/
structure ParallelEnds (S : Finset Wire) (s : ℚ) (F G : Block) : Prop where
  start : F.A = .left s
  finish : G.B = .right s
  first : F.d = .upper
  last : G.d = .upper
  only : ∀ w ∈ S, w.slope = s → w ∈ F.T.lines ∨ w ∈ G.T.lines
  order : ∀ u ∈ F.T.lines, u.slope = s → ∀ v ∈ G.T.lines, v.slope = s →
    u.intercept < v.intercept

variable {F L R G : Block} {S : Finset Wire} {s M : ℚ} {k : ℕ}

theorem Run.first (r : Run S k F G) : F.Width k ∧ F.Protected S := by
  induction r with
  | single h p => exact ⟨h, p⟩
  | join _ _ _ ih _ => exact ih

theorem Run.last (r : Run S k F G) : G.Width k ∧ G.Protected S := by
  induction r with
  | single h p => exact ⟨h, p⟩
  | join _ _ _ _ ih => exact ih

theorem Run.span (r : Run S k F G) (hs : ∀ w ∈ S, |w.slope| < M) :
    Span S k M F.A G.B (F.rank S) (G.rank S) := by
  induction r with
  | single hw hp => exact Block.span hp hw hs
  | join left right j ihl ihr =>
    rw [j.finish] at ihl
    rw [j.start] at ihr
    exact ihl.join ihr (j.junction left.last.1 left.last.2 right.first.2)

private lemma first_rank (e : ParallelEnds S s F G) (p : F.Protected S) :
    F.rank S = above S Wire.slope s := by
  have h := Block.endpoint_rank p (.inl e.start.symm)
  have he : below S (Tip.left s).eval (Tip.left s).level = above S Wire.slope s :=
    congrArg card (filter_congr fun _ _ => neg_lt_neg_iff)
  have hz : incident (F.lows S) (Tip.left s).eval (Tip.left s).level = 0 := by
    obtain ⟨P, hp⟩ := F.shape.finite
    have hb := hp.resolve_left (by simp [e.start])
    have hs := F.shape.start
    have hF := F.shape.finish
    rw [e.start, Tip.eval, Tip.level, neg_inj] at hs
    rw [hb] at hF
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hl, hw⟩ := mem_filter.mp hw
    obtain ⟨hwS, hn, _, hB⟩ := Block.mem_lows.mp hl
    have hw' : w.slope = s := neg_injective hw
    have hI := e.order _ F.shape.root_mem hs w ((e.only w hwS hw').resolve_left hn) hw'
    rw [hb, ← hF] at hB
    simp only [Tip.eval_pt, height, hs, hw', add_le_add_iff_left] at hB
    exact hI.not_ge hB
  rwa [he, hz, Nat.add_zero] at h

private lemma last_rank (e : ParallelEnds S s F G) (p : G.Protected S) (hF : F.Protected S)
    (hw : F.n = k) : G.rank S = below S Wire.slope s + k := by
  have h := Block.endpoint_rank p (.inr e.finish.symm)
  have hc := F.shape.at_tips.1.count
  rw [e.start, hw] at hc
  suffices he : incident (G.lows S) (Tip.right s).eval (Tip.right s).level =
      incident F.T.lines (Tip.left s).eval (Tip.left s).level by
    rw [he, hc] at h
    exact h
  obtain ⟨P, hp⟩ := G.shape.finite
  have ha := hp.resolve_right (by simp [e.finish])
  have hs : G.T.root.slope = s := by
    have hh := G.shape.finish
    rw [e.finish] at hh
    exact hh
  have hG := G.shape.start
  rw [ha] at hG
  refine congrArg card ?_
  ext w
  rw [mem_filter, mem_filter]
  simp only [Tip.eval, Tip.level, neg_inj]
  constructor
  · rintro ⟨hl, he⟩
    obtain ⟨hm, hn, _⟩ := Block.mem_lows.mp hl
    exact ⟨(e.only _ hm he).resolve_right hn, he⟩
  · rintro ⟨hm, he⟩
    have hI := e.order _ hm he _ G.shape.root_mem hs
    refine ⟨Block.mem_lows.mpr ⟨hF.subset hm,
      fun hn => (e.order _ hm he _ hn he).false, ?_, ?_⟩, he⟩
    · rw [ha, ← hG]
      simp only [Tip.eval_pt, height, hs, he, add_le_add_iff_left]
      exact hI.le
    · rw [e.finish]
      exact he.le

theorem ParallelEnds.ends (e : ParallelEnds S s F G) (r : Run S k F G) :
    Ends S k s (F.rank S) (G.rank S) := by
  obtain ⟨hw, hp⟩ := r.first
  obtain ⟨hw', hp'⟩ := r.last
  have hn := hw.resolve_right fun h => by simp [e.first] at h
  have hn' := hw'.resolve_right fun h => by simp [e.last] at h
  refine ⟨first_rank e hp, last_rank e hp' hp hn, ?_⟩
  let L := F.T.lines.filter (fun w => w.slope = s)
  let R := G.T.lines.filter (fun w => w.slope = s)
  have hl : L.card = k := by
    have hc := F.shape.at_tips.1.count
    rw [e.start, hn] at hc
    exact (congrArg card (filter_congr fun _ _ => neg_inj.symm)).trans hc
  have hr : R.card = k := by
    have hc := G.shape.at_tips.2.count
    rw [e.finish, hn'] at hc
    exact hc
  have hd : Disjoint L R := by
    refine disjoint_left.mpr fun w hl hr => ?_
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
    exact (e.order w h₁ h₂ w (mem_filter.mp hr).1 h₂).false
  have he : S.filter (fun w => w.slope = s) = L ∪ R := by
    ext w
    simp only [L, R, mem_filter, mem_union]
    exact ⟨fun ⟨hm, hs⟩ => (e.only w hm hs).imp (fun h => ⟨h, hs⟩) (fun h => ⟨h, hs⟩),
      fun h => h.elim (fun h => ⟨hp.subset h.1, h.2⟩) (fun h => ⟨hp'.subset h.1, h.2⟩)⟩
  unfold incident
  rw [he, card_union_of_disjoint hd, hl, hr, two_mul]

/-- Geometric form of the rank lemma. The whole arrangement is
specified by the unbounded end blocks and the run between them. -/
theorem Run.drawing (r : Run S k F G) (e : ParallelEnds S s F G) :
    HasDrawing k S.card := by
  have ev : ∀ᶠ M : ℚ in atTop, ∀ w ∈ S, |w.slope| < M :=
    (eventually_all_finset S).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨M, hM⟩ := ev.exists
  obtain ⟨E, _, build⟩ := (r.span hM).band
  obtain ⟨n, tr⟩ := build E (fun _ _ => ⟨rfl, rfl⟩) (by simp [e.start, e.finish])
  have he : {t | Inside F.A G.B t} = Set.univ := by
    ext x
    rw [e.start, e.finish]
    exact iff_of_true ⟨trivial, trivial⟩ (Set.mem_univ x)
  rw [he] at tr
  exact ⟨S, E, s, _, _, n, le_rfl, tr, e.ends r⟩

end Unbalanced
