module

public import Unbalanced.Order

/-!
# Placing a block in an arrangement

Only vertex comparisons are needed to keep other wires off the active
chords. The rank is computed once per block. In a lower block it includes
the inactive chords, which are below, rather than above, the band.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A dyadic block with its endpoints and curvature. -/
structure Block where
  A : Tip
  B : Tip
  d : Bend
  n : ℕ
  T : Tree
  shape : Dyadic d n A B T

namespace Block

/-- Upper blocks have width `k`. Lower blocks can be one narrower. -/
def Width (F : Block) (k : ℕ) : Prop :=
  F.n = k ∨ (F.d = .lower ∧ F.n + 1 = k)

/-- All outside wires are on one side at the vertices of the block. -/
structure Protected (F : Block) (S : Finset Wire) : Prop where
  subset : F.T.lines ⊆ S
  side : ∀ w ∈ S, w ∉ F.T.lines →
    F.T.Clears .lower F.A F.B w ∨ F.T.Clears .upper F.A F.B w

/-- Outside wires on the lower side. -/
def lows (F : Block) (S : Finset Wire) :=
  (S \ F.T.lines).filter fun w => F.A.eval w ≤ F.A.level ∧ F.B.eval w ≤ F.B.level

/-- The number of wires below the active band at ordinary times. -/
def rank (F : Block) (S : Finset Wire) :=
  (F.lows S).card + if F.d = .upper then 0 else F.T.lines.card - F.n

/-- A band which respects every outside vertex comparison, even for
wires outside the given arrangement. -/
structure Covers (F : Block) (x l h : ℚ) : Prop where
  ordered : l ≤ h
  low : ∀ w ∉ F.T.lines, F.T.Clears .lower F.A F.B w → height x w < l
  high : ∀ w ∉ F.T.lines, F.T.Clears .upper F.A F.B w → h < height x w

variable {F : Block} {S : Finset Wire} {w : Wire} {k : ℕ} {x l h z : ℚ}

theorem mem_lows :
    w ∈ F.lows S ↔ w ∈ S ∧ w ∉ F.T.lines ∧
      F.A.eval w ≤ F.A.level ∧ F.B.eval w ≤ F.B.level := by
  simp [lows, and_assoc]

theorem low_or_high (hp : F.Protected S) (hw : w ∈ S) (hn : w ∉ F.T.lines) :
    (w ∈ F.lows S ∧ F.T.Clears .lower F.A F.B w) ∨
    (w ∉ F.lows S ∧ F.T.Clears .upper F.A F.B w) := by
  rcases hp.side w hw hn with hx | hx
  · exact .inl ⟨mem_lows.mpr ⟨hw, hn, neg_le_neg_iff.mp hx.1, neg_le_neg_iff.mp hx.2.1⟩, hx⟩
  refine .inr ⟨?_, hx⟩
  intro hl
  obtain ⟨_, _, ha, hb⟩ := mem_lows.mp hl
  have he : F.A.eval w = F.A.eval F.T.root := by
    rw [F.shape.start]; exact le_antisymm ha hx.1
  have he' : F.B.eval w = F.B.eval F.T.root := by
    rw [F.shape.finish]; exact le_antisymm hb hx.2.1
  obtain ⟨y, hy⟩ := F.shape.room
  have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
  have h₁ := endpoint_test (d := .upper) hy F.shape.finite ne (by rw [he]) (by rw [he'])
  exact h₁.not_ge (endpoint_test (d := .upper) hy F.shape.finite ne.symm
    (by rw [he]) (by rw [he'])).le

/-- The strict lower count inside the band splits into the lower
outside wires and the lower chords. All incident wires are chords. -/
theorem Covers.counts (cov : F.Covers x l h) (hp : F.Protected S) (hl : l ≤ z) (hh : z ≤ h) :
    below S (height x) z = (F.lows S).card + below F.T.lines (height x) z ∧
    incident S (height x) z = incident F.T.lines (height x) z := by
  have hd : Disjoint (S \ F.T.lines) F.T.lines :=
    disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  have split : S \ F.T.lines ∪ F.T.lines = S := sdiff_union_of_subset hp.subset
  have hbelow : (S \ F.T.lines).filter (fun w => height x w < z) = F.lows S := by
    ext v
    rw [mem_filter]
    constructor
    · rintro ⟨hm, ht⟩
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hm
      rcases low_or_high hp hv hn with ho | ho
      · exact ho.1
      · exact (ht.not_ge (hh.trans (cov.high v hn ho.2).le)).elim
    · intro hm
      obtain ⟨hv, hn, _⟩ := mem_lows.mp hm
      rcases low_or_high hp hv hn with ho | ho
      · exact ⟨mem_sdiff.mpr ⟨hv, hn⟩, (cov.low v hn ho.2).trans_le hl⟩
      · exact (ho.1 hm).elim
  have hinc : ((S \ F.T.lines).filter fun w => height x w = z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hm, he⟩ := mem_filter.mp hv
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hm
    rcases low_or_high hp hw hn with ho | ho
    · exact (cov.low v hn ho.2).not_ge (hl.trans_eq he.symm)
    · exact (cov.high v hn ho.2).not_ge (he.trans_le hh)
  constructor
  · unfold below
    conv_lhs => rw [← split, count_union hd, hbelow]
  · unfold incident
    conv_lhs => rw [← split, filter_union, hinc, empty_union]

private theorem lower_test (hx : Inside F.A F.B x) (hn : w ∉ F.T.lines)
    (hc : F.T.Clears .lower F.A F.B w) : height x w < height x F.T.root := by
  have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
  apply endpoint_test (d := .upper) hx F.shape.finite ne
  · rw [F.shape.start]; exact neg_le_neg_iff.mp hc.1
  · rw [F.shape.finish]; exact neg_le_neg_iff.mp hc.2.1

private theorem upper_test (hx : Inside F.A F.B x) (hn : w ∉ F.T.lines)
    (hc : F.T.Clears .upper F.A F.B w) : height x F.T.root < height x w := by
  have ne : F.T.root ≠ w := fun h => hn (h ▸ F.shape.root_mem)
  apply endpoint_test (d := .upper) hx F.shape.finite ne
  · rw [F.shape.start]; exact hc.1
  · rw [F.shape.finish]; exact hc.2.1

private theorem reflected_counts (T : Finset Wire) (f : Wire → ℚ) (z : ℚ) :
    below T (fun w => -f w) (-z) = above T f z ∧
    incident T (fun w => -f w) (-z) = incident T f z := by
  constructor
  · exact congrArg card (filter_congr fun _ _ => neg_lt_neg_iff)
  · exact congrArg card (filter_congr fun _ _ => neg_inj)

theorem slice_upper (hd : F.d = .upper) (hw : F.Width k) (hp : F.Protected S)
    (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  have hn : F.n = k := hw.resolve_right fun h => by simp [hd] at h
  obtain ⟨h, ha, he⟩ := F.shape.order hx
  rw [hd, hn] at ha
  rw [hd] at he
  change Layer F.T.lines (height x) k (height x F.T.root) h at ha
  let l := height x F.T.root
  have cov : F.Covers x l h := ⟨ha.ordered, fun _ => lower_test hx, he⟩
  refine ⟨l, h, cov, ?_⟩
  simp only [rank, hd, ↓reduceIte, Nat.add_zero]
  refine ⟨cov.ordered, ?_, ?_, ?_⟩
  · rw [(cov.counts hp le_rfl cov.ordered).1, below_zero (z := l) ha.bottom, Nat.add_zero]
  · obtain ⟨hb, hi⟩ := cov.counts hp cov.ordered le_rfl
    have hh := ha.width
    omega
  · intro z hl hh hi
    obtain ⟨hb, heq⟩ := cov.counts hp hl hh
    rw [heq] at hi
    have htie := (ha.tie z hh hi).2
    unfold centre
    omega

theorem slice_lower (hd : F.d = .lower) (hw : F.Width k) (hp : F.Protected S)
    (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  have hn : k ≤ F.n + 1 := by unfold Width at hw; omega
  obtain ⟨h, ha, he⟩ := F.shape.order hx
  simp only [hd, Bend.sign_lower] at ha he
  let r := height x F.T.root
  have cov : F.Covers x (-h) r := by
    refine ⟨neg_le.mp ha.ordered, ?_, fun _ => upper_test hx⟩
    exact fun w hn hc => lt_neg.mp (he w hn hc)
  refine ⟨-h, r, cov, ?_⟩
  simp only [rank, hd, reduceCtorEq, ↓reduceIte]
  refine ⟨cov.ordered, ?_, ?_, ?_⟩
  · have hb := (cov.counts hp le_rfl cov.ordered).1
    have hh := ha.width
    have hr := reflected_counts F.T.lines (height x) (-h)
    simp only [neg_neg] at hr
    have hs := counts_sum F.T.lines (height x) (-h)
    omega
  · obtain ⟨hb, hi⟩ := cov.counts hp cov.ordered le_rfl
    have hz : above F.T.lines (height x) r = 0 := by
      rw [← (reflected_counts _ _ _).1]
      exact below_zero ha.bottom
    have hs := counts_sum F.T.lines (height x) r
    have hw' := F.shape.width_pos
    have hc := F.shape.at_tips.1.count
    have hsize : F.n ≤ F.T.lines.card := hc ▸ card_filter_le _ _
    omega
  · intro z hl hh hi
    obtain ⟨hb, heq⟩ := cov.counts hp hl hh
    rw [heq] at hi
    obtain ⟨hr, ht⟩ := reflected_counts F.T.lines (height x) z
    have htie := (ha.tie (-z) (neg_le.mpr hl) (ht.ge.trans' hi)).2
    have hs := counts_sum F.T.lines (height x) z
    unfold centre
    omega

theorem slice (hw : F.Width k) (hp : F.Protected S) (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  cases hd : F.d
  · exact slice_upper hd hw hp hx
  · exact slice_lower hd hw hp hx

end Block
end Unbalanced
