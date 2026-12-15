module

public import Unbalanced.Padding

/-!
# Local rank calculations (Section 2)

`b` is the number of wires below the band at an ordinary time. At a
multiple point with `a` wires below and `r` incident, twice the centre of
the tied ranks (using ranks starting at 1/2) is `2*a+r`. The two desired
values are `2*b` and `2*(b+k)`. This records both rows of the internal
vertex table without choosing an orientation of the chain.

A junction initially has two possibly different ranks, one on each
side. The relation with their sum is invariant under adding a transit.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Twice the rank at the centre of a tie. -/
def centre (S : Finset Wire) (x z : ℚ) : ℕ :=
  2 * below S (height x) z + incident S (height x) z

/-- The two extreme heights of the active chords at a sweep time. -/
structure Band where
  lo : ℚ → ℚ
  hi : ℚ → ℚ

/-- Conditions inside one block, including at internal vertices. At most
`b` wires lie below the band, at least `b+k-1` lie on or below it, and
any ties within it are centred at one of its two prescribed ranks. -/
structure Slice (S : Finset Wire) (k b : ℕ) (x l h : ℚ) : Prop where
  ordered : l ≤ h
  low : below S (height x) l ≤ b
  high : b + k ≤ below S (height x) h + incident S (height x) h + 1
  ties : ∀ z, l ≤ z → z ≤ h → 2 ≤ incident S (height x) z →
    centre S x z = 2 * b ∨ centre S x z = 2 * b + 2 * k

/-- Junction between blocks with `b` and `c` wires below their respective
bands. The counts at the junction are taken strictly off the incident set. -/
structure Junction (S : Finset Wire) (k b c : ℕ) (x z : ℚ) : Prop where
  low : below S (height x) z ≤ b
  high : b + k ≤ below S (height x) z + incident S (height x) z + 1
  tie : centre S x z = b + c ∨ centre S x z = b + c + 2 * k

variable {S : Finset Wire} {k b c d : ℕ} {x l h z : ℚ} {w : Wire}

theorem Junction.slice (j : Junction S k b b x z) : Slice S k b x z z := by
  refine ⟨le_rfl, j.low, j.high, ?_⟩
  intro y h₁ h₂ _
  rw [le_antisymm h₂ h₁, two_mul]
  exact j.tie

/-- The upper-block junction row. The `k` exits and `k` entries are
supplemented by `u` upward and `d` downward transits. -/
theorem Junction.upper {u d : ℕ}
    (hleft : b = below S (height x) z + u)
    (hright : c = below S (height x) z + d)
    (hi : incident S (height x) z = k + k + u + d) : Junction S k b c x z := by
  constructor
  · omega
  · omega
  · unfold centre
    omega

/-- The lower-block row. Here the entries are below on the left, and
the exits below on the right. Equality of ranks is precisely `v+u=w+d`. -/
theorem Junction.lower {u d v w : ℕ} (hw : k ≤ w + 1)
    (hleft : b = below S (height x) z + v + u)
    (hright : c = below S (height x) z + w + d)
    (hi : incident S (height x) z = w + v + u + d) : Junction S k b c x z := by
  constructor
  · omega
  · omega
  · unfold centre
    omega

theorem below_add_incident_le {f : Wire → ℚ} {a b : ℚ} (hab : a < b) :
    below S f a + incident S f a ≤ below S f b := by
  have hd : Disjoint (S.filter fun w => f w < a) (S.filter fun w => f w = a) := by
    rw [disjoint_left]
    exact fun _ hp hq => (mem_filter.mp hp).2.ne (mem_filter.mp hq).2
  unfold below incident
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  rcases mem_union.mp hp with hp | hp
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hab⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_lt hab⟩

/-- The rank calculation covers exterior crossings even if another tie
occurs simultaneously at a vertex. -/
theorem Slice.gap (sl : Slice S k b x l h) (hn : S.card = 2 * b + k)
    (hi : 2 ≤ incident S (height x) z) :
    Gap k (below S (height x) z) (above S (height x) z) := by
  have hs := counts_sum S (height x) z
  by_cases hz : z < l
  · have hl := (below_add_incident_le hz).trans sl.low
    exact exterior_gap hi (.inr (by omega))
  by_cases zh : h < z
  · have hh := sl.high
    have := below_add_incident_le (S := S) (f := height x) zh
    exact exterior_gap hi (.inl (by omega))
  have tie := sl.ties z (le_of_not_gt hz) (le_of_not_gt zh) hi
  unfold centre at tie
  unfold Gap
  omega

/-- Number `d` added to the rank by an exterior wire. -/
def Outside (d : ℕ) (w : Wire) (x l h : ℚ) : Prop :=
  (d = 1 ∧ height x w < l) ∨ (d = 0 ∧ h < height x w)

theorem count_insert {P : Wire → Prop} [DecidablePred P] (hw : w ∉ S) :
    ((insert w S).filter P).card = (S.filter P).card + if P w then 1 else 0 := by
  have hn : w ∉ S.filter P := fun h => hw (mem_filter.mp h).1
  rw [filter_insert]
  split <;> simp [card_insert_of_notMem hn]

theorem Outside.counts (ho : Outside d w x l h) (hw : w ∉ S) (hl : l ≤ z) (hh : z ≤ h) :
    below (insert w S) (height x) z = below S (height x) z + d ∧
    incident (insert w S) (height x) z = incident S (height x) z := by
  unfold below incident
  rw [count_insert hw, count_insert hw]
  rcases ho with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · have ht := ho.trans_le hl
    simp [ht, ht.ne]
  · have ht := hh.trans_lt ho
    simp [ht.not_gt, ht.ne']

theorem Slice.insert_outside (sl : Slice S k b x l h) (hw : w ∉ S) (ho : Outside d w x l h) :
    Slice (insert w S) k (b + d) x l h := by
  refine ⟨sl.ordered, ?_, ?_, ?_⟩
  · rw [(ho.counts hw le_rfl sl.ordered).1]
    exact Nat.add_le_add_right sl.low _
  · obtain ⟨hb, hi⟩ := ho.counts hw sl.ordered le_rfl
    rw [hb, hi]
    have := sl.high
    omega
  · intro y hl hh hi
    obtain ⟨hb, he⟩ := ho.counts hw hl hh
    rw [he] at hi
    have := sl.ties y hl hh hi
    unfold centre at *
    rw [hb, he]
    omega

theorem Junction.insert_outside (j : Junction S k b c x z) (hw : w ∉ S)
    (ho : Outside d w x z z) : Junction (insert w S) k (b + d) (c + d) x z := by
  obtain ⟨hb, hi⟩ := ho.counts hw le_rfl le_rfl
  rcases j with ⟨hl, hh, ht⟩
  unfold centre at ht
  constructor
  · omega
  · omega
  · unfold centre
    omega

/-- A new wire through the junction contributes once to the incident
count and once to the sum of the two adjacent ranks. -/
theorem Junction.insert_transit {a : ℕ} (j : Junction S k b c x z) (hw : w ∉ S)
    (he : height x w = z) (had : a + d = 1) :
    Junction (insert w S) k (b + a) (c + d) x z := by
  have hb : below (insert w S) (height x) z = below S (height x) z := by
    unfold below
    rw [count_insert hw]
    simp [he]
  have hi : incident (insert w S) (height x) z = incident S (height x) z + 1 := by
    unfold incident
    rw [count_insert hw]
    simp [he]
  rcases j with ⟨hl, hh, ht⟩
  unfold centre at ht
  constructor
  · omega
  · omega
  · unfold centre
    omega

end Unbalanced
