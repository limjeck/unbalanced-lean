module

public import Unbalanced.Geometry
public import Unbalanced.Counts

/-!
# Dyadic chord trees (Section 2)

An internal node splits the interval into two blocks of equal width.
Working with a binary tree avoids indexing by powers of two. In the
signed coordinate of the chosen bend all slopes on the left are larger
than all slopes on the right. The root is a complete line.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- The wires, root and internal vertices belonging to a block. -/
structure Tree where
  root : Wire
  lines : Finset Wire
  inner : Finset Point

namespace Tree

def leaf (u : Wire) : Tree := ⟨u, {u}, ∅⟩

def fork (C : Point) (u : Wire) (L R : Tree) : Tree :=
  ⟨u, insert u (L.lines ∪ R.lines), insert C (L.inner ∪ R.inner)⟩

/-- Exterior upper test in signed coordinates. Equality is allowed at
the two endpoints, but not at any internal vertex. -/
def Clears (T : Tree) (d : Bend) (A B : Tip) (w : Wire) : Prop :=
  d.sign A.level ≤ d.sign (A.eval w) ∧ d.sign B.level ≤ d.sign (B.eval w) ∧
  ∀ C ∈ T.inner, d.sign C.z < d.sign (height C.x w)

end Tree

/-- Geometric incidence and order data for the dyadic intervals.
The ideal endpoints are allowed one at a time. -/
inductive Dyadic (d : Bend) : ℕ → Tip → Tip → Tree → Prop
  | leaf {A B : Tip} {u : Wire}
      (finite : ∃ P, A = .pt P ∨ B = .pt P) (room : ∃ x, Inside A B x)
      (start : A.eval u = A.level) (finish : B.eval u = B.level) :
      Dyadic d 1 A B (.leaf u)
  | fork {n : ℕ} {A B : Tip} {C : Point} {u : Wire} {L R : Tree}
      (finite : ∃ P, A = .pt P ∨ B = .pt P)
      (start : A.eval u = A.level) (finish : B.eval u = B.level)
      (left : Dyadic d n A (.pt C) L) (right : Dyadic d n (.pt C) B R)
      (order : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
      Dyadic d (n + 1) A B (.fork C u L R)

namespace Dyadic

variable {d : Bend} {A B : Tip} {C : Point} {n : ℕ} {T L R : Tree} {u v : Wire}

theorem finite (h : Dyadic d n A B T) : ∃ P, A = .pt P ∨ B = .pt P := by
  cases h <;> assumption

theorem start (h : Dyadic d n A B T) : A.eval T.root = A.level := by
  cases h <;> assumption

theorem finish (h : Dyadic d n A B T) : B.eval T.root = B.level := by
  cases h <;> assumption

theorem root_mem (h : Dyadic d n A B T) : T.root ∈ T.lines := by
  cases h <;> simp [Tree.leaf, Tree.fork]

theorem width_pos (h : Dyadic d n A B T) : 0 < n := by
  cases h <;> omega

theorem room (h : Dyadic d n A B T) : ∃ x, Inside A B x := by
  induction h with
  | leaf _ h => exact h
  | @fork _ _ _ C _ _ _ _ _ _ _ _ _ hl hr =>
    obtain ⟨x, hax, hx⟩ := hl
    obtain ⟨y, hy, hby⟩ := hr
    exact ⟨C.x, hax.mono (le_of_lt (Tip.after_pt.mp hx)), hby.mono (le_of_lt (Tip.before_pt.mp hy))⟩

theorem split_inside (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R) :
    Inside A B C.x := by
  obtain ⟨x, hax, hx⟩ := hl.room
  obtain ⟨y, hy, hby⟩ := hr.room
  exact ⟨hax.mono (le_of_lt (Tip.after_pt.mp hx)), hby.mono (le_of_lt (Tip.before_pt.mp hy))⟩

theorem inner_inside (h : Dyadic d n A B T) : ∀ P ∈ T.inner, Inside A B P.x := by
  induction h with
  | leaf => simp [Tree.leaf]
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    have hc := hl.split_inside hr
    intro P hp
    rcases mem_insert.mp hp with rfl | h
    · exact hc
    rcases mem_union.mp h with h | h
    · have hp := ihl P h
      exact ⟨hp.1, hc.2.mono (Tip.after_pt.mp hp.2).le⟩
    · have hp := ihr P h
      exact ⟨hc.1.mono (Tip.before_pt.mp hp.1).le, hp.2⟩

/-- Every chord is on or above both tips in signed coordinates.
The number incident at each tip equals the width. -/
structure AtTip (d : Bend) (n : ℕ) (A : Tip) (T : Tree) : Prop where
  side : ∀ w ∈ T.lines, d.sign A.level ≤ d.sign (A.eval w)
  count : incident T.lines A.eval A.level = n

private lemma tip_count {W U : Finset Wire} (hu : A.eval u = A.level)
    (hu' : u ∉ W) (hw : incident W A.eval A.level = n)
    (hs : ∀ w ∈ U, d.sign A.level < d.sign (A.eval w)) :
    incident (insert u (W ∪ U)) A.eval A.level = n + 1 := by
  have he : (U.filter fun w => A.eval w = A.level) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w h
    obtain ⟨hw, he⟩ := mem_filter.mp h
    exact (hs w hw).ne (by rw [he])
  have hn : u ∉ W.filter (fun w => A.eval w = A.level) := fun h => hu' (mem_filter.mp h).1
  unfold incident at *
  simp only [filter_insert, hu, ↓reduceIte, filter_union, he, union_empty,
    card_insert_of_notMem hn, hw]

/-- At the split the new root is strictly below the common vertex.
This remains true if one of the children starts or ends at infinity. -/
theorem root_lt_split (hf : ∃ P, A = .pt P ∨ B = .pt P)
    (ha : A.eval u = A.level) (hb : B.eval u = B.level)
    (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : d.sign R.root.slope < d.sign L.root.slope) :
    d.sign (height C.x u) < d.sign C.z := by
  have hc := hl.split_inside hr
  have hlc : height C.x L.root = C.z := hl.finish
  have hrc : height C.x R.root = C.z := hr.start
  have hB := tip_later hc.2 ho (by rw [hlc, hrc])
  rw [hr.finish] at hB
  have ne : u ≠ L.root := fun he => hB.ne (by rw [← he, hb])
  rw [← hlc]
  exact endpoint_test hc hf ne (by rw [ha, hl.start]) (by rw [hb]; exact hB.le)

theorem at_tips (h : Dyadic d n A B T) : AtTip d n A T ∧ AtTip d n B T := by
  induction h with
  | @leaf A B u hf room ha hb =>
    constructor <;> constructor <;> simp [Tree.leaf, incident, filter_singleton, ha, hb]
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    have hc := hl.split_inside hr
    have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
    have hL : u ∉ L.lines := fun h => hu.not_ge (ihl.2.side _ h)
    have hR : u ∉ R.lines := fun h => hu.not_ge (ihr.1.side _ h)
    have hA (w) (hw : w ∈ R.lines) : d.sign A.level < d.sign (A.eval w) := by
      rw [← hl.start]
      apply tip_earlier hc.1 (ho _ hl.root_mem _ hw)
      rw [show height C.x L.root = C.z from hl.finish]
      exact ihr.1.side _ hw
    have hB (w) (hw : w ∈ L.lines) : d.sign B.level < d.sign (B.eval w) := by
      rw [← hr.finish]
      apply tip_later hc.2 (ho _ hw _ hr.root_mem)
      rw [show height C.x R.root = C.z from hr.start]
      exact ihl.2.side _ hw
    constructor
    · refine ⟨?_, tip_count ha hL ihl.1.count hA⟩
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact le_of_eq (congrArg d.sign ha.symm)
      rcases mem_union.mp h with h | h
      · exact ihl.1.side _ h
      · exact (hA _ h).le
    · constructor
      · intro w hw
        rcases mem_insert.mp hw with rfl | h
        · exact le_of_eq (congrArg d.sign hb.symm)
        rcases mem_union.mp h with h | h
        · exact (hB _ h).le
        · exact ihr.2.side _ h
      · dsimp [Tree.fork]
        rw [union_comm]
        exact tip_count hb hR ihr.2.count hB

theorem disjoint_fork (hf : ∃ P, A = .pt P ∨ B = .pt P)
    (ha : A.eval u = A.level) (hb : B.eval u = B.level)
    (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
    u ∉ L.lines ∪ R.lines ∧ Disjoint L.lines R.lines := by
  have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
  constructor
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · exact hu.not_ge (hl.at_tips.2.side _ hm)
    · exact hu.not_ge (hr.at_tips.1.side _ hm)
  · exact disjoint_left.mpr fun w hw hw' => (ho w hw w hw').false

theorem card (h : Dyadic d n A B T) : T.lines.card = chords n := by
  induction h with
  | leaf => rfl
  | fork hf ha hb hl hr ho ihl ihr =>
    obtain ⟨hn, hd⟩ := disjoint_fork hf ha hb hl hr ho
    dsimp [Tree.fork]
    rw [card_insert_of_notMem hn, card_union_of_disjoint hd, ihl, ihr, chords_succ, two_mul]

/-- A wire less steep than every chord, on or above the right endpoint,
clears the whole block and lies strictly above the left endpoint. -/
theorem clear_from_right {e : Bend} (h : Dyadic e n A B T) (hb : d.sign B.level ≤ d.sign (B.eval v))
    (hs : ∀ u ∈ T.lines, d.sign v.slope < d.sign u.slope) :
    T.Clears d A B v ∧ d.sign A.level < d.sign (A.eval v) := by
  induction h with
  | @leaf A B u hf room ha he =>
    obtain ⟨x, hx⟩ := room
    have hu := hs u (mem_singleton_self _)
    have h₁ : d.sign (height x u) ≤ d.sign (height x v) := by
      by_contra! h
      have hh := tip_later hx.2 hu h.le
      rw [he] at hh
      exact hb.not_gt hh
    have h₂ := tip_earlier hx.1 hu h₁
    rw [ha] at h₂
    exact ⟨⟨h₂.le, hb, by simp [Tree.leaf]⟩, h₂⟩
  | @fork n A B C u L R hf ha he hl hr ho ihl ihr =>
    obtain ⟨hR, hC⟩ := ihr hb fun r hr => hs r (mem_insert_of_mem (mem_union_right _ hr))
    obtain ⟨hL, hA⟩ := ihl hC.le fun l hl => hs l (mem_insert_of_mem (mem_union_left _ hl))
    refine ⟨⟨hA.le, hb, ?_⟩, hA⟩
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hC
    rcases mem_union.mp hp with hp | hp
    · exact hL.2.2 _ hp
    · exact hR.2.2 _ hp

/-- Symmetric endpoint test for a wire steeper than every chord. -/
theorem clear_from_left {e : Bend} (h : Dyadic e n A B T) (ha : d.sign A.level ≤ d.sign (A.eval v))
    (hs : ∀ u ∈ T.lines, d.sign u.slope < d.sign v.slope) :
    T.Clears d A B v ∧ d.sign B.level < d.sign (B.eval v) := by
  induction h with
  | @leaf A B u hf room he hb =>
    obtain ⟨x, hx⟩ := room
    have hu := hs u (mem_singleton_self _)
    have h₁ : d.sign (height x u) ≤ d.sign (height x v) := by
      by_contra! h
      have hh := tip_earlier hx.1 hu h.le
      rw [he] at hh
      exact ha.not_gt hh
    have h₂ := tip_later hx.2 hu h₁
    rw [hb] at h₂
    exact ⟨⟨ha, h₂.le, by simp [Tree.leaf]⟩, h₂⟩
  | @fork n A B C u L R hf he hb hl hr ho ihl ihr =>
    obtain ⟨hL, hC⟩ := ihl ha fun l hl => hs l (mem_insert_of_mem (mem_union_left _ hl))
    obtain ⟨hR, hB⟩ := ihr hC.le fun r hr => hs r (mem_insert_of_mem (mem_union_right _ hr))
    refine ⟨⟨ha, hB.le, ?_⟩, hB⟩
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hC
    rcases mem_union.mp hp with hp | hp
    · exact hL.2.2 _ hp
    · exact hR.2.2 _ hp

theorem clear_left_half (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope)
    {r : Wire} (hm : r ∈ R.lines) : L.Clears d A (.pt C) r :=
  (hl.clear_from_right (hr.at_tips.1.side _ hm) (fun l h => ho l h r hm)).1

theorem clear_right_half (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope)
    {l : Wire} (hm : l ∈ L.lines) : R.Clears d (.pt C) B l :=
  (hr.clear_from_left (hl.at_tips.2.side _ hm) (ho l hm)).1

end Dyadic
end Unbalanced
