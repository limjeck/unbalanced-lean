module

public import Unbalanced.Narrow

/-!
# A cell with exceptional entries

For both the first lower cell and the steep ascent, the chords starting
at the left endpoint need special slopes. The remaining chords receive
consecutive indices. At width `n+1` the left subtree again has exceptional
entries and the right subtree is an ordinary block.
-/

@[expose] public section

namespace Unbalanced

open Finset

def nonentries (P : Point) (W : Finset Wire) := W.filter fun w => height P.x w ≠ P.z

theorem nonentries_union (P : Point) (U V : Finset Wire)
    (hv : ∀ w ∈ V, height P.x w ≠ P.z) :
    nonentries P (U ∪ V) = nonentries P U ∪ V := by
  unfold nonentries
  rw [filter_union, filter_eq_self.mpr hv]

/-- Number of nonentry chords in a width-n block. -/
def freeCount (n : ℕ) := chords n - n

theorem freeCount_succ (n : ℕ) : freeCount (n + 1) = freeCount n + chords n := by
  have h : n ≤ chords n := by
    unfold chords
    have := Nat.lt_two_pow_self (n := n)
    omega
  unfold freeCount
  rw [chords_succ]
  omega

theorem nonentry_count (k : ℕ) : J k - k = freeCount k + chords k := by
  have h : k ≤ chords k := by
    unfold chords
    have := Nat.lt_two_pow_self (n := k)
    omega
  unfold freeCount J
  omega

/-- Entry slopes are numbered by length starting with the shortest.
At every split on this spine, the right child enters the allowed region. -/
structure EntryPlan (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P : Point) (k N : ℕ) : Prop where
  plan : Plan d D f 0 N
  order : ∀ i, i + 1 < k → d.sign (e (i + 1)) < d.sign (e i)
  gap : ∀ Q, D Q → ∀ i < k, ∀ j < N, d.sign (f j Q) < d.sign (e i)
  stays : ∀ Q C, D Q → P.x < C.x → C.x < Q.x → ∀ j < N,
    height C.x (through Q (f j Q)) = C.z → D C

variable {d : Bend} {D : Point → Prop} {f : Aim} {e : ℕ → ℚ}
  {P Q C : Point} {k N n : ℕ} {L R : Tree}

/-- Information preserved on the entry spine. -/
structure EntryBlock (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P Q : Point) (n N : ℕ) (T : Tree) : Prop where
  shape : Dyadic d n (.pt P) (.pt Q) T
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f 0 (freeCount n) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < n, v.slope = e i
  after : ∀ v ∈ T.lines, ∀ j, freeCount n ≤ j → j < N → d.sign (f j Q) < d.sign v.slope

private theorem right_not_entry (hl : Dyadic d n (.pt P) (.pt C) L)
    (hr : Dyadic d n (.pt C) (.pt Q) R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
    ∀ w ∈ R.lines, height P.x w ≠ P.z := by
  intro w hw he
  have h := (hl.clear_from_right (hr.at_tips.1.side w hw) (fun l h => ho l h w hw)).2
  exact h.ne (congrArg d.sign he.symm)

theorem EntryPlan.block (pl : EntryPlan d D f e P k N) (hn : 0 < n) (hnk : n ≤ k)
    (hN : freeCount n ≤ N) (hq : D Q) (ht : P.x < Q.x) (hroot : secant P Q = e (n - 1)) :
    ∃ T : Tree, EntryBlock d D f e P Q n N T := by
  induction n generalizing Q with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_sub_cancel] at hroot
    let u := through P (e n)
    have hu : height P.x u = P.z := height_through_self _ _
    have hv : height Q.x u = Q.z := by
      unfold u
      rw [← hroot]
      exact chord_right ht.ne
    rcases Nat.eq_zero_or_pos n with hz | hn'
    · subst n
      refine ⟨Tree.leaf u, .leaf ⟨P, .inl rfl⟩ ?_ hu hv, by simp [Tree.leaf], ?_, ?_, ?_⟩
      · obtain ⟨t, h₁, h₂⟩ := exists_between ht
        exact ⟨t, h₁, h₂⟩
      · have he : nonentries P (Tree.leaf u).lines = ∅ := by
          simp [nonentries, Tree.leaf, filter_singleton, hu]
        rw [he]
        exact ⟨fun _ => 0, by simp, by simp⟩
      · intro w hw _
        rw [mem_singleton.mp hw]
        exact ⟨0, by omega, rfl⟩
      · intro w hw j _ hj
        rw [mem_singleton.mp hw]
        exact pl.gap Q hq 0 (by omega) j hj
    rw [freeCount_succ] at hN
    let m := mid (freeCount n) n
    have hmn := mid_bounds (freeCount n) hn'
    have hm : m < N := (mid_bounds _ hn').2.trans_le hN
    have h₁ : d.sign (secant P Q) < d.sign (e (n - 1)) := by
      rw [hroot]
      simpa only [Nat.sub_add_cancel hn'] using pl.order (n - 1) (by omega)
    have h₂ : d.sign (f m Q) < d.sign (secant P Q) := by
      rw [hroot]; exact pl.gap Q hq n (by omega) m hm
    obtain ⟨C, hpc, hcq, ec, eq⟩ := split_between ht h₁ h₂
    have hc := pl.stays Q C hq hpc hcq m hm eq
    have sl := secant_eq hpc.ne (height_through_self _ _) ec
    have sr := secant_eq hcq.ne eq (height_through_self _ _)
    rw [slope_through, pl.plan.consistent m (by omega) hm Q C hq hc eq] at sr
    obtain ⟨L, hl⟩ := ih hn' (by omega) (by omega) hc hpc sl
    obtain ⟨R, hr⟩ := (pl.plan.restrict (Nat.zero_le (freeCount n)) hN).build hn' hc hq hcq sr
    have ho (l) (hl' : l ∈ L.lines) (r) (hr' : r ∈ R.lines) :
        d.sign r.slope < d.sign l.slope :=
      lt_of_le_of_lt (hr.slopes r hr').2 (hl.after l hl' _ le_rfl (by omega))
    have no := right_not_entry hl.shape hr.shape ho
    refine ⟨.fork C u L R, .fork ⟨P, .inl rfl⟩ hu hv hl.shape hr.shape ho, ?_, ?_, ?_, ?_⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl | hV
      · exact hc
      exact (mem_union.mp hV).elim (hl.inside V) (hr.inside V)
    · have hne : nonentries P (insert u (L.lines ∪ R.lines)) = nonentries P (L.lines ∪ R.lines) :=
        by simp [nonentries, filter_insert, hu]
      dsimp only [Tree.fork]
      rw [hne, nonentries_union _ _ _ no, freeCount_succ]
      exact hl.tags.union hr.tags (by omega) (by omega)
    · intro v hvm he
      rcases mem_insert.mp hvm with rfl | hvm
      · exact ⟨n, by omega, rfl⟩
      rcases mem_union.mp hvm with h | h
      · obtain ⟨i, hi, he⟩ := hl.entries v h he
        exact ⟨i, by omega, he⟩
      · exact (no v h he).elim
    · intro v hvm j hle hj
      rw [freeCount_succ] at hle
      have hh (r) (hr' : r ∈ R.lines) : d.sign (f j Q) < d.sign r.slope :=
        lt_of_lt_of_le (pl.plan.ordered Q hq _ j (by omega) (by omega) hj) (hr.slopes r hr').1
      rcases mem_insert.mp hvm with rfl | hvm
      · exact pl.gap Q hq n (by omega) j hj
      rcases mem_union.mp hvm with h | h
      · exact (hh _ hr.shape.root_mem).trans (ho v h _ hr.shape.root_mem)
      · exact hh _ h

/-- Output of a cell split. The `k` special entries are exactly the
chords through `P`. All other chords carry an index from the plan. -/
structure EntryCell (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P Q : Point) (k N : ℕ) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt Q
  curved : T.Curved d
  widths : T.Widths k
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f 0 (J k - k) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < k, v.slope = e i
  after : ∀ v ∈ T.lines, ∀ j, J k - k ≤ j → j < N → d.sign (f j Q) < d.sign v.slope
  first_width : T.first.n = k
  last_width : T.last.n = k
  card : T.lines.card = J k

theorem EntryPlan.cell (pl : EntryPlan d D f e P k N) (hk : 0 < k)
    (hN : J k - k ≤ N) (hq : D Q) (ht : P.x < Q.x)
    (h₁ : d.sign (secant P Q) < d.sign (e (k - 1)))
    (h₂ : d.sign (f (mid (freeCount k) k) Q) < d.sign (secant P Q)) :
    ∃ T : Chain, EntryCell d D f e P Q k N T := by
  rw [nonentry_count] at hN
  let m := mid (freeCount k) k
  have hm' := mid_bounds (freeCount k) hk
  have hm : m < N := hm'.2.trans_le hN
  obtain ⟨C, hpc, hcq, ec, eq⟩ := split_between ht h₁ h₂
  have hc := pl.stays Q C hq hpc hcq m hm eq
  have sl := secant_eq hpc.ne (height_through_self _ _) ec
  have sr := secant_eq hcq.ne eq (height_through_self _ _)
  rw [slope_through, pl.plan.consistent m (by omega) hm Q C hq hc eq] at sr
  obtain ⟨L, hl⟩ := pl.block hk le_rfl (by omega) hc hpc sl
  obtain ⟨R, hr⟩ := (pl.plan.restrict (Nat.zero_le (freeCount k)) hN).build hk hc hq hcq sr
  have ho (l) (hl' : l ∈ L.lines) (r) (hr' : r ∈ R.lines) :
      d.sign r.slope < d.sign l.slope :=
    lt_of_le_of_lt (hr.slopes r hr').2 (hl.after l hl' _ le_rfl (by omega))
  have no := right_not_entry hl.shape hr.shape ho
  let A : Block := ⟨.pt P, .pt C, d, k, L, hl.shape⟩
  let B : Block := ⟨.pt C, .pt Q, d, k, R, hr.shape⟩
  have curve : Chain.Curved d (.cat (.one A) C (.one B)) := .cat (.one rfl) (.one rfl) rfl rfl ho
  refine ⟨.cat (.one A) C (.one B), rfl, rfl, curve, ⟨.inl rfl, .inl rfl⟩,
    ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro V hV
    rcases mem_insert.mp hV with rfl | hV
    · exact hc
    exact (mem_union.mp hV).elim (hl.inside V) (hr.inside V)
  · change Assigned D f 0 _ (nonentries P (L.lines ∪ R.lines))
    rw [nonentries_union _ _ _ no, nonentry_count]
    exact hl.tags.union hr.tags (by omega) (by omega)
  · intro v hvm he
    rcases mem_union.mp hvm with h | h
    · exact hl.entries v h he
    · exact (no v h he).elim
  · intro v hvm j hle hj
    rw [nonentry_count] at hle
    have hh (r) (hr' : r ∈ R.lines) : d.sign (f j Q) < d.sign r.slope :=
      lt_of_lt_of_le (pl.plan.ordered Q hq _ j (by omega) (by omega) hj) (hr.slopes r hr').1
    rcases mem_union.mp hvm with h | h
    · exact (hh _ hr.shape.root_mem).trans (ho v h _ hr.shape.root_mem)
    · exact hh _ h
  · rw [Chain.lines, card_union_of_disjoint curve.disjoint]
    change L.lines.card + R.lines.card = J k
    rw [hl.shape.card, hr.shape.card, J, two_mul]

end Unbalanced
