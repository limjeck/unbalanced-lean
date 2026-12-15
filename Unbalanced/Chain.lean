module

public import Unbalanced.Run

/-!
# Assemblies of blocks

The geometric operations combine two chains at a time. The predicate
`Admits` checks the effect of a *single* complete wire. It can therefore
be proved separately for each family of wires in the final arrangement.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A binary presentation of a string of blocks. -/
inductive Chain where
  | one (F : Block)
  | cat (L : Chain) (C : Point) (R : Chain)

namespace Chain

def first : Chain → Block
  | one F => F
  | cat L _ _ => L.first

def last : Chain → Block
  | one F => F
  | cat _ _ R => R.last

def start (T : Chain) := T.first.A
def finish (T : Chain) := T.last.B

def lines : Chain → Finset Wire
  | one F => F.T.lines
  | cat L _ R => L.lines ∪ R.lines

/-- Vertices other than the two ends of the chain. -/
def inner : Chain → Finset Point
  | one F => F.T.inner
  | cat L C R => insert C (L.inner ∪ R.inner)

def joints : Chain → Finset Point
  | one _ => ∅
  | cat L C R => insert C (L.joints ∪ R.joints)

/-- The lines of a transit through a joint have extreme slope relative
to the two root lines. Entry and exit wires are handled separately. -/
def Allowed (L R : Chain) (C : Point) (w : Wire) : Prop :=
  height C.x w = C.z → w ∉ L.last.T.lines → w ∉ R.first.T.lines →
    (w.slope < L.last.T.root.slope ∧ w.slope < R.first.T.root.slope) ∨
    (L.last.T.root.slope < w.slope ∧ R.first.T.root.slope < w.slope)

def Admits : Chain → Wire → Prop
  | one F, w => w ∈ F.T.lines ∨ F.T.Clears .lower F.A F.B w ∨ F.T.Clears .upper F.A F.B w
  | cat L C R, w => L.Admits w ∧ R.Admits w ∧ Allowed L R C w

/-- The drawing conditions involving consecutive blocks, before any
outside wires are considered. -/
def Fits : Chain → ℕ → Prop
  | one F, k => F.Width k
  | cat L C R, k => L.Fits k ∧ R.Fits k ∧ L.finish = .pt C ∧ R.start = .pt C ∧
    (L.last.d = .upper → R.first.n = k) ∧
    ∀ l ∈ L.last.T.lines, height C.x l = C.z →
      ∀ r ∈ R.first.T.lines, height C.x r = C.z →
        L.last.d.sign r.slope < L.last.d.sign l.slope

/-- A strictly curved chain of blocks with a common bend. -/
inductive Curved (d : Bend) : Chain → Prop
  | one {F : Block} (bend : F.d = d) : Curved d (.one F)
  | cat {L R : Chain} {C : Point} (left : Curved d L) (right : Curved d R)
      (finish : L.finish = .pt C) (start : R.start = .pt C)
      (order : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
      Curved d (.cat L C R)

/-- Uniform width check, with the smaller width allowed only below. -/
def Widths : Chain → ℕ → Prop
  | one F, k => F.Width k
  | cat L _ R, k => L.Widths k ∧ R.Widths k

/-- The wire clears every interior vertex strictly, with the indicated
weak endpoint comparisons. -/
def Clears (T : Chain) (d : Bend) (w : Wire) : Prop :=
  d.sign T.start.level ≤ d.sign (T.start.eval w) ∧
  d.sign T.finish.level ≤ d.sign (T.finish.eval w) ∧
  ∀ C ∈ T.inner, d.sign C.z < d.sign (height C.x w)

variable {T L R : Chain} {d : Bend} {w : Wire} {P C : Point} {S : Finset Wire} {k : ℕ}

theorem first_subset (T : Chain) : T.first.T.lines ⊆ T.lines := by
  induction T with
  | one => exact Subset.refl _
  | cat _ _ _ hl _ => exact hl.trans subset_union_left

theorem last_subset (T : Chain) : T.last.T.lines ⊆ T.lines := by
  induction T with
  | one => exact Subset.refl _
  | cat _ _ _ _ hr => exact hr.trans subset_union_right

theorem first_root (T : Chain) : T.first.T.root ∈ T.lines := T.first_subset T.first.shape.root_mem
theorem last_root (T : Chain) : T.last.T.root ∈ T.lines := T.last_subset T.last.shape.root_mem

theorem joint_inner (T : Chain) : T.joints ⊆ T.inner := by
  induction T with
  | one => exact empty_subset _
  | cat _ _ _ hl hr => exact insert_subset_insert _ (union_subset_union hl hr)

theorem run (ht : T.Fits k) (hm : T.lines ⊆ S) (ha : ∀ w ∈ S, T.Admits w) :
    Run S k T.first T.last := by
  induction T with
  | one F =>
    exact .single ht ⟨hm, fun w hw hn => Or.resolve_left (ha w hw) hn⟩
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, h₁, h₂, hw, ho⟩ := ht
    exact .join (ihl hl (subset_union_left.trans hm) fun w hw => (ha w hw).1)
      (ihr hr (subset_union_right.trans hm) fun w hw => (ha w hw).2.1)
      (P := C) ⟨h₁, h₂, hw, ho, fun w hw => (ha w hw).2.2⟩

theorem Curved.first_bend (h : T.Curved d) : T.first.d = d := by
  induction h with
  | one h => exact h
  | cat _ _ _ _ _ hl _ => exact hl

theorem Curved.last_bend (h : T.Curved d) : T.last.d = d := by
  induction h with
  | one h => exact h
  | cat _ _ _ _ _ _ hr => exact hr

theorem Widths.first_width (h : T.Widths k) : T.first.Width k := by
  induction T with
  | one => exact h
  | cat _ _ _ hl _ => exact hl h.1

theorem Curved.fits (h : T.Curved d) (hw : T.Widths k) : T.Fits k := by
  induction h with
  | one => exact hw
  | @cat L R C hl hr he hs ho ihl ihr =>
    refine ⟨ihl hw.1, ihr hw.2, he, hs, ?_, ?_⟩
    · intro hd
      have hh := hr.first_bend.trans (hl.last_bend.symm.trans hd)
      exact (Widths.first_width hw.2).resolve_right (fun h => by simp [hh] at h)
    · intro l h₁ _ r h₂ _
      rw [hl.last_bend]
      exact ho l (L.last_subset h₁) r (R.first_subset h₂)

theorem Fits.room (h : T.Fits k) : ∃ t, Inside T.start T.finish t := by
  induction T with
  | one F => exact F.shape.room
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := h
    obtain ⟨x, ha, hx⟩ := hl h₁
    obtain ⟨y, hy, hb⟩ := hr h₂
    rw [he, Tip.after_pt] at hx
    rw [hs, Tip.before_pt] at hy
    exact ⟨C.x, ha.mono hx.le, hb.mono hy.le⟩

theorem Fits.inner_inside (h : T.Fits k) (hp : P ∈ T.inner) : Inside T.start T.finish P.x := by
  induction T with
  | one F => exact F.shape.inner_inside _ hp
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := h
    obtain ⟨_, ha, hx⟩ := Fits.room h₁
    obtain ⟨_, hy, hb⟩ := Fits.room h₂
    rw [he, Tip.after_pt] at hx
    rw [hs, Tip.before_pt] at hy
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨ha.mono hx.le, hb.mono hy.le⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hA, hB⟩ := hl h₁ hp
      rw [he, Tip.after_pt] at hB
      exact ⟨hA, hb.mono (hB.trans hy).le⟩
    · obtain ⟨hA, hB⟩ := hr h₂ hp
      rw [hs, Tip.before_pt] at hA
      exact ⟨ha.mono (hx.trans hA).le, hB⟩

theorem Clears.admits (h : T.Clears d w) (hf : T.Fits k) : T.Admits w := by
  induction T with
  | one F =>
    cases d
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := hf
    have hc := h.2.2 C (mem_insert_self _ _)
    refine ⟨hl ⟨h.1, ?_, fun _ hp => h.2.2 _ (mem_insert_of_mem (mem_union_left _ hp))⟩ h₁,
      hr ⟨?_, h.2.1, fun _ hp => h.2.2 _ (mem_insert_of_mem (mem_union_right _ hp))⟩ h₂, ?_⟩
    · rw [he]; exact hc.le
    · rw [hs]; exact hc.le
    · exact fun hz => (hc.ne (congrArg d.sign hz.symm)).elim

theorem Clears.cat
    (hl : L.Clears d w) (hr : R.Clears d w)
    (hc : d.sign C.z < d.sign (height C.x w)) : (cat L C R).Clears d w := by
  refine ⟨hl.1, hr.2.1, ?_⟩
  intro P hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hc
  exact (mem_union.mp hp).elim (hl.2.2 P) (hr.2.2 P)

theorem Fits.clear_from_left (h : T.Fits k)
    (ha : d.sign T.start.level ≤ d.sign (T.start.eval w))
    (hs : ∀ u ∈ T.lines, d.sign u.slope < d.sign w.slope) :
    T.Clears d w ∧ d.sign T.finish.level < d.sign (T.finish.eval w) := by
  induction T with
  | one F => exact F.shape.clear_from_left ha hs
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, he, hj, _⟩ := h
    obtain ⟨hL, hc⟩ := ihl hl ha fun v hv => hs v (mem_union_left _ hv)
    rw [he] at hc
    obtain ⟨hR, hB⟩ := ihr hr (by rw [hj]; exact hc.le) fun v hv => hs v (mem_union_right _ hv)
    exact ⟨Clears.cat hL hR hc, hB⟩

theorem Fits.clear_from_right (h : T.Fits k)
    (hb : d.sign T.finish.level ≤ d.sign (T.finish.eval w))
    (hs : ∀ u ∈ T.lines, d.sign w.slope < d.sign u.slope) :
    T.Clears d w ∧ d.sign T.start.level < d.sign (T.start.eval w) := by
  induction T with
  | one F => exact F.shape.clear_from_right hb hs
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, he, hj, _⟩ := h
    obtain ⟨hR, hc⟩ := ihr hr hb fun v hv => hs v (mem_union_right _ hv)
    rw [hj] at hc
    obtain ⟨hL, hA⟩ := ihl hl (by rw [he]; exact hc.le) fun v hv => hs v (mem_union_left _ hv)
    exact ⟨Clears.cat hL hR hc, hA⟩

theorem Curved.tip_signs (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    d.sign T.start.level ≤ d.sign (T.start.eval w) ∧
    d.sign T.finish.level ≤ d.sign (T.finish.eval w) := by
  induction h with
  | @one F hd =>
    subst d
    exact ⟨F.shape.at_tips.1.side _ hm, F.shape.at_tips.2.side _ hm⟩
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨ha, hc⟩ := ihl hw.1 hm
      rw [he] at hc
      exact ⟨ha, ((hr.fits hw.2).clear_from_left (by rw [hs]; exact hc) (ho w hm)).2.le⟩
    · obtain ⟨hc, hb⟩ := ihr hw.2 hm
      rw [hs] at hc
      exact ⟨((hl.fits hw.1).clear_from_right (by rw [he]; exact hc)
        (fun v hv => ho v hv w hm)).2.le, hb⟩

/-- A chord passing through an extreme tip belongs to the extreme block. -/
theorem Curved.extreme (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    (T.start.eval w = T.start.level → w ∈ T.first.T.lines) ∧
    (T.finish.eval w = T.finish.level → w ∈ T.last.T.lines) := by
  induction h with
  | one => exact ⟨fun _ => hm, fun _ => hm⟩
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · have hC := (hl.tip_signs hw.1 hm).2
      rw [he] at hC
      have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
        (by rw [hs]; exact hC) (ho w hm)
      exact ⟨(ihl hw.1 hm).1, fun h => (hh.2.ne (congrArg d.sign h.symm)).elim⟩
    · have hC := (hr.tip_signs hw.2 hm).1
      rw [hs] at hC
      have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
        (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
      exact ⟨fun h => (hh.2.ne (congrArg d.sign h.symm)).elim, (ihr hw.2 hm).2⟩

/-- All other chords of a strictly curved chain are valid outside wires
for each block. This also covers nonconsecutive blocks. -/
theorem Curved.admits (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    T.Admits w := by
  induction h with
  | one => exact .inl hm
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · have hC := (hl.tip_signs hw.1 hm).2
      rw [he] at hC
      have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
        (by rw [hs]; exact hC) (ho w hm)
      refine ⟨ihl hw.1 hm, hh.1.admits (hr.fits hw.2), ?_⟩
      intro hz hn _
      exact (hn ((hl.extreme hw.1 hm).2 (by rw [he]; exact hz))).elim
    · have hC := (hr.tip_signs hw.2 hm).1
      rw [hs] at hC
      have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
        (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
      refine ⟨hh.1.admits (hl.fits hw.1), ihr hw.2 hm, ?_⟩
      intro hz _ hn
      exact (hn ((hr.extreme hw.2 hm).1 (by rw [hs]; exact hz))).elim

/-- A crossing at a junction is legitimate if the wire has extreme
slope throughout the chain. The strict exterior signs are retained. -/
theorem Fits.crossing (h : T.Fits k) (hm : C ∈ T.joints) (hc : height C.x w = C.z)
    (ho : ∀ u ∈ T.lines, d.sign u.slope < d.sign w.slope) :
    T.Admits w ∧ d.sign (T.start.eval w) < d.sign T.start.level ∧
      d.sign T.finish.level < d.sign (T.finish.eval w) := by
  let e := match d with | .upper => Bend.lower | .lower => Bend.upper
  have he (z) : e.sign z = -d.sign z := by cases d <;> simp [e]
  have rev (u) (hu : u ∈ T.lines) : e.sign w.slope < e.sign u.slope := by
    rw [he, he]; exact neg_lt_neg (ho _ hu)
  clear_value e
  induction T with
  | one => exact (notMem_empty _ hm).elim
  | cat L P R ihl ihr =>
    obtain ⟨hl, hr, h₁, h₂, _⟩ := h
    have ha : Allowed L R P w := by
      intro _ _ _
      have hL := ho _ (mem_union_left R.lines L.last_root)
      have hR := ho _ (mem_union_right L.lines R.first_root)
      cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hL hR
      · exact .inr ⟨hL, hR⟩
      · exact .inl ⟨hL, hR⟩
    have hL (hm : d.sign (L.finish.eval w) ≤ d.sign L.finish.level) :
        L.Admits w ∧ d.sign (L.start.eval w) < d.sign L.start.level := by
      have hh := hl.clear_from_right (d := e) (w := w)
        (by rw [he, he]; exact neg_le_neg hm) (fun u hu => rev u (mem_union_left _ hu))
      exact ⟨hh.1.admits hl, by simpa only [he, neg_lt_neg_iff] using hh.2⟩
    have hR (hm : d.sign R.start.level ≤ d.sign (R.start.eval w)) :
        R.Admits w ∧ d.sign R.finish.level < d.sign (R.finish.eval w) := by
      have hh := hr.clear_from_left hm (fun u hu => ho u (mem_union_right _ hu))
      exact ⟨hh.1.admits hr, hh.2⟩
    rcases mem_insert.mp hm with rfl | hm
    · obtain ⟨hL, hA⟩ := hL (by simp [h₁, hc])
      obtain ⟨hR, hB⟩ := hR (by simp [h₂, hc])
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨hL, hA, hP⟩ := ihl hl hm (fun u hu => ho u (mem_union_left _ hu))
        (fun u hu => rev u (mem_union_left _ hu))
      rw [h₁] at hP
      obtain ⟨hR, hB⟩ := hR (by rw [h₂]; exact hP.le)
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩
    · obtain ⟨hR, hP, hB⟩ := ihr hr hm (fun u hu => ho u (mem_union_right _ hu))
        (fun u hu => rev u (mem_union_right _ hu))
      rw [h₂] at hP
      obtain ⟨hL, hA⟩ := hL (by rw [h₁]; exact hP.le)
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩

theorem Curved.disjoint {C : Point} (h : Curved d (.cat L C R)) :
    Disjoint L.lines R.lines := by
  cases h with
  | cat _ _ _ _ ho => exact disjoint_left.mpr fun w hw hr => (ho w hw w hr).false

end Chain
end Unbalanced
