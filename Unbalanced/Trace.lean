module

public import Unbalanced.Rank

/-!
# Joining blocks

A trace is a binary concatenation of open pieces. It records the initial
and final ranks and the total variation of the rank at the joins. The
variation is the exact number of compensating wires still to be added.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter

/-- All secants from `(x,z)` to the band have bounded absolute slope,
and both edges pass through the point. -/
def Band.Pinned (E : Band) (x z : ℚ) : Prop :=
  ∃ M : ℚ, ∀ y, |E.lo y - z| ≤ M * |y - x| ∧ |E.hi y - z| ≤ M * |y - x|

/-- Rank change at one junction. -/
def jump (c d : ℕ) := (c - d) + (d - c)

/-- A finite sequence of blocks over a set of times. The parameters
after the domain are the left rank, right rank and total variation. -/
inductive Trace (S : Finset Wire) (k : ℕ) (E : Band) : Set ℚ → ℕ → ℕ → ℕ → Prop
  | block {D : Set ℚ} {b : ℕ}
      (inside : ∀ x ∈ D, Slice S k b x (E.lo x) (E.hi x)) :
      Trace S k E D b b 0
  | join {D : Set ℚ} {x z : ℚ} {a b c d i j : ℕ}
      (hx : x ∈ D) (pin : E.Pinned x z) (meet : Junction S k b c x z)
      (left : Trace S k E {y ∈ D | y < x} a b i)
      (right : Trace S k E {y ∈ D | x < y} c d j) :
      Trace S k E D a d (i + j + jump b c)

variable {S : Finset Wire} {E : Band} {D : Set ℚ} {x z s : ℚ}
  {a b c d i j k n : ℕ} {w : Wire}

theorem Band.Pinned.eq (pin : E.Pinned x z) : E.lo x = z ∧ E.hi x = z := by
  obtain ⟨M, h⟩ := pin
  simpa [sub_eq_zero] using h x

/-- No uncompensated join means the number of wires below the band
is invariant from start to finish. -/
theorem Trace.constant (tr : Trace S k E D a b n) (hn : n = 0) :
    a = b ∧ ∀ x ∈ D, Slice S k a x (E.lo x) (E.hi x) := by
  induction tr with
  | block inside => exact ⟨rfl, inside⟩
  | @join D x z a b c d i j hx pin meet left right ihl ihr =>
    unfold jump at hn
    obtain ⟨rfl, hl⟩ := ihl (by omega)
    obtain ⟨rfl, hr⟩ := ihr (by omega)
    have he : a = c := by omega
    subst c
    refine ⟨rfl, fun y hy => ?_⟩
    rcases lt_trichotomy y x with h | rfl | h
    · exact hl y ⟨hy, h⟩
    · rw [pin.eq.1, pin.eq.2]
      exact meet.slice
    · exact hr y ⟨hy, h⟩

theorem Trace.insert_outside (tr : Trace S k E D a b n) (hw : w ∉ S)
    (ho : ∀ x ∈ D, Outside d w x (E.lo x) (E.hi x)) :
    Trace (insert w S) k E D (a + d) (b + d) n := by
  induction tr with
  | block inside =>
    exact .block fun x hx => (inside x hx).insert_outside hw (ho x hx)
  | @join D x z a b c e i j hx pin meet left right ihl ihr =>
    have hout := ho x hx
    rw [pin.eq.1, pin.eq.2] at hout
    have hh := Trace.join hx pin (meet.insert_outside hw hout)
      (ihl fun y hy => ho y hy.1) (ihr fun y hy => ho y hy.1)
    rw [show jump (b + d) (c + d) = jump b c by unfold jump; omega] at hh
    exact hh

/-- A new wire below the band on exactly one side of the junction.
The variables `a` and `b` are its left and right rank contributions. -/
structure Transit (S : Finset Wire) (E : Band) (s x : ℚ) (w : Wire) (a b : ℕ) : Prop where
  fresh : w ∉ S
  direction : (s < w.slope ∧ a = 1 ∧ b = 0) ∨ (w.slope < s ∧ a = 0 ∧ b = 1)
  left : ∀ y < x, Outside a w y (E.lo y) (E.hi y)
  right : ∀ y > x, Outside b w y (E.lo y) (E.hi y)

/-- Choose a rational slope steeper than all secants from this junction
and all slopes already used. -/
theorem Band.Pinned.transit (pin : E.Pinned x z) (S : Finset Wire) (s : ℚ) :
    (∃ w, Transit S E s x w 1 0 ∧ height x w = z) ∧
    (∃ w, Transit S E s x w 0 1 ∧ height x w = z) := by
  obtain ⟨M, hM⟩ := pin
  have ev : ∀ᶠ m : ℚ in atTop, ∀ w ∈ S, |w.slope| < m :=
    (eventually_all_finset S).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨m, hm, hs, hbig⟩ :=
    (ev.and ((eventually_gt_atTop |s|).and (eventually_gt_atTop M))).exists
  rw [abs_lt] at hs
  let up : Wire := ⟨m, z - m * x⟩
  let down : Wire := ⟨-m, z - -m * x⟩
  have lower (y : ℚ) (hy : y < x) : height y up < E.lo y ∧ E.hi y < height y down := by
    obtain ⟨hl, hh⟩ := hM y
    rw [abs_of_neg (sub_neg.mpr hy), abs_le] at hl hh
    have h := mul_lt_mul_of_pos_right hbig (sub_pos.mpr hy)
    dsimp [up, down, height]
    constructor <;> linarith
  have higher (y : ℚ) (hy : x < y) : E.hi y < height y up ∧ height y down < E.lo y := by
    obtain ⟨hl, hh⟩ := hM y
    rw [abs_of_pos (sub_pos.mpr hy), abs_le] at hl hh
    have h := mul_lt_mul_of_pos_right hbig (sub_pos.mpr hy)
    dsimp [up, down, height]
    constructor <;> linarith
  constructor
  · refine ⟨up, ⟨?_, .inl ⟨hs.2, rfl, rfl⟩,
      fun y hy => .inl ⟨rfl, (lower y hy).1⟩, fun y hy => .inr ⟨rfl, (higher y hy).1⟩⟩,
      by simp [height, up]⟩
    intro hu
    exact (lt_irrefl m) (abs_lt.mp (hm up hu)).2
  · refine ⟨down, ⟨?_, .inr ⟨hs.1, rfl, rfl⟩,
      fun y hy => .inr ⟨rfl, (lower y hy).2⟩, fun y hy => .inl ⟨rfl, (higher y hy).2⟩⟩,
      by simp [height, down]⟩
    intro hd
    exact (lt_irrefl (-m)) (abs_lt.mp (hm down hd)).1

/-- Correct one unbalanced junction without changing the rank jumps
at any other junction, even if they already carry transits. -/
theorem Trace.compensate_one (tr : Trace S k E D a b n) (hn : 0 < n) (s : ℚ) :
    ∃ (x : ℚ) (w : Wire) (r t : ℕ), x ∈ D ∧ Transit S E s x w r t ∧
      Trace (insert w S) k E D (a + r) (b + t) (n - 1) := by
  induction tr with
  | block => omega
  | @join D x z a b c d i j hx pin meet left right ihl ihr =>
    by_cases hi : 0 < i
    · obtain ⟨y, v, r, t, hy, hv, hl⟩ := ihl hi
      have hout := hv.right x hy.2
      rw [pin.eq.1, pin.eq.2] at hout
      have hr := right.insert_outside hv.fresh fun u hu => hv.right u (hy.2.trans hu.2)
      refine ⟨y, v, r, t, hy.1, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i - 1 + j + jump (b + t) (c + t) by unfold jump; omega]
      exact .join hx pin (meet.insert_outside hv.fresh hout) hl hr
    by_cases hj : 0 < j
    · obtain ⟨y, v, r, t, hy, hv, hr⟩ := ihr hj
      have hout := hv.left x hy.2
      rw [pin.eq.1, pin.eq.2] at hout
      have hl := left.insert_outside hv.fresh fun u hu => hv.left u (hu.2.trans hy.2)
      refine ⟨y, v, r, t, hy.1, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + (j - 1) + jump (b + r) (c + r) by unfold jump; omega]
      exact .join hx pin (meet.insert_outside hv.fresh hout) hl hr
    unfold jump at hn
    by_cases hbc : b < c
    · obtain ⟨v, hv, he⟩ := (pin.transit S s).1
      refine ⟨x, v, 1, 0, hx, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + j + jump (b + 1) (c + 0) by unfold jump; omega]
      exact .join hx pin (meet.insert_transit hv.fresh he (by decide : 1 + 0 = 1))
        (left.insert_outside hv.fresh fun u hu => hv.left u hu.2)
        (right.insert_outside hv.fresh fun u hu => hv.right u hu.2)
    · obtain ⟨v, hv, he⟩ := (pin.transit S s).2
      refine ⟨x, v, 0, 1, hx, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + j + jump (b + 0) (c + 1) by unfold jump; omega]
      exact .join hx pin (meet.insert_transit hv.fresh he (by decide : 0 + 1 = 1))
        (left.insert_outside hv.fresh fun u hu => hv.left u hu.2)
        (right.insert_outside hv.fresh fun u hu => hv.right u hu.2)

/-- Conditions at infinity. The first band uses the lowest k parallel
wires and the last uses the highest k. -/
structure Ends (S : Finset Wire) (k : ℕ) (s : ℚ) (a b : ℕ) : Prop where
  start : a = above S Wire.slope s
  finish : b = below S Wire.slope s + k
  parallel : incident S Wire.slope s = 2 * k

theorem Ends.insert_transit (h : Ends S k s a b) (t : Transit S E s x w c d) :
    Ends (insert w S) k s (a + c) (b + d) := by
  rcases h with ⟨rfl, rfl, hcount⟩
  unfold incident at hcount
  constructor <;> simp only [above, below, incident] <;> rw [count_insert t.fresh] <;>
    rcases t.direction with ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ <;>
    simp [hh, hh.not_gt, hh.ne, hh.ne', hcount]
  omega

/-- After compensation, constancy of the rank forces the size and the
two side counts at infinity. -/
theorem Ends.size_and_central (h : Ends S k s b b) :
    S.card = 2 * b + k ∧ Central S k s := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have := counts_sum S Wire.slope s
  refine ⟨by omega, ⟨by omega, by omega, ?_⟩⟩
  unfold Gap
  omega

/-- Rank lemma, including the addition of exactly one wire per unit of
total rank variation. The result also retains the class needed for padding. -/
theorem Trace.complete (tr : Trace S k E Set.univ a b n) (ends : Ends S k s a b) :
    ∃ T : Finset Wire, T.card = S.card + n ∧ GoodSweep T k ∧ Central T k s := by
  induction n generalizing S a b with
  | zero =>
    obtain ⟨rfl, hall⟩ := tr.constant rfl
    obtain ⟨hcard, hc⟩ := ends.size_and_central
    exact ⟨S, rfl, ⟨fun x _ => (hall x (Set.mem_univ _)).gap hcard, hc.parallel⟩, hc⟩
  | succ n ih =>
    obtain ⟨x, v, r, t, _, hv, tr'⟩ := tr.compensate_one (Nat.succ_pos n) s
    obtain ⟨T, hT, hg, hc⟩ := ih tr' (ends.insert_transit hv)
    rw [card_insert_of_notMem hv.fresh] at hT
    exact ⟨T, by omega, hg, hc⟩

end Unbalanced
