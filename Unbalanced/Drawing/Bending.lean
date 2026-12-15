module

public import Unbalanced.Drawing.View

/-!
# Bending the diagonal over the rationals

The vertical displacement from the diagonal uses the *old* time in the
quadratic. This keeps the construction rational even at anchors. After
division by the small parameter, the determinant of three sites has a
strict limiting sign given by the Vandermonde product.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter
open scoped Topology

namespace Picture

def fall (P : Point) := (P.x + 1)^2

noncomputable def speed (D : Picture) (P : Point) := fall P / (1 - (D.anchor P).slope)

noncomputable def bend (D : Picture) (ν : ℚ) : Motion :=
  ⟨fun P => if OnH P then
    let x := P.x + ν * D.speed P
    ⟨x, x - ν * fall P⟩
    else P, fun w => w⟩

variable {D : Picture} {P Q X : Point} {α L : ℚ}

@[simp] theorem bend_wire (D : Picture) (ν : ℚ) (w : Wire) : (D.bend ν).w w = w := rfl

@[simp] theorem bend_zero (D : Picture) : D.bend 0 = Motion.id := by
  suffices hh : (D.bend 0).p = Motion.id.p from congrArg (fun p => Motion.mk p Motion.id.w) hh
  funext P
  by_cases hp : OnH P
  · simp only [bend, Motion.id, hp, ↓reduceIte, zero_mul, add_zero, sub_zero]
    apply Point.ext
    · rfl
    · exact hp.symm
  · simp [bend, hp, Motion.id]

theorem bend_off (hn : ¬OnH P) (D : Picture) (ν : ℚ) : (D.bend ν).p P = P := by
  simp [bend, hn]

theorem bend_start (D : Picture) (ν : ℚ) : (D.bend ν).p (diag (-1)) = diag (-1) := by
  simp [bend, speed, fall, diag, OnH]

theorem bend_z (h : OnH P) (D : Picture) (ν : ℚ) :
    ((D.bend ν).p P).z = ((D.bend ν).p P).x - ν * fall P := by simp [bend, h]

theorem bend_hit_of
    (unique : ∀ P ∈ D.V, OnH P → ∀ u ∈ D.F, height P.x u = P.z →
      ∀ w ∈ D.F, height P.x w = P.z → u = w)
    (transverse : ∀ w ∈ D.F, w.slope ≠ 1) (ν : ℚ) :
    (D.bend ν).Incidences D.V D.F := by
  intro P hp w hw he
  by_cases hd : OnH P
  · have hs : (1 - w.slope) * D.speed P = fall P := by
      have ha := anchor_spec (D := D) (P := P) ⟨w,hw,he⟩
      rw [speed, unique _ hp hd _ ha.1 ha.2 _ hw he]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr (transverse _ hw).symm)
    simp only [bend, hd, ↓reduceIte, height]
    unfold height at he
    unfold OnH at hd
    linear_combination he + hd - ν * hs
  · rw [bend_off hd]; exact he

theorem Position.bend_hit (h : D.Position α L) (ν : ℚ) :
    (D.bend ν).Incidences D.V D.F :=
  bend_hit_of h.anchor (fun _ hw => (h.flight _ hw).transverse h.range) ν

theorem bend_varies (D : Picture) : Motion.Varies D.bend D.V D.F := by
  constructor
  · intro P _
    by_cases h : OnH P <;> constructor <;> simp only [bend, h, ↓reduceIte] <;> fun_prop
  · intro w _
    exact ⟨continuousAt_const, continuousAt_const⟩

theorem bend_chord (h : PairH D.V P Q) :
    Wire.Continuous (fun ν => chord ((D.bend ν).p P) ((D.bend ν).p Q)) 0 ∧
    chord ((D.bend 0).p P) ((D.bend 0).p Q) = ⟨1,0⟩ := by
  have hp := D.bend_varies.pt P h.1
  have hq := D.bend_varies.pt Q h.2.1
  have ht := h.2.2.2.2
  have hs : ContinuousAt (fun ν => secant ((D.bend ν).p P) ((D.bend ν).p Q)) 0 :=
    (hq.z.sub hp.z).div (hq.x.sub hp.x) (by simp [Motion.id, sub_ne_zero.mpr ht.ne'])
  constructor
  · exact ⟨hs,hp.z.sub (hs.mul hp.x)⟩
  · have hp' : P.z = P.x := h.2.2.1
    have hq' : Q.z = Q.x := h.2.2.2.1
    simp [Motion.id, chord, through, secant, hp', hq', div_self (sub_ne_zero.mpr ht.ne')]

private theorem exterior_det (h : PairH D.V P Q) (hx : X ∈ D.V)
    (ht : X.x < P.x ∨ Q.x < X.x) :
    ∀ᶠ ν in smallPos, (fall Q - fall P) * (((D.bend ν).p X).x - ((D.bend ν).p P).x) <
      (fall X - fall P) * (((D.bend ν).p Q).x - ((D.bend ν).p P).x) := by
  have hp := (D.bend_varies.pt P h.1).x
  have hq := (D.bend_varies.pt Q h.2.1).x
  have hx' := (D.bend_varies.pt X hx).x
  apply eventually_small
  apply ContinuousAt.eventually_lt
  · fun_prop
  · fun_prop
  · have hl := h.2.2.2.2
    have hpos : 0 < (X.x - P.x) * (X.x - Q.x) := by
      rcases ht with ht | ht
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans hl))
      · exact mul_pos (sub_pos.mpr (hl.trans ht)) (sub_pos.mpr ht)
    simp only [bend_zero, Motion.id, fall]
    linarith [mul_pos (sub_pos.mpr hl) hpos]

private theorem bend_above (h : PairH D.V P Q) (hx : X ∈ D.V) (hd : OnH X)
    (ht : X.x < P.x ∨ Q.x < X.x) :
    ∀ᶠ ν in smallPos, ((D.bend ν).p X).z < height ((D.bend ν).p X).x
      (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
  have ht' := (D.bend_varies.pt P h.1).x.eventually_lt (D.bend_varies.pt Q h.2.1).x
    (by simpa only [bend_zero, Motion.id] using h.2.2.2.2)
  filter_upwards [exterior_det h hx ht, eventually_pos, eventually_small ht'] with ν hdet hν hpq
  rw [chord, height_through, secant, div_mul_eq_mul_div, ← sub_lt_iff_lt_add', lt_div_iff₀
    (sub_pos.mpr hpq), bend_z h.2.2.1, bend_z h.2.2.2.1, bend_z hd]
  linear_combination ν * hdet

theorem bent_of (h : ∀ X ∈ D.V, X.z ≤ X.x) : ∀ᶠ ν in smallPos, Bent D.V (D.bend ν) := by
  have he : ∀ᶠ ν in smallPos, ∀ P ∈ D.V, ∀ Q ∈ D.V, PairH D.V P Q →
      Shallow (chord ((D.bend ν).p P) ((D.bend ν).p Q)) ∧ ∀ X ∈ D.V, X.x < P.x ∨ Q.x < X.x →
      ((D.bend ν).p X).z < height ((D.bend ν).p X).x
        (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
    refine (eventually_all_finset _).mpr fun P _ => (eventually_all_finset _).mpr fun Q _ => ?_
    by_cases hc : PairH D.V P Q
    · obtain ⟨hcont,hz⟩ := bend_chord hc
      have hn : ∀ᶠ ν in 𝓝 (0:ℚ), Shallow (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
        unfold Shallow
        simp only [eventually_and]
        exact ⟨continuousAt_const.eventually_lt hcont.slope (by rw [hz]; norm_num),
          hcont.slope.eventually_lt continuousAt_const (by rw [hz]; norm_num),
          hcont.intercept.abs.eventually_lt continuousAt_const (by rw [hz]; norm_num)⟩
      have ha : ∀ᶠ ν in smallPos, ∀ X ∈ D.V, X.x < P.x ∨ Q.x < X.x →
          ((D.bend ν).p X).z < height ((D.bend ν).p X).x
            (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
        refine (eventually_all_finset _).mpr fun X hx => ?_
        by_cases ht : X.x < P.x ∨ Q.x < X.x
        · by_cases hd : OnH X
          · exact (bend_above hc hx hd ht).mono fun _ hh _ => hh
          · have hv := D.bend_varies.pt X hx
            have hh := hv.z.eventually_lt (hcont.height hv.x)
              (by rw [hz, bend_zero]; simpa [Motion.id, height] using (h X hx).lt_of_ne hd)
            exact (eventually_small hh).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (ht h).elim
      exact ((eventually_small hn).and ha).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hc h).elim
  filter_upwards [he] with ν hh
  exact ⟨fun _ _ hp => (hh _ hp.1 _ hp.2.1 hp).1,fun _ _ hp => (hh _ hp.1 _ hp.2.1 hp).2⟩

theorem Position.bent (h : D.Position α L) : ∀ᶠ ν in smallPos, Bent D.V (D.bend ν) :=
  bent_of h.under

theorem Position.view (h : D.Position α L) : ∀ᶠ ν in smallPos, View D.V D.F (D.bend ν) := by
  have hk := D.bend_varies.keeps (by rw [bend_zero]; exact Motion.id_keeps _ _)
    (Eventually.of_forall h.bend_hit)
  filter_upwards [h.bent,hk] with ν hb hk
  exact ⟨hk,hb,fun w hw hd => ((le_abs_self _).trans_lt
    ((h.flight w hw).low h.range.steep hd)).trans h.range.small,
    fun w hw hd => h.range.steep.trans ((h.flight w hw).high h.range.small hd)⟩

end Picture
end Unbalanced
