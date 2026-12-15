module

public import Unbalanced.Grid.Array

/-!
# Disjoint time intervals for the copies

All cross-copy secants have slopes between 1/2 and 2. This also applies
to vertices reset to the diagonal after the change of coordinates.
-/

@[expose] public section

namespace Unbalanced.Grid

open Finset Filter
open scoped Topology

variable {ω τ β L L' : ℚ} {I : Finset Index} {V : Finset Point}

def Across (P Q : Point) : Prop :=
  P.x < Q.x ∧ 1/2 < secant P Q ∧ secant P Q < 2

structure Room (I : Finset Index) (V : Finset Point) (ω τ : ℚ)
    (p : Index → Point → Point) : Prop where
  near : ∀ i ∈ I, ∀ P ∈ V, |(p i P).x| < τ ∧ |(p i P).z| < τ
  apart : ∀ i ∈ I, ∀ j ∈ I, centre ω i < centre ω j →
    ∀ P ∈ V, ∀ Q ∈ V, Across (p i P) (p j Q)

theorem Room.stable {α : Type*} [TopologicalSpace α] {a : α} {p : α → Index → Point → Point}
    (hc : ∀ i ∈ I, ∀ P ∈ V, Point.Continuous (fun t => p t i P) a)
    (h : Room I V ω τ (p a)) : ∀ᶠ t in 𝓝 a, Room I V ω τ (p t) := by
  have hn : ∀ᶠ t in 𝓝 a, ∀ i ∈ I, ∀ P ∈ V,
      |(p t i P).x| < τ ∧ |(p t i P).z| < τ := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun P hp => ?_
    have hP := hc i hi P hp
    exact (hP.x.abs.eventually_lt continuousAt_const (h.near i hi P hp).1).and
      (hP.z.abs.eventually_lt continuousAt_const (h.near i hi P hp).2)
  have he : ∀ᶠ t in 𝓝 a, ∀ i ∈ I, ∀ j ∈ I, centre ω i < centre ω j →
      ∀ P ∈ V, ∀ Q ∈ V, Across (p t i P) (p t j Q) := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases hij : centre ω i < centre ω j
    · have he' : ∀ᶠ t in 𝓝 a, ∀ P ∈ V, ∀ Q ∈ V, Across (p t i P) (p t j Q) := by
        refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
        obtain ⟨ht,hl,hr⟩ := h.apart i hi j hj hij P hp Q hq
        have hP := hc i hi P hp
        have hQ := hc j hj Q hq
        have hs : ContinuousAt (fun t => secant (p t i P) (p t j Q)) a :=
          (hQ.z.sub hP.z).div (hQ.x.sub hP.x) (sub_ne_zero.mpr ht.ne')
        exact (hP.x.eventually_lt hQ.x ht).and
          ((continuousAt_const.eventually_lt hs hl).and (hs.eventually_lt continuousAt_const hr))
      exact he'.mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [hn,he] with t hn' he'
  exact ⟨hn',he'⟩

theorem Separated.initial (hs : Separated ω τ β L L' I) (V : Finset Point) :
    Room I V ω τ (fun i => (copy ω 0 i).pt 0) := by
  constructor
  · intro i hi P _
    rw [centre_pt]
    exact ⟨hs.close i hi, hs.close i hi⟩
  · intro i _ j _ hij P _ Q _
    rw [centre_pt, centre_pt]
    simp [Across, secant, hij, div_self (sub_ne_zero.mpr hij.ne')]
    norm_num

theorem Separated.shrink (hs : Separated ω τ β L L' I) (V : Finset Point) :
    ∀ᶠ r in smallPos, Room I V ω τ (fun i => (copy ω 0 i).pt r) := by
  apply eventually_small
  apply Room.stable (p := fun r i => (copy ω 0 i).pt r) _ (hs.initial V)
  exact fun i hi P _ => (Map.const _).pt continuousAt_id P (hs.good i hi).pos.ne'

theorem Separated.room (hs : Separated ω τ β L L' I) (V : Finset Point)
    (p : ℚ → ℚ → Index → Point → Point)
    (hc : ∀ r, 0 < r → ∀ i ∈ I, ∀ P ∈ V, Point.Continuous (fun ε => p r ε i P) 0)
    (hz : ∀ r, 0 < r → ∀ i ∈ I, ∀ P ∈ V, p r 0 i P = (copy ω 0 i).pt r P) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, Room I V ω τ (p r ε) := by
  filter_upwards [hs.shrink V, eventually_pos] with r hr hpos
  apply eventually_small
  apply Room.stable (hc r hpos)
  constructor
  · intro i hi P hp
    rw [hz r hpos i hi P hp]
    exact hr.near i hi P hp
  · intro i hi j hj hij P hp Q hq
    rw [hz r hpos i hi P hp, hz r hpos j hj Q hq]
    exact hr.apart i hi j hj hij P hp Q hq

theorem Separated.room_pt (hs : Separated ω τ β L L' I) (V : Finset Point) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos,
      Room I V ω τ (fun i => (copy ω ε i).pt r) := by
  apply hs.room V (fun r ε i => (copy ω ε i).pt r) _ (by intros; rfl)
  exact fun _ _ i hi P _ => (copy_varies ω _ continuousAt_id rfl).pt
    continuousAt_const P (hs.good i hi).pos.ne'

end Unbalanced.Grid
