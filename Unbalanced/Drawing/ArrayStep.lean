module

public import Unbalanced.Drawing.Collect

/-!
# Input to a step of the construction

Apply the array lemma to every descending wire of the incoming drawing.
The copy in each position is reset to H, and all copies are joined
before constructing the new arcs.
-/

@[expose] public section

namespace Unbalanced

open Finset Filter

/-- The drawing property used in the induction on depth. -/
def Constructible (k : ℕ) (c : Counts) : Prop :=
  ∀ α L : ℚ, Range α L → ∃ D : Picture, D.Ready k c α L

namespace Step

/-- The parameter t is a tolerance for constructing the upper arcs. -/
structure Parameters (ω L t : ℚ) : Prop where
  pos : 0 < ω
  small : ω ≤ 1
  steep : 2 < L
  tolerance : 0 < t
  narrow : t ≤ ω / 100000
  margin : 100*t ≤ 3 - L

variable {ω L t : ℚ} {q k : ℕ} {c : Counts}

theorem Parameters.range (h : Parameters ω L t) : Range (ω/100) L :=
  ⟨by linarith [h.pos], by linarith [h.small], h.steep, by linarith [h.margin,h.tolerance]⟩

theorem parameters (hω : 0 < ω) (h₁ : ω ≤ 1) (hl : 2 < L) (hu : L < 3) :
    ∃ t, Parameters ω L t := by
  refine ⟨min (ω/100000) ((3-L)/100),hω,h₁,hl,lt_min (by linarith) (by linarith),
    min_le_left _ _, ?_⟩
  linarith [min_le_right (ω/100000) ((3-L)/100)]

/-- Required positions and strict concavity of the prescribed sites. -/
structure Sites (x m t : ℚ) (V : Finset Point) : Prop where
  near : ∀ P ∈ V, |P.x - x| < t/100 ∧ |P.z| < t/100
  shape : ConcaveSites (m-t) (m+t) V

/-- The incoming vertices and all the crossings on the new upper arcs. -/
structure Input (ω L t : ℚ) (D : Picture) (W E : Finset Point) : Prop where
  pos : D.Position (ω/100) L
  near : ∀ P ∈ D.V, Tiny ω P
  west : Sites 1 (-ω) t W
  east : Sites 2 3 t E
  crosses : ∀ w ∈ D.F, Desc w →
    (∃ P ∈ W, height P.x w = P.z) ∧ (∃ Q ∈ E, height Q.x w = Q.z)

/-- The counts for the q² joined copies, before adding the new arcs. -/
structure Copies (k q : ℕ) (c : Counts) (ω L t : ℚ) (D : Picture) (W E : Finset Point)
    : Prop extends Input ω L t D W E where
  build : D.Flexible k (q^2 * c.B + (q^2 - 1) * chords k)
  fixed : D.F.card ≤ q^2 * c.T
  sources : D.src.card = q^2 * c.m
  off : ∀ P ∈ D.src, ¬OnH P
  first : W.card ≤ q * c.T
  second : E.card ≤ q * c.T

open Grid

theorem copies (hk : 0 < k) (hq : 0 < q) (h : Parameters ω L t)
    (hc : Constructible k c) :
    ∃ D W E, Copies k q c ω L t D W E := by
  let L' := (3+L)/2
  have hl : L < L' := by dsimp [L']; linarith [h.range.room]
  obtain ⟨η,A,B,hp⟩ := pack q h.pos (by linarith [h.tolerance] : 0 < t/100) h.range.pos hl
  have hr : Range η L' :=
    ⟨hp.pos,hp.small,h.steep.trans hl,by dsimp [L']; linarith [h.range.room]⟩
  obtain ⟨D,hD⟩ := hc _ _ hr
  let I := A ×ˢ B
  have hcard : I.card = q^2 := by unfold I; rw [card_product,hp.rows,hp.cols,sq]
  have hne : I.Nonempty := card_pos.mp (hcard ▸ pow_pos hq 2)
  have hm (w) (hw : w ∈ D.descending) : |w.slope| ≤ η := by
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    exact ((hD.pos.flight _ hw).low hr.steep hd).le
  have hw : -ω - t < -ω ∧ -ω < -ω + t := by constructor <;> linarith [h.tolerance]
  have he : 3 - t < 3 ∧ 3 < 3 + t := by constructor <;> linarith [h.tolerance]
  obtain ⟨r,hr',ha,hn⟩ := (eventually_pos.and
    ((hp.array (by linarith [hr.steep]) hw he hm hD.distinct).and
      (hp.room hD.pos h.range))).exists
  have hpos := (eventually_all_finset I).mpr (fun i hi => hp.position hD.pos h.range hi hr')
  obtain ⟨ε,harr,hroom,hc'⟩ := (ha.and (hn.and hpos)).exists
  let f := Packed.resetCopy D ω r ε
  let S := fun i => D.map (f i)
  have hap (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : Grid.centre ω i < Grid.centre ω j) :
      (S i).Apart (S j) := by
    intro P hP Q hQ
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hP
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hQ
    exact hroom.apart i hi j hj hij X hx Y hy
  have hpositions (i) (hi : i ∈ I) : (S i).Position (ω/100) L := (hc' i hi).2
  have hoff (i) (hi : i ∈ I) (P) (hP : P ∈ (S i).src) : ¬OnH P := by
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hP
    exact ((hc' i hi).1.onH X (hD.pos.sources hx)).not.mpr (hD.off X hx)
  obtain ⟨U,hu⟩ := Picture.collect (c := c) hk hne hp.sep.distinct hap hpositions
    (fun i hi => hD.build.change (hc' i hi).1) (fun _ _ => card_image_le.trans hD.fixed)
    (fun i hi => (hD.pos.card_src (hc' i hi).1.keeps).trans hD.sources) hoff
  let W := (west h.pos).sites B D.descending r ε
  let E := (east ω).sites A D.descending r ε
  have hsize : D.descending.card ≤ c.T := (card_filter_le _ _).trans hD.fixed
  refine ⟨U,W,E,⟨hu.pos,?_,⟨harr.left.near,harr.left.concave⟩,
    ⟨harr.right.near,harr.right.concave⟩,?_⟩,?_,?_,?_,hu.off,?_,?_⟩
  · have hs (i) (hi : i ∈ I) (P) (hp : P ∈ (S i).V) : |P.x| < t/100 ∧ |P.z| < t/100 := by
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hp
      exact hroom.near i hi X hx
    intro P hP
    obtain ⟨hx,hz⟩ := hu.near hpositions hs P hP
    constructor <;> linarith [h.narrow,h.pos]
  · intro w hw hd
    obtain ⟨i,hi,hm⟩ := hu.wires w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    have hh : v ∈ D.descending := mem_filter.mpr ⟨hv,((hc' i hi).1.type _ hv).mp hd⟩
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    exact ⟨⟨_,mem_image_of_mem _ (mem_product.mpr ⟨hi₂,hh⟩),harr.first _ hi v hh⟩,
      ⟨_,mem_image_of_mem _ (mem_product.mpr ⟨hi₁,hh⟩),harr.second _ hi v hh⟩⟩
  · rw [← hcard]; exact hu.build
  · rw [← hcard]; exact hu.fixed
  · rw [← hcard]; exact hu.sources
  · unfold W
    rw [harr.card_west, hp.cols]
    exact Nat.mul_le_mul_left q hsize
  · unfold E
    rw [harr.card_east, hp.rows]
    exact Nat.mul_le_mul_left q hsize

end Step
end Unbalanced
