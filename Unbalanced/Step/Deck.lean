module

public import Unbalanced.Bridge.Assembly

/-!
# Padding the input to the first anchor

Before adding the new chains, complete the gap to the first exit.
In the closing step we also add the gap starting at (−1,−1). Neither
gap changes any fixed wire or any designated source.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

/-- After padding, the only non-tiny vertices lie on the diagonal. -/
structure Deck (ω L t : ℚ) (D : Picture) (W E : Finset Point) : Prop where
  pos : D.Position (ω/100) L
  near : ∀ X ∈ D.V, Tiny ω X ∨ OnH X
  touch : ∀ w ∈ D.F, ∃ X, Tiny ω X ∧ height X.x w = X.z
  small : ∀ X ∈ D.src, Tiny ω X
  inside : ∀ X ∈ D.src, D.A.x < X.x ∧ X.x < D.B.x
  west : Sites 1 (-ω) t W
  east : Sites 2 3 t E
  crosses : ∀ w ∈ D.F, Desc w →
    (∃ P ∈ W, height P.x w = P.z) ∧ (∃ Q ∈ E, height Q.x w = Q.z)

variable {ω L t : ℚ} {D : Picture} {W E : Finset Point} {P Q X : Point}
  {k b : ℕ} {w : Wire}

theorem source_interior {α : ℚ} (h : D.Position α L) (hb : D.Flexible k b) :
    ∀ X ∈ D.src, D.A.x < X.x ∧ X.x < D.B.x := by
  obtain ⟨ν,hv⟩ := h.view.exists
  obtain ⟨T,_,ht⟩ := hb _ hv
  intro X hx
  have hh := ht.fits.inner_inside (T.joint_inner (ht.joints (mem_image_of_mem _ hx)))
  rw [ht.start,ht.finish] at hh
  have hs := h.span.span X (h.sources hx)
  constructor
  · apply hs.1.lt_of_ne
    intro he
    have := h.span.inj h.span.left (h.sources hx) he
    exact (Tip.before_pt.mp hh.1).ne (congrArg (fun P => ((D.bend ν).p P).x) this)
  · apply hs.2.lt_of_ne
    intro he
    have := h.span.inj (h.sources hx) h.span.right he
    exact (Tip.after_pt.mp hh.2).ne (congrArg (fun P => ((D.bend ν).p P).x) this)

theorem Input.pad (h : Input ω L t D W E) (hk : 0 < k) (hb : D.Flexible k b) (hp : OnH P)
    (ht : D.B.x < P.x) :
    ∃ C, Deck ω L t C W E ∧ C.Flexible k (b + chords k) ∧ C.F = D.F ∧ C.src = D.src ∧
      C.A = D.A ∧ C.B = P := by
  obtain ⟨V,hV⟩ := Blank.make hk h.pos.finish hp ht
  have hl := Picture.link_gap h.pos hV
  let C := D.append (Blank.gap D.B P V)
  have hc : C.Position (ω/100) L := h.pos.append (hV.position h.pos.range) hl
  have hbuild : C.Flexible k (b + chords k) :=
    hb.append hV.flexible h.pos (hV.position h.pos.range) hl
  have hf : C.F = D.F := by simp [C,Picture.append,Blank.gap]
  have hs : C.src = D.src := by simp [C,Picture.append,Blank.gap]
  refine ⟨C,⟨hc,?_,?_,?_,source_interior hc hbuild,h.west,h.east,?_⟩,hbuild,hf,hs,rfl,rfl⟩
  · intro X hx
    exact (mem_union.mp hx).imp (h.near X) (hV.onH X)
  · intro w hw
    obtain ⟨X,hx,he⟩ := h.pos.contact _ (hf ▸ hw)
    exact ⟨X,h.near _ hx,he⟩
  · intro X hx
    exact h.near _ (h.pos.sources (hs ▸ hx))
  · rw [hf]
    exact h.crosses

theorem Deck.prepend (h : Deck ω L t D W E) (hk : 0 < k) (hb : D.Flexible k b)
    (hp : OnH P) (ht : P.x < D.A.x) :
    ∃ C, Deck ω L t C W E ∧ C.Flexible k (chords k + b) ∧ C.F = D.F ∧ C.src = D.src ∧
      C.A = P ∧ C.B = D.B := by
  obtain ⟨V,hV⟩ := Blank.make hk hp h.pos.start ht
  have hl := Picture.gap_link h.pos hV
  let C := (Blank.gap P D.A V).append D
  have hc : C.Position (ω/100) L := (hV.position h.pos.range).append h.pos hl
  have hbuild : C.Flexible k (chords k + b) :=
    hV.flexible.append hb (hV.position h.pos.range) h.pos hl
  have hf : C.F = D.F := by simp [C,Picture.append,Blank.gap]
  have hs : C.src = D.src := by simp [C,Picture.append,Blank.gap]
  refine ⟨C,⟨hc,?_,by rw [hf]; exact h.touch,by rw [hs]; exact h.small,
    source_interior hc hbuild,h.west,h.east,by rw [hf]; exact h.crosses⟩,hbuild,hf,hs,rfl,rfl⟩
  intro X hx
  rcases mem_union.mp hx with hx | hx
  · exact .inr (hV.onH _ hx)
  · exact h.near X hx

theorem Deck.upward (h : Deck ω L t D W E) (p : Parameters ω L t) (hw : w ∈ D.F)
    (hd : ¬Desc w) (hx : 4/5 ≤ X.x) (hz : X.z ≤ 2*X.x-1/4) : X.z < height X.x w := by
  obtain ⟨Y,hy,he⟩ := h.touch w hw
  have ht : 0 < X.x - Y.x := by linarith [abs_lt.mp hy.1,p.small]
  have hs := p.steep.trans ((h.pos.flight _ hw).high h.pos.range.small hd)
  have hm := mul_lt_mul_of_pos_right hs ht
  unfold height at he ⊢
  linarith [abs_lt.mp hy.1,abs_lt.mp hy.2,p.small]

theorem Deck.downward (h : Deck ω L t D W E) (p : Parameters ω L t) (hw : w ∈ D.F)
    (hd : Desc w) : (K ω).z < height (K ω).x w := by
  obtain ⟨Y,hy,he⟩ := h.touch w hw
  have hk := (K_region p.pos p.small).2
  have ht : 0 < (K ω).x - Y.x := by linarith [abs_lt.mp hy.1,p.small]
  have hs := (abs_lt.mp ((h.pos.flight _ hw).low p.steep hd)).1
  have hm := mul_lt_mul_of_pos_right hs ht
  have h₁ := mul_le_mul_of_nonneg_left hk.1 p.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (show (K ω).x-Y.x ≤ 3 by
    linarith [abs_lt.mp hy.1,p.small]) p.pos.le
  have hz : (K ω).z = -2 * ω / 5 * (K ω).x := rfl
  unfold height at he ⊢
  linarith [abs_lt.mp hy.2,p.pos]

end Unbalanced.Step
