module

public import Unbalanced.Drawing.ArrayStep

/-!
# Initial targets on the diagonal

An ordinary block between each consecutive pair of desired junctions
makes every initial target a true joint of two blocks. None of these
points is needed as a source again.
-/

@[expose] public section

namespace Unbalanced

open Finset

namespace Picture

variable {α L : ℚ} {D E : Picture} {P Q : Point} {k b n : ℕ}

def mark (D : Picture) (P : Point) := { D with src := insert P D.src }

theorem Position.mark (h : D.Position α L) (hp : P ∈ D.V) : (D.mark P).Position α L :=
  { h with sources := insert_subset hp h.sources }

theorem Flexible.mark_seam {c : ℕ} (ht : D.Flexible k b) (hu : E.Flexible k c)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    ((D.append E).mark D.B).Flexible k (b+c) := by
  intro e hv
  obtain ⟨T,H,hT⟩ := ht e (hv.mono subset_union_left subset_union_left)
  obtain ⟨U,G,hU⟩ := hu e (hv.mono subset_union_right subset_union_right)
  have h := hT.append hU hd he hl hv
  refine ⟨_,_,{ h with joints := ?_ }⟩
  rw [mark, image_insert]
  exact insert_subset (mem_insert_self _ _) h.joints

theorem seed (hr : Range α L) (hk : 0 < k) (n : ℕ) (hp : OnH P) (hq : OnH Q)
    (ht : P.x < Q.x) :
    ∃ D : Picture, D.Position α L ∧ D.Flexible k ((n+1) * chords k) ∧ D.F = ∅ ∧
      D.src.card = n ∧ D.A = P ∧ D.B = Q ∧ (∀ X ∈ D.V, OnH X) ∧ ∀ X ∈ D.src, X.x < D.B.x := by
  induction n generalizing Q with
  | zero =>
    obtain ⟨V,hV⟩ := Blank.make hk hp hq ht
    exact ⟨Blank.gap P Q V, hV.position hr,by simpa using hV.flexible,
      rfl,rfl,rfl,rfl,hV.onH,by simp [Blank.gap]⟩
  | succ n ih =>
    obtain ⟨x,hl,hh⟩ := exists_between ht
    obtain ⟨D,hD,hf,hem,hc,ha,hb,hv,hs⟩ := ih (on_diag x) hl
    have ht' : D.B.x < Q.x := by rw [hb]; exact hh
    obtain ⟨V,hV⟩ := Blank.make hk hD.finish hq ht'
    let E := Blank.gap D.B Q V
    have he := hV.position hr
    have hlink := link_gap hD hV
    have hnew := (hD.append he hlink).mark (mem_union_left _ hD.span.right)
    have hbuild := hf.mark_seam hV.flexible hD he hlink
    have hn : D.B ∉ D.src := fun hm => (hs _ hm).false
    refine ⟨(D.append E).mark D.B,hnew,by rw [Nat.succ_mul]; exact hbuild,?_,?_,ha,rfl,?_,?_⟩
    · simp [mark, append, E, Blank.gap, hem]
    · simp [mark, append, E, Blank.gap, card_insert_of_notMem hn, hc]
    · intro X hX
      exact (mem_union.mp hX).elim (hv X) (hV.onH X)
    · intro X hX
      simp only [mark, append, E, Blank.gap,union_empty,mem_insert] at hX
      rcases hX with rfl | hm
      · exact ht'
      · exact (hs _ hm).trans ht'

end Picture

namespace Step

variable {ω L t : ℚ} {k : ℕ}

theorem seed (h : Parameters ω L t) (hk : 0 < k) (n : ℕ) :
    ∃ D, Input ω L t D ∅ ∅ ∧ D.Flexible k ((n+1) * chords k) ∧ D.F = ∅ ∧
      D.src.card = n ∧ ∀ X ∈ D.V, OnH X := by
  let a := ω/20000
  obtain ⟨D,hD,hf,hem,hc,ha,hb,hv,_⟩ := Picture.seed h.range hk n (on_diag (-a)) (on_diag a)
    (show -a < a by dsimp [a]; linarith [h.pos])
  have hs (x m : ℚ) : Sites x m t ∅ :=
    ⟨by simp,by constructor <;> simp [Set.InjOn]⟩
  refine ⟨D,⟨hD,?_,hs _ _,hs _ _,by simp [hem]⟩,hf,hem,hc,hv⟩
  intro P hp
  have hh := hD.span.span _ hp
  rw [ha,hb] at hh
  have hpz : P.z = P.x := hv _ hp
  dsimp only [diag,a] at hh
  rw [Tiny,hpz,abs_lt]
  constructor <;> constructor <;> linarith [h.pos]

end Step
end Unbalanced
