module

public import Unbalanced.Drawing.Append

/-!
# Connecting two separated pictures

All cross-copy secants lie strictly between the two kinds of fixed
wire. The new subdivision points on H have the same property with
respect to any subsequent copy.
-/

@[expose] public section

namespace Unbalanced

open Finset

variable {P Q X Y : Point} {w : Wire} {α L : ℚ}

theorem secant_lt (ht : X.x < Y.x) : secant X Y < α ↔ Y.z - X.z < α * (Y.x - X.x) :=
  div_lt_iff₀ (sub_pos.mpr ht)

namespace Grid.Across

theorem signs (h : Across P Q) (hr : Range α L) (hf : Flight α L w) :
    (Desc w → height Q.x w - height P.x w < Q.z - P.z) ∧
    (¬Desc w → Q.z - P.z < height Q.x w - height P.x w) := by
  constructor
  · intro hd
    have hs := (le_abs_self _).trans_lt ((hf.low hr.steep hd).trans hr.small)
    have := (secant_gt h.1).mp (hs.trans h.2.1)
    unfold height
    linarith
  · intro hd
    have hs := hr.steep.trans (hf.high hr.small hd)
    have := (secant_lt h.1).mp (h.2.2.trans hs)
    unfold height
    linarith

theorem extend_left (h : Across P Q) (hp : OnH P) (hx : OnH X) (ht : X.x ≤ P.x) :
    Across X Q := by
  refine ⟨ht.trans_lt h.1,(secant_gt (ht.trans_lt h.1)).mpr ?_,(secant_lt (ht.trans_lt h.1)).mpr ?_⟩
  · unfold OnH at *
    linarith [(secant_gt h.1).mp h.2.1]
  · unfold OnH at *
    linarith [(secant_lt h.1).mp h.2.2]

end Grid.Across

theorem Flanks.extend_right (h : Flanks P Q w) (hq : OnH Q) (hx : OnH X) (ht : Q.x ≤ X.x) :
    Flanks P X w := by
  unfold Flanks at *
  unfold OnH at hq hx
  by_cases hd : Desc w <;> simp only [hd, ↓reduceIte] at h ⊢
  · have hm := mul_le_mul_of_nonneg_right (show w.slope ≤ 1 from le_of_lt hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨h.1,by linarith⟩
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ w.slope from not_lt.mp hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨h.1,by linarith⟩

theorem Flanks.extend_left (h : Flanks P Q w) (hp : OnH P) (hx : OnH X) (ht : X.x ≤ P.x) :
    Flanks X Q w := by
  unfold Flanks at *
  unfold OnH at hp hx
  by_cases hd : Desc w <;> simp only [hd, ↓reduceIte] at h ⊢
  · have hm := mul_le_mul_of_nonneg_right (show w.slope ≤ 1 from le_of_lt hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨by linarith,h.2⟩
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ w.slope from not_lt.mp hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨by linarith,h.2⟩

namespace Picture

def Apart (D E : Picture) := ∀ P ∈ D.V, ∀ Q ∈ E.V, Grid.Across P Q

variable {D E : Picture} {k b c : ℕ} {V : Finset Point}

theorem Apart.later (h : D.Apart E) (hd : D.Position α L)
    (hw : w ∈ D.F) (Q) (hq : Q ∈ E.V) : Flanks D.A Q w := by
  obtain ⟨P,hp,hh⟩ := hd.contact w hw
  have hs := (h P hp Q hq).signs hd.range (hd.flight w hw)
  have he := hd.flanks w hw
  by_cases h : Desc w <;> simp only [Flanks, h, ↓reduceIte] at he ⊢
  · exact ⟨he.1,by linarith [hs.1 h]⟩
  · exact ⟨he.1,by linarith [hs.2 h]⟩

theorem Apart.earlier (h : D.Apart E) (he : E.Position α L)
    (hw : w ∈ E.F) (P) (hp : P ∈ D.V) : Flanks P E.B w := by
  obtain ⟨Q,hq,hh⟩ := he.contact w hw
  have hs := (h P hp Q hq).signs he.range (he.flight w hw)
  have hv := he.flanks w hw
  by_cases h : Desc w <;> simp only [Flanks, h, ↓reduceIte] at hv ⊢
  · exact ⟨by linarith [hs.1 h],hv.2⟩
  · exact ⟨by linarith [hs.2 h],hv.2⟩

/-- A new ordinary block whose endpoints are the two free vertices. -/
def connect (D E : Picture) (V : Finset Point) :=
  (D.append (Blank.gap D.B E.A V)).append E

theorem connect_F (D E : Picture) (V : Finset Point) : (D.connect E V).F = D.F ∪ E.F := by
  simp [connect,append,Blank.gap]

theorem connect_src (D E : Picture) (V : Finset Point) : (D.connect E V).src = D.src ∪ E.src := by
  simp [connect,append,Blank.gap]

theorem link_gap (hd : D.Position α L) (hg : Blank k D.B Q V) :
    D.Link (Blank.gap D.B Q V) := by
  refine ⟨rfl,?_,by simp [Blank.gap]⟩
  exact fun w hw P hp => (hd.flanks w hw).extend_right hd.finish (hg.onH P hp) (hg.span.span P hp).1

theorem gap_link (he : E.Position α L) (hg : Blank k P E.A V) :
    (Blank.gap P E.A V).Link E := by
  refine ⟨rfl,by simp [Blank.gap],?_⟩
  exact fun w hw X hx => (he.flanks w hw).extend_left he.start (hg.onH X hx) (hg.span.span X hx).2

theorem connect_gap (hd : D.Position α L) (he : E.Position α L)
    (hD : D.Flexible k b) (hE : E.Flexible k c) (ha : D.Apart E) (hg : Blank k D.B E.A V) :
    (D.connect E V).Position α L ∧ (D.connect E V).Flexible k (b + chords k + c) := by
  have h₁ := link_gap hd hg
  have h₂ : (D.append (Blank.gap D.B E.A V)).Link E := by
    refine ⟨rfl,?_,?_⟩
    · intro w hw
      have hm : w ∈ D.F := by simpa [append,Blank.gap] using hw
      exact ha.later hd hm
    · intro w hw X hx
      exact (mem_union.mp hx).elim (ha.earlier he hw X) ((gap_link he hg).earlier w hw X)
  have hp := hg.position hd.range
  have hpos := hd.append hp h₁
  exact ⟨hpos.append he h₂, (hD.append hg.flexible hd hp h₁).append hE hpos he h₂⟩

theorem Apart.disjoint (ha : D.Apart E) (hd : D.Position α L) (he : E.Position α L) :
    Disjoint D.src E.src :=
  disjoint_left.mpr fun _ hp hq => (ha _ (hd.sources hp) _ (he.sources hq)).1.false

end Picture
end Unbalanced
