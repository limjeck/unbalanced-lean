module

public import Unbalanced.Drawing.MoveChain

/-!
# A finite drawing before the diagonal is bent

The vertices include the subdivision points of the deferred blocks.
Only the fixed wires are recorded. The free outer vertices will be
joined to the neighbouring drawings by ordinary upper blocks.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A position on the temporary diagonal H. -/
def diag (x : ℚ) : Point := ⟨x,x⟩

def OnH (P : Point) : Prop := P.z = P.x

instance (P : Point) : Decidable (OnH P) := inferInstanceAs (Decidable (P.z = P.x))

@[simp] theorem on_diag (x : ℚ) : OnH (diag x) := rfl

def Desc (w : Wire) : Prop := w.slope < 1

instance (w : Wire) : Decidable (Desc w) := inferInstanceAs (Decidable (w.slope < 1))

/-- The two allowed kinds of fixed wire. -/
def Flight (α L : ℚ) (w : Wire) := |w.slope| < α ∨ L < w.slope

/-- The tolerances requested at a recursive step. -/
structure Range (α L : ℚ) : Prop where
  pos : 0 < α
  small : α < 1/2
  steep : 2 < L
  room : L < 3

variable {α β L M : ℚ} {u w : Wire} {P Q : Point}

theorem Flight.low (h : Flight α L w) (hL : 2 < L) (hd : Desc w) : |w.slope| < α :=
  h.resolve_right fun hl => (lt_trans (by linarith : 1 < L) hl).not_gt hd

theorem Flight.high (h : Flight α L w) (ha : α < 1/2) (hd : ¬Desc w) : L < w.slope :=
  h.resolve_left fun hl => hd (by unfold Desc; linarith [le_abs_self w.slope])

theorem Flight.min (h : Flight α L w) (hr : Range α L) : -α < w.slope :=
  h.elim (fun h => (abs_lt.mp h).1) fun _ => by linarith [hr.pos,hr.steep]

theorem Flight.transverse (h : Flight α L w) (hr : Range α L) : w.slope ≠ 1 := by
  rcases h with h | h <;> intro he
  · rw [he, abs_one] at h; linarith [hr.small]
  · linarith [hr.steep]

/-- Exterior signs before the first and after the last contact. -/
def Flanks (P Q : Point) (w : Wire) :=
  if Desc w then P.z < height P.x w ∧ height Q.x w < Q.z
  else height P.x w < P.z ∧ Q.z < height Q.x w

theorem Flanks.free (h : Flanks P Q w) : height P.x w ≠ P.z ∧ height Q.x w ≠ Q.z := by
  unfold Flanks at h
  split at h
  · exact ⟨h.1.ne',h.2.ne⟩
  · exact ⟨h.1.ne,h.2.ne'⟩

structure Picture where
  A : Point
  B : Point
  V : Finset Point
  F : Finset Wire
  src : Finset Point

namespace Picture

def descending (D : Picture) := D.F.filter Desc

def map (D : Picture) (e : Motion) : Picture where
  A := e.p D.A
  B := e.p D.B
  V := D.V.image e.p
  F := D.F.image e.w
  src := D.src.image e.p

/-- The geometric data invariant under the changes of coordinates.
Sources can temporarily lie on H in the initial construction. -/
structure Position (D : Picture) (α L : ℚ) : Prop where
  range : Range α L
  span : Stretch (-α) D.A D.B D.V
  start : OnH D.A
  finish : OnH D.B
  under : ∀ P ∈ D.V, P.z ≤ P.x
  flight : ∀ w ∈ D.F, Flight α L w
  contact : ∀ w ∈ D.F, ∃ P ∈ D.V, height P.x w = P.z
  anchor : ∀ P ∈ D.V, OnH P → ∀ u ∈ D.F, height P.x u = P.z →
    ∀ w ∈ D.F, height P.x w = P.z → u = w
  flanks : ∀ w ∈ D.F, Flanks D.A D.B w
  sources : D.src ⊆ D.V

/-- Both sides of the temporary diagonal are respected on the given
finite set. Fixed wires keep their type. -/
structure Change (D : Picture) (e : Motion) : Prop where
  keeps : e.Keeps D.V D.F
  onH : ∀ P ∈ D.V, OnH (e.p P) ↔ OnH P
  type : ∀ w ∈ D.F, Desc (e.w w) ↔ Desc w

variable {D : Picture} {e : Motion}

theorem Position.free (h : D.Position α L) (w) (hw : w ∈ D.F) :
    height D.A.x w ≠ D.A.z ∧ height D.B.x w ≠ D.B.z := (h.flanks _ hw).free

theorem Position.inj (h : D.Position α L) (he : e.Keeps D.V D.F) : Set.InjOn e.p ↑D.V := by
  intro P hp Q hq h'
  have heq := congrArg Point.x h'
  apply h.span.inj hp hq
  rcases lt_trichotomy P.x Q.x with ht | ht | ht
  · exact ((he.time P hp Q hq ht).ne heq).elim
  · exact ht
  · exact ((he.time Q hq P hp ht).ne heq.symm).elim

theorem Position.card_src (h : D.Position α L) (he : e.Keeps D.V D.F) :
    (D.map e).src.card = D.src.card :=
  card_image_of_injOn ((h.inj he).mono (coe_subset.mpr h.sources))

theorem Position.transport (h : D.Position α L) (hr : Range β M) (he : D.Change e)
    (hu : ∀ P ∈ D.V, (e.p P).z ≤ (e.p P).x)
    (hs : ∀ P ∈ D.V, ∀ Q ∈ D.V, P.x < Q.x → -β < secant (e.p P) (e.p Q))
    (hf : ∀ w ∈ D.F, Flight β M (e.w w)) : (D.map e).Position β M := by
  have ht := he.keeps.time
  have weak (P) (hp : P ∈ D.V) (Q) (hq : Q ∈ D.V) (hle : P.x ≤ Q.x) :
      (e.p P).x ≤ (e.p Q).x := by
    rcases hle.eq_or_lt with h' | h'
    · rw [h.span.inj hp hq h']
    · exact (ht P hp Q hq h').le
  have ha := h.span.left
  have hb := h.span.right
  refine ⟨hr, ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, ht _ ha _ hb h.span.time,
    ?_, ?_, ?_⟩, (he.onH _ ha).mpr h.start, (he.onH _ hb).mpr h.finish,
    ?_, ?_, ?_, ?_, ?_, image_subset_image h.sources⟩
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    exact ⟨weak _ ha _ hp (h.span.span _ hp).1, weak _ hp _ hb (h.span.span _ hp).2⟩
  · intro X hx Y hy hh
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy P.x Q.x with ht' | ht' | ht'
    · exact ((ht P hp Q hq ht').ne hh).elim
    · rw [h.span.inj hp hq ht']
    · exact ((ht Q hq P hp ht').ne hh.symm).elim
  · intro X hx Y hy hh
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
    exact hs P hp Q hq (lt_of_not_ge fun h' => hh.not_ge (weak _ hq _ hp h'))
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    exact hu P hp
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hf w hw
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨P,hp,h'⟩ := h.contact _ hw
    exact ⟨_,mem_image_of_mem _ hp,he.keeps.hit _ hp _ hw h'⟩
  · intro X hx hd u hu h₁ v hv h₂
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact congrArg e.w (h.anchor _ hp ((he.onH _ hp).mp hd) _ hw
      ((he.keeps.iff_hit hp hw).mp h₁) _ hz ((he.keeps.iff_hit hp hz).mp h₂))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have h' := h.flanks w hw
    by_cases hd : Desc w <;> simp only [Flanks, he.type _ hw, hd, ↓reduceIte] at h' ⊢
    · exact ⟨he.keeps.side _ ha _ hw .upper h'.1,
        neg_lt_neg_iff.mp (he.keeps.side _ hb _ hw .lower (neg_lt_neg h'.2))⟩
    · exact ⟨neg_lt_neg_iff.mp (he.keeps.side _ ha _ hw .lower (neg_lt_neg h'.1)),
        he.keeps.side _ hb _ hw .upper h'.2⟩

end Picture
end Unbalanced
