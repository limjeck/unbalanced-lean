module

public import Unbalanced.Drawing.Anchors

/-!
# Viewing a drawing with its diagonal bent

A view specifies the data required to draw the deferred chords. Each
such chord has two endpoints on the former diagonal. Its extension is
above all vertices outside the interval, and its slope and intercept
are close to those of H.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- The tolerances used for the last crossings on the ascent. -/
def Shallow (w : Wire) := 99/100 < w.slope ∧ w.slope < 101/100 ∧ |w.intercept| < 1/100

/-- Two ordered sites on the temporary diagonal. -/
def PairH (V : Finset Point) (P Q : Point) :=
  P ∈ V ∧ Q ∈ V ∧ OnH P ∧ OnH Q ∧ P.x < Q.x

/-- A deferred chord, after the motion. -/
def Deferred (V : Finset Point) (e : Motion) (w : Wire) :=
  ∃ P Q, PairH V P Q ∧ w = chord (e.p P) (e.p Q)

structure Bent (V : Finset Point) (e : Motion) : Prop where
  near : ∀ P Q, PairH V P Q → Shallow (chord (e.p P) (e.p Q))
  above : ∀ P Q, PairH V P Q → ∀ X ∈ V, X.x < P.x ∨ Q.x < X.x →
    (e.p X).z < height (e.p X).x (chord (e.p P) (e.p Q))

/-- The two types of fixed wire stay separated from the deferred ones. -/
structure View (V : Finset Point) (F : Finset Wire) (e : Motion) : Prop where
  keeps : e.Keeps V F
  bent : Bent V e
  low : ∀ w ∈ F, Desc w → (e.w w).slope < 1/2
  high : ∀ w ∈ F, ¬Desc w → 2 < (e.w w).slope

variable {V W : Finset Point} {F G : Finset Wire} {P Q X Y : Point} {e f : Motion} {w : Wire}

theorem PairH.mono (h : PairH V P Q) (hv : V ⊆ W) : PairH W P Q :=
  ⟨hv h.1, hv h.2.1, h.2.2⟩

theorem Deferred.mono (h : Deferred V e w) (hv : V ⊆ W) : Deferred W e w := by
  obtain ⟨P,Q,hp,rfl⟩ := h
  exact ⟨P,Q,hp.mono hv,rfl⟩

theorem Deferred.shallow (h : Deferred V e w) (hb : Bent V e) : Shallow w := by
  obtain ⟨P,Q,hp,rfl⟩ := h
  exact hb.near _ _ hp

theorem View.mono (h : View V F e) (hv : W ⊆ V) (hf : G ⊆ F) : View W G e :=
  ⟨h.keeps.mono hv hf, ⟨fun _ _ hp => h.bent.near _ _ (hp.mono hv),
    fun _ _ hp _ hx => h.bent.above _ _ (hp.mono hv) _ (hv hx)⟩,
    fun _ hw => h.low _ (hf hw), fun _ hw => h.high _ (hf hw)⟩

theorem View.before (h : View V F e) (hp : PairH V P Q) :
    (e.p P).x < (e.p Q).x := h.keeps.time _ hp.1 _ hp.2.1 hp.2.2.2.2

theorem View.slope_drop (h : View V F e) (hp : PairH V P Q) (hq : PairH V X Y)
    (ht : Q.x ≤ X.x) (hinj : Set.InjOn Point.x ↑V) :
    secant (e.p X) (e.p Y) < secant (e.p P) (e.p Q) := by
  have hc := h.bent.above _ _ hp _ hq.2.1 (.inr (ht.trans_lt hq.2.2.2.2))
  have hl := h.before hp
  have hr := h.before hq
  rcases ht.eq_or_lt with he | he
  · have h' := hinj hp.2.1 hq.1 he
    subst X
    rw [secant, div_lt_iff₀ (sub_pos.mpr hr)]
    have he := chord_right (P := e.p P) (Q := e.p Q) hl.ne
    unfold chord height at hc he
    rw [slope_through] at hc he
    linarith
  · have hmid := h.keeps.time Q hp.2.1 X hq.1 he
    have hm : PairH V Q X := ⟨hp.2.1,hq.1,hp.2.2.2.1,hq.2.2.1,he⟩
    have hd := h.bent.above _ _ hm _ hp.1 (.inl hp.2.2.2.2)
    have hd' := h.bent.above _ _ hq _ hp.2.1 (.inl he)
    exact ((lt_secant_iff hmid).mpr hd').trans ((lt_secant_iff hl).mpr hd)

namespace Picture

variable {D : Picture}

theorem Change.pair (h : D.Change e) (hp : PairH D.V P Q) :
    PairH (D.map e).V (e.p P) (e.p Q) :=
  ⟨mem_image_of_mem _ hp.1, mem_image_of_mem _ hp.2.1, (h.onH _ hp.1).mpr hp.2.2.1,
    (h.onH _ hp.2.1).mpr hp.2.2.2.1, h.keeps.time _ hp.1 _ hp.2.1 hp.2.2.2.2⟩

/-- A realisation after any number of changes can be pulled back to
the initial drawing, with the same final vertex and wire positions. -/
theorem Change.view (h : D.Change e) (hf : View (D.map e).V (D.map e).F f) :
    View D.V D.F (e.thenDo f) := by
  refine ⟨h.keeps.comp hf.keeps, ⟨fun _ _ hp => hf.bent.near _ _ (h.pair hp), ?_⟩,
    fun _ hw hd => hf.low _ (mem_image_of_mem _ hw) ((h.type _ hw).mpr hd),
    fun _ hw hd => hf.high _ (mem_image_of_mem _ hw) ((h.type _ hw).not.mpr hd)⟩
  intro P Q hp X hx ht
  exact hf.bent.above _ _ (h.pair hp) _ (mem_image_of_mem _ hx)
    (ht.imp (h.keeps.time _ hx _ hp.1) (h.keeps.time _ hp.2.1 _ hx))

theorem Change.deferred (h : D.Change e) (hw : Deferred D.V (e.thenDo f) w) :
    Deferred (D.map e).V f w := by
  obtain ⟨P,Q,hp,rfl⟩ := hw
  exact ⟨_,_,h.pair hp,rfl⟩

end Picture
end Unbalanced
