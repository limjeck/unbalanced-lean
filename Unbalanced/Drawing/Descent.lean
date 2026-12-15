module

public import Unbalanced.Drawing.Seed

/-!
# Assigning the sources in a step

Select the required number of sources from the joined copies in
reverse time order. The nonentries of the lower chain use different
sources. This also handles the initial targets, which lie on H.
-/

@[expose] public section

namespace Unbalanced.Step

open Finset

theorem select (V : Finset Point) (hi : Set.InjOn Point.x ↑V) (n : ℕ) (hn : n ≤ V.card) :
    ∃ u : ℕ → Point, (∀ i < n, u i ∈ V) ∧ ∀ i j, i < j → j < n → (u j).x < (u i).x := by
  induction n generalizing V with
  | zero => exact ⟨fun _ => diag 0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨P,hp,hm⟩ := V.exists_max_image Point.x (card_pos.mp (by omega))
    have hsub : V.erase P ⊆ V := erase_subset _ _
    obtain ⟨u,hu,ho⟩ := ih (V.erase P) (hi.mono (coe_subset.mpr hsub))
      (by have := card_erase_add_one hp; omega)
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => Point) i P u),?_,?_⟩
    · rintro (_|i) h
      · exact hp
      · exact hsub (hu i (by omega))
    · rintro (_|i) (_|j) hij hj
      · omega
      · have h := mem_erase.mp (hu j (by omega))
        exact (hm _ h.2).lt_of_ne fun e => h.1 (hi h.2 hp e)
      · omega
      · exact ho i j (by omega) (by omega)

/-- The new lower chain, with a record of the old sources it uses. -/
structure Descent (ω : ℚ) (k M : ℕ) (D : Picture) (P : Point)
    (F : Finset Wire) (T : Chain) (S : Finset Point) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt (K ω)
  curved : T.Curved .lower
  widths : T.Widths k
  first : T.first.n = k
  inside : ∀ X ∈ T.inner, (strip ω).Region X
  entries : ∀ w ∈ T.lines, height P.x w = P.z → -2*ω < w.slope ∧ w.slope < -19*ω/10
  other : ∀ w ∈ T.lines, height P.x w ≠ P.z →
    -ω/2 < w.slope ∧ w.slope < -ω/3 ∧ ∃ X ∈ D.src, height X.x w = X.z
  unique : ∀ X ∈ D.V, ∀ u ∈ nonentries P T.lines, height X.x u = X.z →
    ∀ w ∈ nonentries P T.lines, height X.x w = X.z → u = w
  card : T.lines.card = J k + M * g k
  count : S.card = M
  sites : S ⊆ T.joints
  admits : ∀ w ∈ F, T.Admits w

variable {ω L t : ℚ} {D : Picture} {P Q X Y : Point} {W E S : Finset Point}
  {F : Finset Wire} {k M : ℕ} {u w : Wire} {T : Chain}

theorem unique_hit (h : D.Position (ω/100) L) (hx : X ∈ D.V) (hy : Y ∈ D.V)
    (hs : w.slope ≤ -ω/100) (h₁ : height X.x w = X.z) (h₂ : height Y.x w = Y.z) :
    X = Y := by
  rcases lt_trichotomy X.x Y.x with ht | ht | ht
  · have hh := h.span.rise _ hx _ hy ht
    rw [secant_eq ht.ne h₁ h₂] at hh
    linarith
  · exact h.span.inj hx hy ht
  · have hh := h.span.rise _ hy _ hx ht
    rw [secant_eq ht.ne h₂ h₁] at hh
    linarith

theorem lower_of_sources (h : D.Position (ω/100) L) (near : ∀ X ∈ D.src, Tiny ω X)
    (p : Parameters ω L t) (hk : 3 ≤ k)
    (hM : 0 < M) (hF : F.card ≤ M) (hs : J k - k + M*g k ≤ D.src.card)
    (hp : NearW ω P) (hw : ∀ w ∈ F, (West ω w ∧ P.z ≤ height P.x w) ∨ East ω w) :
    ∃ T S, Descent ω k M D P F T S := by
  let N := J k - k + M*g k
  obtain ⟨a,ha,ho⟩ := select D.src (h.span.inj.mono (coe_subset.mpr h.sources)) N hs
  have hva (i) (hi : i < N) := h.sources (ha i hi)
  have hn (i) (hi : i < N) := near _ (ha i hi)
  have horder (i j) (hij : i < j) (hj : j < N) :
      (a j).x < (a i).x ∧ -ω/100 < secant (a j) (a i) := by
    have hl := ho i j hij hj
    exact ⟨hl,by rw [neg_div]; exact h.span.rise _ (hva _ hj) _ (hva _ (hij.trans hj)) hl⟩
  obtain ⟨T,ht⟩ := Step.lower p.pos p.small hk hM hF hn horder hp hw
  obtain ⟨idx,hinj,htag⟩ := ht.tags
  have bound (v) (hv : v ∈ nonentries P T.lines) :
      -ω/2 < v.slope ∧ v.slope < -ω/3 ∧ height (a (idx v)).x v = (a (idx v)).z := by
    obtain ⟨_,hi,Q,hq,he⟩ := htag v hv
    have hu := (hn _ hi).source p.pos p.small
    have hb := abs_le.mp (Strip.slope_bound hu hq)
    dsimp only [strip] at hb
    generalize idx v = i at *
    rw [he, slope_through, Strip.aim, secant_comm (a _) Q]
    refine ⟨?_,?_,chord_right (hu.left hq).ne'⟩ <;> rw [secant_comm] <;> linarith [p.pos]
  obtain ⟨S,hc,hsub,_⟩ := ht.sites
  refine ⟨T,S,ht.start,ht.finish,ht.curved,ht.widths,ht.first,ht.inside,?_,?_,?_,
    ht.card,hc,hsub,ht.admits⟩
  · intro w hw hh
    obtain ⟨i,hi,he⟩ := ht.entries _ hw hh
    rw [he]
    exact entries_mem p.pos hi
  · intro w hw hh
    have hm : w ∈ nonentries P T.lines := mem_filter.mpr ⟨hw,hh⟩
    obtain ⟨hl,hr,he⟩ := bound _ hm
    exact ⟨hl,hr,_,ha _ (htag _ hm).2.1,he⟩
  · intro X hx u hu h₁ w hw h₂
    have eq (v) (hv : v ∈ nonentries P T.lines) (he : height X.x v = X.z) : a (idx v) = X := by
      obtain ⟨_,hr,hh⟩ := bound _ hv
      exact unique_hit h (hva _ (htag _ hv).2.1) hx (by linarith [p.pos]) hh he
    have he := (eq _ hu h₁).trans (eq _ hw h₂).symm
    apply hinj hu hw
    rcases lt_trichotomy (idx u) (idx w) with hl | hl | hl
    · exact ((ho _ _ hl (htag _ hw).2.1).ne (congrArg Point.x he.symm)).elim
    · exact hl
    · exact ((ho _ _ hl (htag _ hu).2.1).ne (congrArg Point.x he)).elim

theorem Descent.fits (h : Descent ω k M D P F T S) : T.Fits k := h.curved.fits h.widths

theorem Descent.slopes (h : Descent ω k M D P F T S) (hw : w ∈ T.lines) :
    -2*ω < w.slope ∧ w.slope < -ω/3 := by
  by_cases hh : height P.x w = P.z
  · obtain ⟨hl,hr⟩ := h.entries _ hw hh
    exact ⟨hl,by linarith⟩
  · obtain ⟨hl,hr,_⟩ := h.other _ hw hh
    exact ⟨by linarith,hr⟩

end Unbalanced.Step
