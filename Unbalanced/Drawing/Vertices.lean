module

public import Unbalanced.Sites

/-!
# Vertex sets on bounded chains

A lower bound on edge slopes holds for all secants. This lets a source
be reused as a downward transit in a later step of the construction.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Adjoin both finite endpoints to a set of interior vertices. -/
def closedVerts (P Q : Point) (V : Finset Point) := insert P (insert Q V)

@[simp] theorem mem_closedVerts {P Q X : Point} {V : Finset Point} :
    X ∈ closedVerts P Q V ↔ X = P ∨ X = Q ∨ X ∈ V := by simp [closedVerts]

/-- A time interval of vertices with a strict lower slope bound. -/
structure Stretch (a : ℚ) (P Q : Point) (V : Finset Point) : Prop where
  left : P ∈ V
  right : Q ∈ V
  time : P.x < Q.x
  span : ∀ X ∈ V, P.x ≤ X.x ∧ X.x ≤ Q.x
  inj : Set.InjOn Point.x ↑V
  rise : ∀ X ∈ V, ∀ Y ∈ V, X.x < Y.x → a < secant X Y

variable {a b : ℚ} {P Q C X Y : Point} {V W : Finset Point}

theorem secant_gt (ht : X.x < Y.x) : a < secant X Y ↔ a * (Y.x - X.x) < Y.z - X.z :=
  (lt_div_iff₀ (sub_pos.mpr ht))

theorem secant_across (hl : X.x < C.x) (hr : C.x < Y.x)
    (hu : a < secant X C) (hv : a < secant C Y) : a < secant X Y := by
  rw [secant_gt (hl.trans hr)]
  linarith [(secant_gt hl).mp hu, (secant_gt hr).mp hv]

namespace Stretch

theorem mono (h : Stretch a P Q V) (hab : b ≤ a) : Stretch b P Q V :=
  { h with rise := fun _ hx _ hy ht => hab.trans_lt (h.rise _ hx _ hy ht) }

theorem join (hl : Stretch a P C V) (hr : Stretch a C Q W) : Stretch a P Q (V ∪ W) := by
  have he {X Y} (hx : X ∈ V) (hy : Y ∈ W) (h : X.x = Y.x) : X = Y := by
    have hc : X.x = C.x := le_antisymm (hl.span X hx).2 (h.symm ▸ (hr.span Y hy).1)
    exact (hl.inj hx hl.right hc).trans (hr.inj hr.left hy (hc.symm.trans h))
  refine ⟨mem_union_left _ hl.left, mem_union_right _ hr.right, hl.time.trans hr.time, ?_, ?_, ?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(hl.span X hx).1, (hl.span X hx).2.trans hr.time.le⟩
    · exact ⟨hl.time.le.trans (hr.span X hx).1, (hr.span X hx).2⟩
  · intro X hx Y hy h
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hl.inj hx hy h
    · exact he hx hy h
    · exact (he hy hx h.symm).symm
    · exact hr.inj hx hy h
  · intro X hx Y hy ht
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hl.rise _ hx _ hy ht
    · rcases (hl.span X hx).2.eq_or_lt with he | h₁
      · exact hr.rise _ (hl.inj hx hl.right he ▸ hr.left : X ∈ W) _ hy ht
      rcases (hr.span Y hy).1.eq_or_lt with he | h₂
      · exact hl.rise _ hx _ (hr.inj hr.left hy he ▸ hl.right : Y ∈ V) ht
      exact secant_across h₁ h₂ (hl.rise _ hx _ hl.right h₁) (hr.rise _ hr.left _ hy h₂)
    · exact (ht.not_ge ((hl.span _ hy).2.trans (hr.span _ hx).1)).elim
    · exact hr.rise _ hx _ hy ht

theorem edge (ht : P.x < Q.x) (hs : a < secant P Q) : Stretch a P Q (closedVerts P Q ∅) := by
  refine ⟨by simp, by simp, ht, ?_, ?_, ?_⟩
  · simp [ht.le]
  · intro X hx Y hy he
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | linarith
  · intro X hx Y hy he
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hs | linarith

end Stretch

theorem closedVerts_union (P C Q : Point) (V W : Finset Point) :
    closedVerts P Q (insert C (V ∪ W)) = closedVerts P C V ∪ closedVerts C Q W := by
  ext
  simp only [mem_closedVerts, mem_insert, mem_union]
  tauto

variable {n k : ℕ} {d : Bend} {T : Tree} {S : Chain} {w : Wire}

theorem Dyadic.stretch {A B : Tip} (h : Dyadic d n A B T)
    (ha : A = .pt P) (hb : B = .pt Q) (hs : ∀ w ∈ T.lines, a < w.slope) :
    Stretch a P Q (closedVerts P Q T.inner) := by
  induction h generalizing P Q with
  | @leaf A B u _ h h₁ h₂ =>
    subst A B
    obtain ⟨t, h₃, h₄⟩ := h
    have ht := (Tip.before_pt.mp h₃).trans (Tip.after_pt.mp h₄)
    apply Stretch.edge ht
    rw [secant_eq ht.ne (w := u) h₁ h₂]
    exact hs u (mem_singleton_self _)
  | @fork _ A B C u L R _ _ _ _ _ _ hl hr =>
    have h₁ := hl ha rfl fun v hv => hs v (mem_insert_of_mem (mem_union_left _ hv))
    have h₂ := hr rfl hb fun v hv => hs v (mem_insert_of_mem (mem_union_right _ hv))
    rw [Tree.fork, closedVerts_union]
    exact h₁.join h₂

theorem Chain.Fits.stretch (h : S.Fits k)
    (ha : S.start = .pt P) (hb : S.finish = .pt Q) (hs : ∀ w ∈ S.lines, a < w.slope) :
    Stretch a P Q (closedVerts P Q S.inner) := by
  induction S generalizing P Q with
  | one F => exact F.shape.stretch ha hb hs
  | cat L C R hl hr =>
    have h₁ := hl h.1 ha h.2.2.1 fun _ hv => hs _ (mem_union_left _ hv)
    have h₂ := hr h.2.1 h.2.2.2.1 hb fun _ hv => hs _ (mem_union_right _ hv)
    rw [inner, closedVerts_union]
    exact h₁.join h₂

/-- A bounded chord is incident with a recorded vertex. -/
theorem Dyadic.contact {A B : Tip} (h : Dyadic d n A B T)
    (ha : A = .pt P) (hb : B = .pt Q) (hw : w ∈ T.lines) :
    ∃ X ∈ closedVerts P Q T.inner, height X.x w = X.z := by
  induction h generalizing P Q with
  | @leaf A B u _ _ h₁ _ =>
    subst A
    obtain rfl : w = u := mem_singleton.mp hw
    exact ⟨P, by simp, h₁⟩
  | @fork _ A B C u L R _ h₁ _ _ _ _ hl hr =>
    subst A B
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨P, by simp, h₁⟩
    simp only [Tree.fork, closedVerts_union]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨X,hx,he⟩ := hl rfl rfl hw
      exact ⟨X,mem_union_left _ hx,he⟩
    · obtain ⟨X,hx,he⟩ := hr rfl rfl hw
      exact ⟨X,mem_union_right _ hx,he⟩

theorem Chain.Fits.contact (h : S.Fits k)
    (ha : S.start = .pt P) (hb : S.finish = .pt Q) (hw : w ∈ S.lines) :
    ∃ X ∈ closedVerts P Q S.inner, height X.x w = X.z := by
  induction S generalizing P Q with
  | one F => exact F.shape.contact ha hb hw
  | cat L C R hl hr =>
    rw [inner, closedVerts_union]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨X,hx,he⟩ := hl h.1 ha h.2.2.1 hw
      exact ⟨X,mem_union_left _ hx,he⟩
    · obtain ⟨X,hx,he⟩ := hr h.2.1 h.2.2.2.1 hb hw
      exact ⟨X,mem_union_right _ hx,he⟩

end Unbalanced
