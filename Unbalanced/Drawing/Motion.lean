module

public import Unbalanced.Drawing.Vertices

/-!
# Transport of bounded chord trees

Only time order, strict slope comparisons and the incidence and side
tests at vertices need to be transported. In particular we need no
control of the motion at intersections outside the recorded drawing.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- A simultaneous change of coordinates on vertices and fixed wires. -/
structure Motion where
  p : Point → Point
  w : Wire → Wire

namespace Motion

def thenDo (e f : Motion) : Motion := ⟨f.p ∘ e.p, f.w ∘ e.w⟩

/-- Preserve all comparisons used by the geometric rank lemma. Equal
slopes of distinct wires are allowed to separate. -/
structure Keeps (e : Motion) (V : Finset Point) (F : Finset Wire) : Prop where
  time : ∀ P ∈ V, ∀ Q ∈ V, P.x < Q.x → (e.p P).x < (e.p Q).x
  slope : ∀ u ∈ F, ∀ v ∈ F, u.slope < v.slope → (e.w u).slope < (e.w v).slope
  hit : ∀ P ∈ V, ∀ u ∈ F, height P.x u = P.z → height (e.p P).x (e.w u) = (e.p P).z
  side : ∀ P ∈ V, ∀ u ∈ F, ∀ d : Bend, d.sign P.z < d.sign (height P.x u) →
    d.sign (e.p P).z < d.sign (height (e.p P).x (e.w u))

namespace Keeps

variable {V W : Finset Point} {F G : Finset Wire} {e f : Motion}
  {P Q : Point} {u v : Wire} {z : ℚ} {d : Bend}

theorem mono (h : e.Keeps V F) (hv : W ⊆ V) (hf : G ⊆ F) : e.Keeps W G :=
  ⟨fun _ hp _ hq => h.time _ (hv hp) _ (hv hq),
    fun _ hu _ hv => h.slope _ (hf hu) _ (hf hv),
    fun _ hp _ hu => h.hit _ (hv hp) _ (hf hu),
    fun _ hp _ hu => h.side _ (hv hp) _ (hf hu)⟩

theorem comp (h : e.Keeps V F) (g : f.Keeps (V.image e.p) (F.image e.w)) :
    (e.thenDo f).Keeps V F := by
  refine ⟨fun P hp Q hq h' => g.time _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
    (h.time _ hp _ hq h'), fun u hu v hv h' => g.slope _ (mem_image_of_mem _ hu) _
      (mem_image_of_mem _ hv) (h.slope _ hu _ hv h'), ?_, ?_⟩
  · intro P hp u hu hh
    exact g.hit _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hu) (h.hit _ hp _ hu hh)
  · intro P hp u hu d h'
    exact g.side _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hu) d (h.side _ hp _ hu d h')

theorem signed (h : e.Keeps V F) (hu : u ∈ F) (hv : v ∈ F)
    (hs : d.sign u.slope < d.sign v.slope) :
    d.sign (e.w u).slope < d.sign (e.w v).slope := by
  cases d
  · exact h.slope _ hu _ hv hs
  · exact neg_lt_neg (h.slope _ hv _ hu (neg_lt_neg_iff.mp hs))

theorem iff_hit (h : e.Keeps V F) (hp : P ∈ V) (hu : u ∈ F) :
    height (e.p P).x (e.w u) = (e.p P).z ↔ height P.x u = P.z := by
  refine ⟨fun hh => ?_, h.hit _ hp _ hu⟩
  rcases lt_trichotomy P.z (height P.x u) with hs | hs | hs
  · exact ((h.side _ hp _ hu .upper hs).ne hh.symm).elim
  · exact hs.symm
  · exact ((neg_lt_neg_iff.mp (h.side _ hp _ hu .lower (neg_lt_neg hs))).ne hh).elim

theorem weak (h : e.Keeps V F) (hp : P ∈ V) (hu : u ∈ F)
    (hs : d.sign P.z ≤ d.sign (height P.x u)) :
    d.sign (e.p P).z ≤ d.sign (height (e.p P).x (e.w u)) := by
  rcases hs.eq_or_lt with he | hl
  · rw [h.hit _ hp _ hu (Bend.sign_eq_sign.mp he.symm)]
  · exact (h.side _ hp _ hu d hl).le

end Keeps

def tree (e : Motion) (T : Tree) : Tree := ⟨e.w T.root, T.lines.image e.w, T.inner.image e.p⟩

@[simp] theorem tree_leaf (e : Motion) (u : Wire) : e.tree (.leaf u) = .leaf (e.w u) := by
  simp [tree, Tree.leaf]

@[simp] theorem tree_fork (e : Motion) (C : Point) (u : Wire) (L R : Tree) :
    e.tree (.fork C u L R) = .fork (e.p C) (e.w u) (e.tree L) (e.tree R) := by
  simp [tree, Tree.fork, image_union]

end Motion

variable {n : ℕ} {P Q : Point} {T : Tree} {d : Bend} {A B : Tip}
  {V : Finset Point} {F : Finset Wire} {e : Motion} {w : Wire}

theorem closedVerts_subset (hP : P ∈ V) (hQ : Q ∈ V) (h : T.inner ⊆ V) :
    closedVerts P Q T.inner ⊆ V :=
  insert_subset hP (insert_subset hQ h)

theorem Dyadic.move (h : Dyadic d n A B T) (ha : A = .pt P) (hb : B = .pt Q)
    (he : e.Keeps V F) (hv : closedVerts P Q T.inner ⊆ V) (hw : T.lines ⊆ F) :
    Dyadic d n (.pt (e.p P)) (.pt (e.p Q)) (e.tree T) := by
  induction h generalizing P Q with
  | @leaf A B u _ h h₁ h₂ =>
    subst A B
    obtain ⟨t, h₃, h₄⟩ := h
    have hu := hw (mem_singleton_self _)
    have ht := he.time P (hv (by simp)) Q (hv (by simp))
      ((Tip.before_pt.mp h₃).trans (Tip.after_pt.mp h₄))
    obtain ⟨x,hx,hx'⟩ := exists_between ht
    rw [Motion.tree_leaf]
    exact .leaf ⟨_, .inl rfl⟩ ⟨x,hx,hx'⟩ (he.hit _ (hv (by simp)) _ hu h₁)
      (he.hit _ (hv (by simp)) _ hu h₂)
  | @fork _ A B C u L R _ h₁ h₂ _ _ ho hl hr =>
    subst A B
    have hu := hw (mem_insert_self _ _)
    have hp : P ∈ V := hv (by simp)
    have hq : Q ∈ V := hv (by simp)
    simp only [Tree.fork, closedVerts_union, union_subset_iff] at hv
    have hL : L.lines ⊆ F := fun _ h => hw (mem_insert_of_mem (mem_union_left _ h))
    have hR : R.lines ⊆ F := fun _ h => hw (mem_insert_of_mem (mem_union_right _ h))
    rw [Motion.tree_fork]
    refine .fork ⟨_, .inl rfl⟩ (he.hit _ hp _ hu h₁) (he.hit _ hq _ hu h₂)
      (hl rfl rfl hv.1 hL) (hr rfl rfl hv.2 hR) ?_
    intro l hx r hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact he.signed (hR hw) (hL hv) (ho v hv w hw)

theorem Tree.Clears.move (h : T.Clears d A B w)
    (ha : A = .pt P) (hb : B = .pt Q) (he : e.Keeps V F)
    (hv : closedVerts P Q T.inner ⊆ V) (hw : w ∈ F) :
    (e.tree T).Clears d (.pt (e.p P)) (.pt (e.p Q)) (e.w w) := by
  subst A B
  refine ⟨he.weak (hv (by simp)) hw h.1, he.weak (hv (by simp)) hw h.2.1, ?_⟩
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact he.side _ (hv (by simp [hy])) _ hw d (h.2.2 Y hy)

end Unbalanced
