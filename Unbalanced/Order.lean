module

public import Unbalanced.Dyadic

/-!
# Order of the active chords

We prove the part of the order lemma needed for counting. Work in the
signed vertical coordinate, so the root is the bottom chord. Adding a
root to two half-blocks increases the width by one. At the split itself
the only tie in the band consists of all exits and entries.
-/

@[expose] public section

namespace Unbalanced

open Finset

/-- Order data for a width-`n` block at one open time. The active chords
are between the signed heights `l` and `h`. Only the top level can be tied. -/
structure Layer (S : Finset Wire) (f : Wire → ℚ) (n : ℕ) (l h : ℚ) : Prop where
  ordered : l ≤ h
  bottom : ∀ w ∈ S, l ≤ f w
  width : n ≤ below S f h + incident S f h
  tie : ∀ z ≤ h, 2 ≤ incident S f z → z = h ∧ 2 * below S f z + incident S f z = 2 * n

variable {S T : Finset Wire} {n : ℕ} {l h z : ℚ} {w : Wire} {f : Wire → ℚ}

theorem count_union {P : Wire → Prop} [DecidablePred P] (hd : Disjoint S T) :
    ((S ∪ T).filter P).card = (S.filter P).card + (T.filter P).card := by
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

theorem below_zero (hb : ∀ w ∈ S, z ≤ f w) : below S f z = 0 := by
  unfold below
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun v hv => (hb v (mem_filter.mp hv).1).not_gt (mem_filter.mp hv).2

theorem incident_zero (hb : ∀ w ∈ S, z < f w) : incident S f z = 0 := by
  unfold incident
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun v hv => (hb v (mem_filter.mp hv).1).ne' (mem_filter.mp hv).2

namespace Layer

theorem single (w : Wire) (f : Wire → ℚ) : Layer {w} f 1 (f w) (f w) := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp
  · simp [below, incident, filter_singleton]
  · intro z _ hi
    have := card_filter_le {w} (fun p => f p = z)
    simp only [card_singleton] at this
    unfold incident at hi
    omega

/-- Wires above a half-block do not change its layer. -/
theorem extend (a : Layer S f n l h) (ht : ∀ v ∈ T, h < f v) :
    Layer (S ∪ T) f n l h := by
  have he (P : Wire → Prop) [DecidablePred P] (hp : ∀ v, P v → f v ≤ h) :
      (S ∪ T).filter P = S.filter P := by
    ext v
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hv, hvp⟩ => ⟨hv.resolve_right (fun hm => (ht _ hm).not_ge (hp _ hvp)), hvp⟩,
      fun ⟨hv, hvp⟩ => ⟨.inl hv, hvp⟩⟩
  have hb (z) (hz : z ≤ h) : below (S ∪ T) f z = below S f z :=
    congrArg card (he _ fun _ h => le_trans (le_of_lt h) hz)
  have hi (z) (hz : z ≤ h) : incident (S ∪ T) f z = incident S f z :=
    congrArg card (he _ fun _ h => le_trans (le_of_eq h) hz)
  refine ⟨a.ordered, ?_, ?_, ?_⟩
  · intro v hv
    exact (mem_union.mp hv).elim (a.bottom v) fun hm => a.ordered.trans (ht v hm).le
  · rw [hb _ le_rfl, hi _ le_rfl]
    exact a.width
  · intro z hz
    rw [hb z hz, hi z hz]
    exact a.tie z hz

/-- A new root appears strictly below all chords of the children. -/
theorem add_root (a : Layer S f n l h) (hw : f w < l) :
    Layer (insert w S) f (n + 1) (f w) h := by
  have hn : w ∉ S := fun hm => hw.not_ge (a.bottom _ hm)
  have hb (z) (hz : f w < z) : below (insert w S) f z = below S f z + 1 := by
    unfold below
    rw [count_insert hn]
    simp [hz]
  have hi (z) (hz : f w < z) : incident (insert w S) f z = incident S f z := by
    unfold incident
    rw [count_insert hn]
    simp [hz.ne]
  have hh := hw.trans_le a.ordered
  refine ⟨hh.le, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact le_rfl
    · exact (hw.trans_le (a.bottom _ hv)).le
  · rw [hb _ hh, hi _ hh]
    have := a.width
    omega
  · intro z hz htwo
    have hlt : f w < z := by
      by_contra! h
      have he : incident S f z = 0 :=
        incident_zero fun v hv => h.trans_lt (hw.trans_le (a.bottom _ hv))
      unfold incident at he htwo
      rw [count_insert hn, he] at htwo
      split at htwo <;> omega
    rw [hi _ hlt] at htwo
    obtain ⟨he, ht⟩ := a.tie z hz htwo
    rw [hb _ hlt, hi _ hlt]
    exact ⟨he, by omega⟩

theorem at_split (hb : ∀ w ∈ S, z ≤ f w) (hi : incident S f z = 2 * n) :
    Layer S f n z z := by
  have he := below_zero hb
  refine ⟨le_rfl, hb, by omega, ?_⟩
  intro y hy ht
  rcases hy.eq_or_lt with rfl | h
  · exact ⟨rfl, by omega⟩
  · have := incident_zero (S := S) (f := f) fun v hv => h.trans_le (hb v hv)
    omega

end Layer

namespace Dyadic

variable {d : Bend} {A B : Tip} {C : Point} {L R U : Tree} {u : Wire} {x : ℚ}

/-- Order lemma, including the endpoint test for an outside wire.
The witness `h` is the upper edge of the band in signed coordinates. -/
theorem order (t : Dyadic d n A B U) (hx : Inside A B x) :
    ∃ h : ℚ, Layer U.lines (fun v => d.sign (height x v)) n (d.sign (height x U.root)) h ∧
      ∀ v ∉ U.lines, U.Clears d A B v → h < d.sign (height x v) := by
  induction t with
  | @leaf A B u hf room ha hb =>
    refine ⟨_, Layer.single u _, ?_⟩
    intro v hv hc
    have hn : u ≠ v := fun h => hv (by simp [Tree.leaf, h])
    exact endpoint_test hx hf hn (by rw [ha]; exact hc.1) (by rw [hb]; exact hc.2.1)
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    obtain ⟨hn, hd⟩ := disjoint_fork hf ha hb hl hr ho
    have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
    have hC (v : Wire) (hc : (Tree.fork C u L R).Clears d A B v) :
        d.sign C.z < d.sign (height C.x v) := hc.2.2 _ (mem_insert_self _ _)
    rcases lt_trichotomy x C.x with h | rfl | h
    · have hx' : Inside A (.pt C) x := ⟨hx.1, h⟩
      obtain ⟨z, hL, he⟩ := ihl hx'
      have hR (v) (hv : v ∈ R.lines) : z < d.sign (height x v) :=
        he _ (disjoint_left.mp hd.symm hv) (hl.clear_left_half hr ho hv)
      have hr' : d.sign (height x u) < d.sign (height x L.root) := by
        apply endpoint_test hx' hl.finite
        · exact fun he => hn (he.symm ▸ mem_union_left _ hl.root_mem)
        · rw [ha, hl.start]
        · rw [hl.finish]
          exact hu.le
      refine ⟨z, (hL.extend hR).add_root hr', ?_⟩
      intro v hv hc
      exact he v (fun hm => hv (mem_insert_of_mem (mem_union_left _ hm)))
        ⟨hc.1, (hC v hc).le, fun P hp => hc.2.2 P (mem_insert_of_mem (mem_union_left _ hp))⟩
    · let f := fun v => d.sign (height C.x v)
      have hs (v) (hv : v ∈ L.lines ∪ R.lines) : d.sign C.z ≤ f v :=
        (mem_union.mp hv).elim (hl.at_tips.2.side _) (hr.at_tips.1.side _)
      have hi : incident (L.lines ∪ R.lines) f (d.sign C.z) = 2 * n := by
        have h₁ := hl.at_tips.2.count
        have h₂ := hr.at_tips.1.count
        unfold incident at *
        rw [count_union hd, two_mul]
        have he (v : Wire) : f v = d.sign C.z ↔ (Tip.pt C).eval v = (Tip.pt C).level :=
          Bend.sign_eq_sign
        rw [filter_congr (s := L.lines) (fun v _ => he v),
          filter_congr (s := R.lines) (fun v _ => he v), h₁, h₂]
      exact ⟨_, (Layer.at_split hs hi).add_root hu, fun v _ hc => hC v hc⟩
    · have hx' : Inside (.pt C) B x := ⟨h, hx.2⟩
      obtain ⟨z, hR, he⟩ := ihr hx'
      have hL (v) (hv : v ∈ L.lines) : z < d.sign (height x v) :=
        he _ (disjoint_left.mp hd hv) (hl.clear_right_half hr ho hv)
      have hl' : d.sign (height x u) < d.sign (height x R.root) := by
        apply endpoint_test hx' hr.finite
        · exact fun he => hn (he.symm ▸ mem_union_right _ hr.root_mem)
        · rw [hr.start]
          exact hu.le
        · rw [hb, hr.finish]
      have hU := (hR.extend hL).add_root hl'
      rw [union_comm] at hU
      refine ⟨z, hU, ?_⟩
      intro v hv hc
      exact he v (fun hm => hv (mem_insert_of_mem (mem_union_right _ hm)))
        ⟨(hC v hc).le, hc.2.1, fun P hp => hc.2.2 P (mem_insert_of_mem (mem_union_right _ hp))⟩

end Dyadic
end Unbalanced
