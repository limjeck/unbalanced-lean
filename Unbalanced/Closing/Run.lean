module

public import Unbalanced.Closing.Final

/-!
# The last run of protected blocks

Check all four subchains and the three seams for every wire. The
additional crossings are supplied by the extended ascent. The last
parallel exits have no such crossings.
-/

@[expose] public section

namespace Unbalanced.Closing.Final

open Finset Step

variable {k b M n : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w u : Wire}
  (s : Final k b M n L t D W E V S G I P X Q N A T R U B)

include s

def whole := Chain.cat (.one s.left.block) origin (.cat N P
  (.cat (traverse 1 X A T R) Q (.one s.right.block)))

theorem accept (hl : (Chain.one s.left.block).Admits w) (hf : N.Admits w)
    (ht : (traverse 1 X A T R).Admits w) (hr : (Chain.one s.right.block).Admits w)
    (h₁ : height origin.x w = origin.z → w ∈ U.lines ∨ w ∈ N.first.T.lines)
    (h₂ : height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines)
    (h₃ : height Q.x w = Q.z → w ∈ B.lines ∨ w ∈ R.last.T.lines) :
    s.whole.Admits w := by
  refine ⟨hl,⟨hf,⟨ht,hr,?_⟩,?_⟩,?_⟩
  · intro he hn hm
    exact (hm ((h₃ he).resolve_right hn)).elim
  · intro he hn hm
    have hh := (h₂ he).resolve_right hm
    rw [← s.front.exits] at hh
    exact (hn (mem_filter.mp hh).1).elim
  · intro he hn hm
    exact (hm ((h₁ he).resolve_left hn)).elim

theorem regular (hw : w ∈ family D G (returning B) A T R) :
    s.whole.Admits w ∧ w.slope ≠ parallel := by
  obtain ⟨hl,hh,hn⟩ := s.first_side hw
  have hf := s.front.accepts (family D G (returning B) A T R)
    (subset_union_left.trans subset_union_left) (fun _ hm => s.control hm) w hw
    (s.route.before_all (fun _ hm => s.east hm) hw).front
  exact ⟨s.accept hl hf (s.middle.admits _ hw) (s.last_side hw)
    (fun he => (hh he).elim) (s.middle.hitL _ hw)
    (fun he => (s.middle.hitR _ hw he).imp_left fun hm => (mem_filter.mp hm).1),hn⟩

theorem extra (hw : w ∈ I ∪ U.lines) :
    s.whole.Admits w ∧ (w.slope = parallel → w ∈ U.lines) := by
  have hh : (Chain.one s.left.block).Admits w ∧ N.Admits w ∧
      (height origin.x w = origin.z → w ∈ U.lines ∨ w ∈ N.first.T.lines) ∧
      9/10 < w.slope ∧ w.slope ≤ 3/2 ∧ P.z < height P.x w ∧
      (w.slope = parallel → w ∈ U.lines) := by
    rcases mem_union.mp hw with hm | hm
    · obtain ⟨hl,hr,hi⟩ := s.front.shallow _ hm
      have ht : 4/5 ≤ P.x := s.route.first_bounds.1
      have hmul := mul_lt_mul_of_pos_right hl (show 0 < P.x by linarith)
      refine ⟨s.left.above (by linarith) (s.front.above _ hm),s.front.extra _ hm,
        fun he => .inr (s.front.entries _ hm he),by linarith,by linarith,?_,?_⟩
      · unfold height
        linarith [abs_lt.mp hi,abs_lt.mp s.route.west.close,s.route.param.tiny]
      · intro he
        unfold parallel at he
        linarith
    · obtain ⟨hl,hh⟩ := s.left.slopes _ hm
      obtain ⟨ha,hp⟩ := s.front.overhead (s.route.west.start_below s.route.param)
        (by linarith : 1 < w.slope) (s.left.weak hm)
      exact ⟨.inl hm,ha,fun _ => .inl hm,by linarith,hh,hp,fun _ => hm⟩
  obtain ⟨hl,hf,h₁,h₂,h₃,hp,honly⟩ := hh
  obtain ⟨ht,hq⟩ := s.route.check_extra h₂ h₃ hp (s.crosses w hw)
  exact ⟨s.accept hl hf ht (s.right.below h₃ hq.le) h₁ (fun he => (hp.ne he.symm).elim)
    (fun he => (hq.ne he).elim),honly⟩

theorem exit (hw : w ∈ B.lines) (hs : w.slope = parallel) : s.whole.Admits w := by
  obtain ⟨hl,hh⟩ := s.left.parallel_above hs (s.right.intercept s.route.climb s.route.param hw hs)
  have h₁ : 1 < w.slope := by rw [hs,parallel]; norm_num
  obtain ⟨hf,hp⟩ := s.front.overhead (s.route.west.start_below s.route.param) h₁ hh.le
  have ha := s.route.west.arc.fits.clear_from_left (w := w) (d := .upper)
    (by rw [s.route.west.arc.start]; exact hp.le)
    (fun v hv => show v.slope < w.slope by linarith [s.route.west_slopes hv])
  have hr := s.route.climb.arc.fits.clear_from_right (w := w) (d := .upper)
    (by rw [s.route.climb.arc.finish]; exact s.right.weak hw)
    (fun _ hv => s.order hw hv)
  rw [s.route.west.arc.finish] at ha
  rw [s.route.climb.arc.start] at hr
  have hx : X.z < height X.x w := ha.2
  have hk : (K 1).z < height (K 1).x w := hr.2
  have ht := s.route.across_lower hx hk
  exact s.accept hl hf ⟨ha.1.admits s.route.west.arc.fits,⟨ht,hr.1.admits s.route.climb.arc.fits,
    fun he => (hk.ne he.symm).elim⟩,fun he => (hx.ne he.symm).elim⟩ (.inl hw)
    (fun he => (hh.ne he.symm).elim) (fun he => (hp.ne he.symm).elim) (fun _ => .inl hw)

theorem checked (hw : w ∈ wires D G I A T R U B) :
    s.whole.Admits w ∧ (w.slope = parallel → w ∈ U.lines ∨ w ∈ B.lines) := by
  rcases mem_union.mp hw with hm | hm
  · have hh : w ∈ family D G (returning B) A T R ∨ (w ∈ B.lines ∧ w.slope = parallel) := by
      rw [family,mem_union] at hm ⊢
      rcases hm with hm | hm
      · exact .inl (.inl hm)
      by_cases hs : w.slope = parallel
      · exact .inr ⟨hm,hs⟩
      · exact .inl (.inr (mem_filter.mpr ⟨hm,hs⟩))
    rcases hh with hh | ⟨hw,hs⟩
    · exact ⟨(s.regular hh).1,fun he => ((s.regular hh).2 he).elim⟩
    · exact ⟨s.exit hw hs,fun _ => .inr hw⟩
  · exact ⟨(s.extra hm).1,fun he => .inl ((s.extra hm).2 he)⟩

theorem cover : s.whole.lines ⊆ wires D G I A T R U B := by
  intro w hw
  change w ∈ U.lines ∪ (N.lines ∪ (A.lines ∪ (T.lines ∪ R.lines) ∪ B.lines)) at hw
  have hh : w ∈ N.lines → w ∈ D.F ∪ G ∪ I := fun hm => s.front.lines hm
  simp only [mem_union,wires,family] at hw hh ⊢
  tauto

theorem drawing : HasDrawing k (wires D G I A T R U B).card := by
  have hf : s.whole.Fits k := s.fits
  have hr := Chain.run hf s.cover (fun _ hw => (s.checked hw).1)
  apply hr.drawing (s := parallel)
  refine ⟨rfl,rfl,rfl,rfl,fun _ hw => (s.checked hw).2,?_⟩
  intro u hu _ v hv he
  exact (s.left.intercept hu).2.trans (lt_trans (by norm_num)
    (s.right.intercept s.route.climb s.route.param hv he))

end Unbalanced.Closing.Final
