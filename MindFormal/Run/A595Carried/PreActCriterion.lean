import MindFormal.Run.A595Carried.PreActBand

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Exact first-hit criterion for a released action clock before the next
focus release. Feedback after the act may be arbitrary: strict-past solver
causality identifies only the prefix that is needed to decide the act. -/
theorem preAct_hit_iff {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c,(h c).val=nativeActionHistory (F.schedule h c))
    (focus target : Fin N)
    (hi : ((F.schedule h true).search 0).event=some (0,focus))
    (hp : H≤F.pause true) (read : E → ℝ) (bar : ℝ)
    (hg : ∀ x,F.guard false x target=read x-bar)
    (hoff : ∀ x j,j≠target → F.guard false x j<0) :
    (∃ k t,((F.schedule h false).search k).event=some (t,target)) ↔
      ∃ t∈Icc 0 H,bar≤read ((F.path (preActClocks focus)).IccExtend F.horizon_nonneg t) := by
  have first_label {t : ℝ} {j : Fin N}
      (hj : ((F.schedule h false).search 0).event=some (t,j)) : j=target := by
    have hq := (((F.schedule h false).search 0).attained t j hj).2.2
    by_contra hn
    exact (not_le_of_gt (hoff _ j hn)) hq
  constructor
  · rintro ⟨k,t,hk⟩
    have hsome : ∃ s j,((F.schedule h false).search 0).event=some (s,j) := by
      cases h0 : ((F.schedule h false).search 0).event with
      | some p => exact ⟨p.1,p.2,rfl⟩
      | none =>
        have hn := native_terminal_after (F.schedule h false) 0 k (Nat.zero_le k) h0
        rw [hn] at hk
        cases hk
    obtain ⟨s,j,hs⟩ := hsome
    have hj := first_label hs
    subst j
    have hat := ((F.schedule h false).search 0).attained s target hs
    have hs0 : 0 ≤ s := by simpa only [(F.schedule h false).initial_release] using hat.1
    have hsH := hat.2.1
    have hpath := preAct_prefix F h hh focus hi ⟨s,hs0,hsH⟩ (hsH.trans hp)
      (native_before_first _ hs) ⟨s,hs0,hsH⟩ le_rfl
    have hpath' : (F.path h).IccExtend F.horizon_nonneg s=
        (F.path (preActClocks focus)).IccExtend F.horizon_nonneg s := by
      simpa only [ContinuousMap.coe_IccExtend,IccExtend_of_mem F.horizon_nonneg _
        (show s∈Icc 0 H from ⟨hs0,hsH⟩)] using hpath
    have hqual := hat.2.2
    change 0≤F.guard false ((F.path h).IccExtend F.horizon_nonneg s) target at hqual
    rw [hg,hpath'] at hqual
    exact ⟨s,⟨hs0,hsH⟩,by linarith⟩
  · rintro ⟨s,hs,hq⟩
    cases h0 : ((F.schedule h false).search 0).event with
    | some p =>
      rcases p with ⟨s,j⟩
      have hj := first_label h0
      subst j
      exact ⟨0,s,h0⟩
    | none =>
      have hb : ∀ k t j,((F.schedule h false).search k).event=some (t,j) → H≤t := by
        intro k t j hk
        have hn := native_terminal_after (F.schedule h false) 0 k (Nat.zero_le k) h0
        rw [hn] at hk
        cases hk
      have hx := preAct_prefix F h hh focus hi ⟨H,F.horizon_nonneg,le_rfl⟩ hp hb
        ⟨s,hs⟩ hs.2
      have hpath : (F.path h).IccExtend F.horizon_nonneg s=
          (F.path (preActClocks focus)).IccExtend F.horizon_nonneg s := by
        simpa only [ContinuousMap.coe_IccExtend,IccExtend_of_mem F.horizon_nonneg _ hs] using hx
      have hneg := ((F.schedule h false).search 0).deferred h0 s
        (by simpa only [(F.schedule h false).initial_release] using hs) target
      change F.guard false ((F.path h).IccExtend F.horizon_nonneg s) target<0 at hneg
      rw [hg,hpath] at hneg
      exact False.elim (by linarith)

end
end MindFormal.A595Carried
