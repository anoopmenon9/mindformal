import MindFormal.Run.A595Carried.PreAct

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A full prescribed-response score estimate yields the native threshold
band. Causality and the two native schedules derive the necessary prefix;
neither an actual hit nor a threshold sandwich is a premise. -/
theorem preAct_endpoint_band {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c,(h c).val=nativeActionHistory (F.schedule h c))
    (focus target : Fin N)
    (hi : ((F.schedule h true).search 0).event=some (0,focus))
    (hp : H≤F.pause true) (read : E → ℝ) (reference : ℝ → ℝ) (bar error : ℝ)
    (hg : ∀ x,F.guard false x target=read x-bar)
    (hoff : ∀ x j,j≠target → F.guard false x j<0)
    (hr : MonotoneOn reference (Icc 0 H))
    (he : ∀ t∈Icc 0 H,
      |read ((F.path (preActClocks focus)).IccExtend F.horizon_nonneg t)-reference t|≤error) :
    (bar≤reference H-error → ∃ t,((F.schedule h false).search 0).event=some (t,target)) ∧
    ((∃ k t,((F.schedule h false).search k).event=some (t,target)) →
      bar≤reference H+error) := by
  have first_label {t : ℝ} {j : Fin N}
      (hj : ((F.schedule h false).search 0).event=some (t,j)) : j=target := by
    have hq := (((F.schedule h false).search 0).attained t j hj).2.2
    by_contra hn
    exact (not_le_of_gt (hoff _ j hn)) hq
  constructor
  · intro hbar
    have hq : 0≤F.guard false
        ((F.path (preActClocks focus)).IccExtend F.horizon_nonneg H) target := by
      rw [hg]
      have hs := (abs_le.mp (he H ⟨F.horizon_nonneg,le_rfl⟩)).1
      linarith
    obtain ⟨t,j,hj⟩ := preAct_qualified_by F h hh focus target hi hp hq
    exact ⟨t,by simpa only [first_label hj] using hj⟩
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
    have hu := (abs_le.mp (he s ⟨hs0,hsH⟩)).2
    have hm := hr ⟨hs0,hsH⟩ ⟨F.horizon_nonneg,le_rfl⟩ hsH
    linarith

end
end MindFormal.A595Carried
