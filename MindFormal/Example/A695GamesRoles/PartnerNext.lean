import MindFormal.Example.A695GamesRoles.NativeControls
import MindFormal.Example.A695GamesRoles.PartnerReadMargins
import MindFormal.Example.A695GamesRoles.PartnerPhases

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}
    {L : r.Regulator} {ω : Ω}
    (S : Scale epsilon) (P : SamplePath L ω 1)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000)

include P in
theorem partner_initial_mark :
    ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val 0=
      (0,Sum.inl 1) := by
  let H := nativeHorizon epsilon he
  have h0 : (0:ℝ) ∈ Icc 0 (horizon epsilon) := ⟨le_rfl,(horizon_positive he).le⟩
  have hg := P.native_guard h0
  have hs := P.native_score h0
  rw [P.initial] at hg hs
  have hm : (complete L).observed.RaceMargin H ω 1 false 0 1 0 0 := by
    refine ⟨?_,(horizon_positive he).le,?_,?_,?_⟩
    · rw [A678NativeEncounter.release_zero]
      exact le_rfl
    · intro t ht htl
      rw [A678NativeEncounter.release_zero] at ht
      change 0 ≤ t at ht
      exact (not_lt_of_ge ht htl).elim
    · rw [hg,action_guard _ _ _ _ _ (start_physical arm 1)]
      norm_num [start,mindActivity,mindValue,partnerStart]
    · intro t ht j hj hq
      have ht0 : t=0 := le_antisymm ht.2 ht.1
      subst t
      rw [hg,action_guard _ _ _ _ _ (start_physical arm 1)] at hq ⊢
      rw [hs,action_score _ _ _ _ _ (start_physical arm 1),
        action_score _ _ _ _ _ (start_physical arm 1)]
      fin_cases j <;> norm_num [start,mindActivity,mindValue,partnerStart] at *
  obtain ⟨t,ht,hm⟩ := hm.native_mark
  simpa only [le_antisymm ht.2 ht.1] using hm

include S hn hcarrier in
theorem partner_next_mark (k : Fin 10) (hk : 0 < k.val)
    {prev : ℝ} {w : Fin 7}
    (hprev : prev∈Icc (phaseTime epsilon ⟨k.val-1,by omega⟩)
      (phaseTime epsilon ⟨k.val-1,by omega⟩+epsilon/2))
    (hmark : ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val
      (k.val-1)=(prev,Sum.inl w))
    (hbank : ∀ t∈Icc 0 (phaseTime epsilon k+epsilon/2),∀ i b,
      |mindValue (P.sharp.state t) i b ()-RetainedEligibility.value arm 3 epsilon t i b| ≤ 1/1000) :
    ∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val k.val=
        (t,Sum.inl (phaseWinner arm k)) := by
  let H := nativeHorizon epsilon he
  have hD := phase_deadline S.half k
  have hS := phaseTime_nonnegative he k
  have hSep := phaseTime_separated he (⟨k.val-1,by omega⟩:Fin 10) k (by change k.val-1<k.val; omega)
  have hrel : (complete L).observed.nativeRelease H ω 1 false k.val=prev+1 := by
    have hh := A678NativeEncounter.release_next (complete L) H ω 1 false (k.val-1) prev w hmark
    change (complete L).observed.nativeRelease H ω 1 false (k.val-1+1)=prev+1 at hh
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k.val)] using hh
  have hx := (fun t ht ↦ (P.activity_trace S hn t ht).1)
  have hT := P.partner_targets S hn hcarrier
  have hfast := P.partner_fast S
  have hnoise := fun t ht c ↦ P.driver_tiny S hn (t:=t) ht c
  have hb : ∀ t∈Icc 0 (phaseTime epsilon k+epsilon/2),∀ i,
      mindValue (P.sharp.state t) i 0 ()-mindValue (P.sharp.state t) i 1 ()∈
        Icc (-1/500:ℝ) (3001/500) := by
    intro t ht
    exact partner_bank_bounds _ he.le ht.1 (hbank t ht)
  have hinit : ∀ i,mindActivity (P.sharp.state (phaseTime epsilon k)) i ≤ 1/100000 :=
    partner_off_activity P.sharp S.half hnoise hx hT hfast.1 k hk
      ⟨hS,by linarith [he]⟩ ⟨by linarith,le_rfl⟩
  have hm : (complete L).observed.RaceMargin H ω 1 false k.val (phaseWinner arm k)
      (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2) := by
    refine ⟨?_,hD,?_,?_,?_⟩
    · rw [hrel]
      linarith [hprev.2,S.half.2]
    · intro t ht htl i
      rw [hrel] at ht
      have htH : t∈Icc 0 (horizon epsilon) :=
        ⟨by linarith [hprev.1,phaseTime_nonnegative he (⟨k.val-1,by omega⟩:Fin 10)],by linarith [he]⟩
      have hsmall := partner_off_activity P.sharp S.half hnoise hx hT hfast.1 k hk htH
        ⟨by linarith [hprev.1],htl.le⟩ i
      rw [P.native_guard htH]
      exact partner_below he _ (P.sharp.physical t) i
        (hsmall.trans (by norm_num)) (hb t ⟨htH.1,by linarith [he]⟩ i).2
    · have htH : phaseTime epsilon k+epsilon/2∈Icc 0 (horizon epsilon) :=
        ⟨by linarith [he],hD⟩
      rw [P.native_guard htH]
      have hw : phaseWinner arm k=0 ∨ phaseWinner arm k=1 := by
        unfold phaseWinner policyLabel
        split_ifs <;> simp
      exact partner_above he _ (P.sharp.physical _) _ hw
        (partner_on_large P.sharp S.half hnoise hx hT hfast.2 k (phase_large arm k) hD)
        (hb _ ⟨htH.1,le_rfl⟩ _).1
    · intro t ht i hi hq
      have htH : t∈Icc 0 (horizon epsilon) := ⟨hS.trans ht.1,ht.2.trans hD⟩
      rw [P.native_guard htH] at hq ⊢
      rw [P.native_score htH]
      by_cases hfree : k.val%3=0
      · have hw : phaseWinner arm k=policyLabel arm := by simp [phaseWinner,hfree,Nat.ne_of_gt hk]
        rw [hw] at hi ⊢
        have hgap := partner_free_activity_gap P.sharp S.half hnoise hT k
          (by simp [phaseKind,hfree]) hinit ht htH.2
        have hc := partner_learned_contrast _ he
          ((phase_free_late he k hk hfree).trans ht.1) (hbank t ⟨htH.1,ht.2⟩)
        exact policy_rival he 1 arm _ (P.sharp.physical t)
          (partner_free_dominance he arm _ (P.sharp.physical t) hgap hc) i hi hq
      · have hz : partnerTarget (phaseKind k) i=0 := by
          by_cases hm : k.val%3=1
          · have hw : phaseWinner arm k=0 := by simp [phaseWinner,hm]
            simpa [phaseKind,hfree,hm] using partnerTarget_values.2.2.2.2.2.1 i (by simpa [hw] using hi)
          · have hw : phaseWinner arm k=1 := by simp [phaseWinner,hfree,hm]
            simpa [phaseKind,hfree,hm] using partnerTarget_values.2.2.2.2.2.2 i (by simpa [hw] using hi)
        have hsml := partner_on_small P.sharp S.half hnoise hT k hz (hinit i) ht htH.2
        have hneg := partner_below (K:=K) he _ (P.sharp.physical t) i hsml (hb t ⟨htH.1,ht.2⟩ i).2
        exact (not_le_of_gt hneg hq).elim
  exact hm.native_mark

end
end MindFormal.A695GamesRoles.Learner
