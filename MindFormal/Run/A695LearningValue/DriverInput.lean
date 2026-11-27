import MindFormal.Run.A695LearningValue.DriverTrade
import MindFormal.Run.A695LearningValue.ClippedDriftChange

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Evaluate the alternate complete drift along the first native path and
its actual two histories. This is a coefficient read, not a new solution. -/
def switchedForcing (D E : PhysicalCouplingData H N n T Λ) (t : ℝ) :
    MindState (Fin N) n T Λ :=
  assembledDrift E.data (E.world.input (D.coupledHistory false).val t)
    (historyPulse (E.pause true) (D.coupledHistory true).val t)
    ((physicalPathValue D.coupledPath).IccExtend E.horizon_nonneg t)

/-- Regularity and finite native histories derive integrability of the
alternate full forcing along the old physical path. The alternate solution
and its event record are not hypotheses. -/
theorem switchedForcing_integrable (D E : PhysicalCouplingData H N n T Λ) :
    IntervalIntegrable (switchedForcing D E) volume 0 H := by
  obtain ⟨U,hU,hbound⟩ := E.world.bounded
    (D.coupledHistory false).val (D.coupledHistory false).property
  have hi := localDrift_integrable E.horizon_nonneg
    (assembledDrift_localDriftOn (extendMindData E.data)
      (extendMindData_regular E.data E.regular) hU
      (E.world.input (D.coupledHistory false).val)
      (historyPulse (E.pause true) (D.coupledHistory true).val)
      (E.world.measurable _ (D.coupledHistory false).property)
      (historyPulse_measurable _ _)
      (fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using hbound t ht)
      (fun t _ ↦ binary_array_norm _ (historyPulse_binary _ _ t)))
    (physicalPathValue D.coupledPath)
  apply hi.congr
  intro t ht
  rw [uIoc_of_le E.horizon_nonneg] at ht
  have ht' : t ∈ Icc 0 H := ⟨ht.1.le,ht.2⟩
  apply extendMindData_drift_eq
  · simpa only [PhysicalWorld.input,max_eq_left ht'.1] using
      E.world.nonnegative _ (D.coupledHistory false).property t ht'
  · exact historyPulse_binary _ _ t
  · rw [show (physicalPathValue D.coupledPath).IccExtend E.horizon_nonneg t =
        physicalPathValue D.coupledPath ⟨t,ht'⟩ from
      Set.IccExtend_val E.horizon_nonneg (physicalPathValue D.coupledPath) ⟨t,ht'⟩]
    exact (D.coupledPath ⟨t,ht'⟩).property.2

/-- Integrating the actual complete drift difference is sufficient to
trade deterministic inputs for an additive driver. The conclusion includes
both native histories as a consequence of physical coupled uniqueness. -/
theorem physical_integrated_trade (D E : PhysicalCouplingData H N n T Λ)
    (hs : D.start = E.start) (hp : D.pause = E.pause)
    (hg : D.guard = E.guard) (hv : D.score = E.score)
    (hw : ∀ t : HorizonTime H, E.driver t=D.driver t+
      ∫ s in (0 : ℝ)..(t : ℝ), (switchedForcing D D s-switchedForcing D E s)) :
    D.coupledHistory=E.coupledHistory ∧ D.coupledPath=E.coupledPath := by
  have hiD := switchedForcing_integrable D D
  have hiE := switchedForcing_integrable D E
  apply physical_driver_trade D E hs hp hg hv hiE
  intro t
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1,uIcc_of_le D.horizon_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  change E.start.val+(∫ s in (0 : ℝ)..(t : ℝ), switchedForcing D E s)+E.driver t=
    D.start.val+(∫ s in (0 : ℝ)..(t : ℝ), switchedForcing D D s)+D.driver t
  rw [hw t,intervalIntegral.integral_sub (hiD.mono_set hsub) (hiE.mono_set hsub),hs]
  abel

/-- The clipped original-source control evaluated along the first native
run. State localization is used only for this coefficient and its price. -/
def inputControl (D E : PhysicalCouplingData H N n T Λ)
    (S : (AccessibleOutcome.Noisy N n T → ℝ) ≃L[ℝ]
      (AccessibleOutcome.Noisy N n T → ℝ)) (U R : ℝ≥0) (t : ℝ) :=
  clippedInputControl D.data S U R
    (E.world.input (D.coupledHistory false).val t)
    (D.world.input (D.coupledHistory false).val t)
    (historyPulse (D.pause true) (D.coupledHistory true).val t)
    ((physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t)

/-- In a finite state box, subtracting the loaded localized control from
the driver exactly trades the two original input programs. This proves
native path and record agreement without any assumptions on their winners. -/
theorem physical_clipped_trade (D E : PhysicalCouplingData H N n T Λ)
    (S : (AccessibleOutcome.Noisy N n T → ℝ) ≃L[ℝ]
      (AccessibleOutcome.Noisy N n T → ℝ)) (U R : ℝ≥0)
    (hd : D.data = E.data) (hs : D.start = E.start) (hp : D.pause = E.pause)
    (hg : D.guard = E.guard) (hv : D.score = E.score)
    (hU : ∀ t ∈ Icc 0 H,
      ‖E.world.input (D.coupledHistory false).val t‖ ≤ U ∧
      ‖D.world.input (D.coupledHistory false).val t‖ ≤ U)
    (hR : ∀ t : HorizonTime H, ‖(D.coupledPath t).val‖ ≤ R)
    (hw : ∀ t : HorizonTime H, E.driver t = D.driver t-
      ∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.fullLoading S (inputControl D E S U R s)) :
    D.coupledHistory=E.coupledHistory ∧ D.coupledPath=E.coupledPath := by
  apply physical_integrated_trade D E hs hp hg hv
  intro t
  rw [hw t,sub_eq_add_neg,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le t.property.1] at hs'
  have hsH : s ∈ Icc 0 H := ⟨hs'.1,hs'.2.trans t.property.2⟩
  have hx : (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s =
      (D.coupledPath ⟨s,hsH⟩).val :=
    Set.IccExtend_val D.horizon_nonneg (physicalPathValue D.coupledPath) ⟨s,hsH⟩
  have hload := clippedInputControl_loaded D.data S U R
    (E.world.input (D.coupledHistory false).val s)
    (D.world.input (D.coupledHistory false).val s)
    (historyPulse (D.pause true) (D.coupledHistory true).val s)
    ((physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s)
    (by simpa only [PhysicalWorld.input,max_eq_left hsH.1] using
      E.world.nonnegative _ (D.coupledHistory false).property s hsH)
    (by simpa only [PhysicalWorld.input,max_eq_left hsH.1] using
      D.world.nonnegative _ (D.coupledHistory false).property s hsH)
    (hU s hsH).1 (hU s hsH).2
    (binary_array_norm _ (historyPulse_binary _ _ s))
    (by rw [hx]; exact hR ⟨s,hsH⟩)
    (historyPulse_binary _ _ s) (by rw [hx]; exact (D.coupledPath ⟨s,hsH⟩).property.2)
  simpa only [inputControl,switchedForcing,← hd,← hp,neg_sub] using congrArg Neg.neg hload

end
end MindFormal.A695LearningValue
