import MindFormal.Run.ReachableLearning.Reference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- PG1.20's integrated envelope supremum implies the integrable forcing
discrepancy required by the reflected comparison. Only this realized native
history occurs. The finite coupled input is used to prove measurability, and
is identified with the global input/pulse on the closed horizon. In particular
no measurability or finite-supremum hypothesis is imposed on the envelope. -/
theorem PhysicalGlobalData.reference_discrepancy
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (R : LearningReference G.data H)
    (B : Set (MindState (Fin N) n T Λ)) {A : ℝ} (hA : 0 ≤ A)
    (href : ∀ t, R.path t ∈ B)
    (budget : (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B,
      ENNReal.ofReal ‖assembledDrift G.data (G.input t) (G.pulse t) s.val -
        assembledDrift G.data (R.input t) (R.mode t) s.val‖) ≤ ENNReal.ofReal A) :
    ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 H ∧
      (∀ t : HorizonTime (H : ℝ), (∫ z in (0 : ℝ)..(t : ℝ), m z) ≤ A) ∧
      ∀ t : HorizonTime (H : ℝ),
        ‖assembledDrift G.data (G.input t) (G.pulse t) (R.path t) -
          assembledDrift G.data (R.input t) (R.mode t) (R.path t)‖ = m t := by
  let D := G.toFinite H
  let m := fun t ↦ ‖assembledDrift (extendMindData G.data) (D.coupledInput t)
    (D.coupledMode t) (R.path.IccExtend H.coe_nonneg t) -
    assembledDrift (extendMindData G.data) (R.input t) (R.mode t)
      (R.path.IccExtend H.coe_nonneg t)‖
  have he := (assembledDrift_localLipschitz (extendMindData G.data)
    (extendMindData_regular G.data G.regular)).continuous
  have hu : Measurable D.coupledInput := D.world.measurable _ (D.coupledHistory false).property
  have hq : Measurable D.coupledMode := historyPulse_measurable _ _
  have hy : Measurable (R.path.IccExtend H.coe_nonneg) :=
    (R.path.IccExtend H.coe_nonneg).continuous.measurable
  have hmeas : Measurable m :=
    ((he.measurable.comp (hu.prodMk (hq.prodMk hy))).sub
      (he.measurable.comp (R.input_measurable.prodMk (R.mode_measurable.prodMk hy)))).norm
  have heq (t : HorizonTime (H : ℝ)) :
      ‖assembledDrift G.data (G.input t) (G.pulse t) (R.path t) -
        assembledDrift G.data (R.input t) (R.mode t) (R.path t)‖ = m t := by
    have hu' : G.input t = D.coupledInput t := physicalGlobal_input_eq G H t t.property
    have hq' : G.pulse t = D.coupledMode t := funext (physicalGlobal_pulse_eq G H t t.property)
    dsimp only [m]
    rw [show R.path.IccExtend H.coe_nonneg t = R.path t from
      Set.IccExtend_val H.coe_nonneg R.path t, ← hu', ← hq',
      extendMindData_drift_eq G.data _ _ _ (G.input_nonneg t) (G.pulse_mem t)
        (R.physical t).2,
      extendMindData_drift_eq G.data _ _ _ (R.input_nonnegative t t.property)
        (R.mode_binary t t.property) (R.physical t).2]
  have hbound : (∫⁻ t in Ioc (0 : ℝ) H, ENNReal.ofReal (m t)) ≤ ENNReal.ofReal A := by
    apply le_trans (lintegral_mono_ae ?_) budget
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let tp : HorizonTime (H : ℝ) := ⟨t,ht.1.le,ht.2⟩
    rw [← heq tp]
    exact le_iSup_of_le (⟨R.path tp,href tp⟩ : B) le_rfl
  have hn : ∀ t, 0 ≤ m t := fun t ↦ norm_nonneg _
  have hmi : IntegrableOn m (Ioc (0 : ℝ) H) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      hmeas.aestronglyMeasurable (Eventually.of_forall hn)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hi : IntervalIntegrable m volume 0 H :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mpr hmi
  have htotal : (∫ t in (0 : ℝ)..H, m t) ≤ A := by
    rw [intervalIntegral.integral_of_le H.coe_nonneg,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hmi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hA)
  exact ⟨m,hi,fun t ↦ (intervalIntegral.integral_mono_interval le_rfl t.property.1
    t.property.2 (Eventually.of_forall hn) hi).trans htotal,heq⟩

end
end MindFormal
