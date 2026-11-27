import MindFormal.Run.CompletedStopping
import MindFormal.Tools.ContinuousSourceMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "E" => W.group admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "cut" => W.completionCut admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- The driver at native completion is jointly measurable in the entire
entering state and the original fresh sources. -/
theorem completedDriver_measurable (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    Measurable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (P H).driver p.2 a (cut H participants p) i) :=
  (measurable_pi_apply i).comp (continuous_eval.measurable.comp
    (((P H).driver_measurable a |>.comp measurable_snd).prodMk
      (W.completionCut_measurable admission constant complete start H participants)))

/-- At every entering state, every own constant-loading coordinate is
integrable and centered at the native completion. The bounded stopping
property is derived for the original ground; no restart or moment is held. -/
theorem fixedState_driver_mean (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (x : (P H).State) (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    Integrable (fun w ↦ (P H).driver w a (cut H participants (x,w)) i) (E).freshLaw ∧
      (∫ w, (P H).driver w a (cut H participants (x,w)) i ∂(E).freshLaw) = 0 := by
  have := G.probability
  let τ := fun ω ↦ (P H).stepDuration participants (x,W.world.sources ω)
  have hτ := W.fixedState_step_stopping admission constant complete start H participants x
  have hb (ω) : τ ω ≤ H := by
    simpa only [Real.toNNReal_coe] using
      (P H).stepDuration_le participants (x,W.world.sources ω)
  have hj (j : J) := W.world.sourceLaw.continuousSources_stopped_mean complete (.inl j) hτ H hb
  have hraw : Integrable (fun ω ↦ (P H).driver (W.world.sources ω) a
      (cut H participants (x,W.world.sources ω)) i) G.μ ∧
      (∫ ω, (P H).driver (W.world.sources ω) a
        (cut H participants (x,W.world.sources ω)) i ∂G.μ) = 0 := by
    change Integrable (fun ω ↦ ∑ j, (constant a).matrix i j *
      (W.world.sources ω (.inl j) (τ ω) - W.world.sources ω (.inl j) 0)) G.μ ∧
      (∫ ω, ∑ j, (constant a).matrix i j *
        (W.world.sources ω (.inl j) (τ ω) - W.world.sources ω (.inl j) 0) ∂G.μ) = 0
    simp only [GroupEquationWorld.sources, BrownianFiltration.continuousSources_zero, sub_zero]
    refine ⟨integrable_finsetSum _ (fun j _ ↦ (hj j).1.const_mul _), ?_⟩
    rw [integral_finsetSum _ (fun j _ ↦ (hj j).1.const_mul _)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hj j).2, mul_zero]
  have hjm := W.completedDriver_measurable admission constant complete start H participants a i
  have hm := hjm.comp (measurable_prodMk_left (x := x))
  have hs := W.world.sourceLaw.continuousSources_measurable complete
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).mpr hraw.1,
    (integral_map hs.aemeasurable hm.aestronglyMeasurable).trans hraw.2⟩

/-- One integrable fresh-source bound works for every entering state.
It is obtained from finite Brownian path maxima, not from state moments. -/
theorem completedDriver_bound (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    ∃ b : (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) → ℝ,
      Integrable b (E).freshLaw ∧ ∀ p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)),
        ‖(P H).driver p.2 a (cut H participants p) i‖ ≤ b p.2 := by
  have := G.probability
  let b := fun w : J ⊕ W.world.Private → C(ℝ≥0, ℝ) ↦
    ∑ j : J, ‖(constant a).matrix i j‖ * (2 * ‖sourceWindow H (w (.inl j))‖)
  have hw (j : J) : Integrable
      (fun w : J ⊕ W.world.Private → C(ℝ≥0, ℝ) ↦ ‖sourceWindow H (w (.inl j))‖)
        (E).freshLaw :=
    (integrable_map_measure (((sourceWindow_measurable H).comp
      (measurable_pi_apply (Sum.inl j))).norm.aestronglyMeasurable)
        (W.world.sourceLaw.continuousSources_measurable complete).aemeasurable).mpr
      (W.world.sourceLaw.continuousSources_window_integrable complete (.inl j) H)
  refine ⟨b, integrable_finsetSum _ (fun j _ ↦ ((hw j).const_mul 2).const_mul _), ?_⟩
  intro p
  change ‖∑ j, (constant a).matrix i j *
    (p.2 (.inl j) ((P H).stepDuration participants p) - p.2 (.inl j) 0)‖ ≤ b p.2
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  have ht : (P H).stepDuration participants p ≤ H := by
    simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p
  calc
    _ ≤ ‖sourceWindow H (p.2 (.inl j))‖ + ‖sourceWindow H (p.2 (.inl j))‖ :=
      add_le_add (sourceWindow_bound H _ ht) (sourceWindow_bound H _ bot_le)
    _ = _ := by ring

/-- The stopped own driver has mean zero under any probability entering
law times the fresh law. In particular it is centered under every invariant
completed flow, without any state moment hold. -/
theorem completed_driver_mean (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π] (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (P H).driver p.2 a (cut H participants p) i) (π.prod (E).freshLaw) ∧
      (∫ p, (P H).driver p.2 a (cut H participants p) i ∂(π.prod (E).freshLaw)) = 0 := by
  obtain ⟨b, hb, hbound⟩ := W.completedDriver_bound admission constant complete start
    H participants a i
  have hib : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦ b p.2)
      (π.prod (E).freshLaw) := measurePreserving_snd.integrable_comp_of_integrable hb
  have hm := W.completedDriver_measurable admission constant complete start H participants a i
  have hi := hib.mono' hm.aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [(W.fixedState_driver_mean admission constant complete start H participants _ a i).2]
  exact integral_zero _ _

end HomogeneousGroupWorld
end
end MindFormal
