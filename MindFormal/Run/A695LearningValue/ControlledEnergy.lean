import MindFormal.Run.A695LearningValue.ControlledPath
import MindFormal.Run.AccessibleOutcome.Control
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {d : MindDriftData (Fin N) n T Λ}

/-- The inverse-loading residual of a prescribed C1 complete state has
finite energy. Compactness bounds its derivative; primitive regularity
bounds all I--III/D4 drifts, including the measured input and mode. -/
theorem ControlledPath.finite_energy (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d)
    (state : ℝ → MindState (Fin N) n T Λ)
    (smooth : ∀ c, ContDiff ℝ 1 (fun t ↦ state t c))
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) :
    ∀ j, MemLp (fun t ↦ controlDerivative S state
      (learningForcing d H.coe_nonneg R.input R.mode R.path) t j) 2
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  let v : ℝ → MindState (Fin N) n T Λ := fun t c ↦ deriv (fun s ↦ state s c) t
  have hv : Continuous v := continuous_pi fun c ↦ (smooth c).continuous_deriv_one
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hv.norm.continuousOn
  obtain ⟨U,hU,hub⟩ := R.input_bound
  let g := learningForcing d H.coe_nonneg R.input R.mode R.path
  have hg : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    (R.forcing_integrable hd).1.aestronglyMeasurable
  let B := fullBoxDriftBound d hd U ‖R.path‖
  have hgb (t : ℝ) (ht : t ∈ Ioc 0 (H : ℝ)) : ‖g t‖ ≤ B := by
    let a : HorizonTime H := ⟨t,ht.1.le,ht.2⟩
    change ‖assembledDrift d (R.input t) (R.mode t)
      (R.path.IccExtend H.coe_nonneg t)‖ ≤ B
    rw [show R.path.IccExtend H.coe_nonneg t = R.path a from
      Set.IccExtend_val H.coe_nonneg R.path a]
    exact physicalDrift_box_bound d hd hU (norm_nonneg _)
      _ _ (R.path a) (hub t a.property)
      (binary_array_norm _ (R.mode_binary t a.property))
      (ContinuousMap.norm_coe_le_norm R.path a)
      (R.input_nonnegative t a.property) (R.mode_binary t a.property) (R.physical a).2
  let A := S.symm.toContinuousLinearMap.comp (noisyProjection (Λ := Λ))
  have hmeas : AEStronglyMeasurable (fun t ↦ A (v t - g t))
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    A.continuous.comp_aestronglyMeasurable (hv.aestronglyMeasurable.sub hg)
  intro j
  let pr : (Noisy N n T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  apply MemLp.of_bound (pr.continuous.comp_aestronglyMeasurable hmeas) (‖A‖ * (M + B))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hvt : ‖v t‖ ≤ M := hM ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
  change ‖A (v t - g t) j‖ ≤ _
  exact (norm_le_pi_norm _ j).trans ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hvt (hgb t ht))) (norm_nonneg A)))

/-- Subtracting the complete drift, solving D4, and integrating the L2
inverse-loading residual produces precisely the required continuous
driver. Its finite energy and loading identity are derived conclusions. -/
theorem ControlledPath.energy_control (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d)
    (state : ℝ → MindState (Fin N) n T Λ)
    (same : ∀ t : HorizonTime H, state t = R.path t)
    (smooth : ∀ c, ContDiff ℝ 1 (fun t ↦ state t c))
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (trace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun s ↦ state s (.inr (.inr (.inr (i,l))))) t =
        learningForcing d H.coe_nonneg R.input R.mode R.path t
          (.inr (.inr (.inr (i,l))))) :
    ∃ f : Noisy N n T → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))),
      (∀ j, Continuous (DeterministicBrownianShift.Joint.primitive H f j)) ∧
      (∀ j, DeterministicBrownianShift.Joint.primitive H f j 0 = 0) ∧
      ∀ t : HorizonTime H,
        fullLoading (Λ := Λ) S
          (fun j ↦ DeterministicBrownianShift.Joint.primitive H f j ⟨t,t.property.1⟩) =
            R.requiredDriver hd t := by
  let g := learningForcing d H.coe_nonneg R.input R.mode R.path
  have he := R.finite_energy hd state smooth S
  let f := controlLp S state g he
  refine ⟨f,fun j ↦ DeterministicBrownianShift.Joint.continuous_primitive H f j,
    fun j ↦ DeterministicBrownianShift.Joint.primitive_zero H f j,?_⟩
  have hac (c) : AbsolutelyContinuousOnInterval (fun t ↦ state t c) 0 (H : ℝ) :=
    (smooth c).contDiffOn.absolutelyContinuousOnInterval
  intro t
  have ht := loaded_primitive S state g hac (R.forcing_integrable hd) he trace
    ⟨t,t.property.1⟩ t.property.2
  have h0 : state 0 = R.start.val :=
    (same ⟨0,le_rfl,H.coe_nonneg⟩).trans R.initial
  change fullLoading (Λ := Λ) S
    (fun j ↦ DeterministicBrownianShift.Joint.primitive H f j ⟨t,t.property.1⟩) =
      R.path t - R.start.val - ∫ s in (0 : ℝ)..(t : ℝ), g s
  rw [← same t,← h0]
  exact ht

end
end MindFormal.A695LearningValue
