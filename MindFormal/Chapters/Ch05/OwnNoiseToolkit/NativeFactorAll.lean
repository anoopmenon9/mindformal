import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRetellingFactor
import MindFormal.Tools.OwnNoiseToolkit.StoppedLoss
set_option linter.style.header false

/-! Simultaneous-in-time localization and removal for the actual adapted F2
factor. The cutoff is applied to its merely integrable loss; no C¹ loss or
moment condition on the uncut native loading is introduced. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

def nativeCutLoss (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  cutLoss (fun t ↦ E.nativeDetailLoss d c t ω)
    (stopTime (E.nativeJointExit a d c R ω) E.horizon) s

def nativeCutFactor (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  integratedLossFactor (fun t ↦ E.nativeCutLoss a d c R t ω) s

theorem nativeCutLoss_integrable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun t ↦ E.nativeCutLoss a d c R t ω) volume 0 E.horizon :=
  cutLoss_integrable _ _ (E.nativeDetailLoss_integrable d c ω) _

/-- The forward factor of the cut loss is exactly the original stopped
factor, including after the working horizon. -/
theorem nativeCutFactor_eq (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    E.nativeCutFactor a d c R s ω = E.nativeStoppedFactor a d c R s ω := by
  change integratedLossFactor
    (cutLoss (fun t ↦ E.nativeDetailLoss d c t ω)
      (stopTime (E.nativeJointExit a d c R ω) E.horizon)) s = _
  rw [integratedLossFactor_cutLoss]
  change integratedLossFactor _ ((min s
      (stopTime (E.nativeJointExit a d c R ω) E.horizon) : ℝ≥0) : ℝ) =
    integratedLossFactor _ ((min
      (stopTime (E.nativeJointExit a d c R ω) s) E.horizon : ℝ≥0) : ℝ)
  congr 2
  apply WithTop.coe_injective
  simp only [WithTop.coe_min, coe_stopTime]
  ac_rfl

theorem nativeCutFactor_predictable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    IsStronglyPredictable E.ground.filtration
      (fun t : ℝ≥0 ↦ E.nativeCutFactor a d c R t) := by
  rw [show (fun t : ℝ≥0 ↦ E.nativeCutFactor a d c R t) =
    E.nativeStoppedFactor a d c R from
      funext fun t ↦ funext fun ω ↦ E.nativeCutFactor_eq a d c R t ω]
  exact E.nativeStoppedFactor_predictable a d c R

theorem nativeCutFactor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) (t : ℝ≥0) (ω : Ω) :
    |E.nativeCutFactor a d c R t ω| ≤ R := by
  rw [E.nativeCutFactor_eq]
  exact E.nativeStoppedFactor_le a d c R hR t ω

def nativeAllWeightedRow (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) (j : J) :
    Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  mulWeightOn E.horizon (fun t ↦ E.nativeCutFactor a d c R t)
    (E.nativeCutFactor_predictable a d c R)
    (fun t _ ω ↦ E.nativeCutFactor_le a d c R hR t ω)
    (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
      (E.nativeJointExit_expected_energy a d c R) j)

/-- Absolute-continuity parts at every time on one event. The actual cut
loss supplies the a.e. derivative; no derivative is taken through the stop. -/
theorem nativeAllWeightedRow_parts (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow a d c R hR) t ω =
      E.nativeCutFactor a d c R t ω *
        stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) t ω -
        ∫ s in (0 : ℝ)..(t : ℝ),
          stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) s.toNNReal ω *
            (E.nativeCutLoss a d c R s ω * E.nativeCutFactor a d c R s ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hac (ω : Ω) : AbsolutelyContinuousOnInterval
      (fun s ↦ E.nativeCutFactor a d c R s ω) 0 E.horizon :=
    integratedLossFactor_ac _ _ (E.nativeCutLoss_integrable a d c R ω)
  have hp := itoVecCont_mulWeightOn_parts_ac_all hB E.horizon
    (E.nativeCutFactor a d c R)
    (fun s ω ↦ E.nativeCutLoss a d c R s ω * E.nativeCutFactor a d c R s ω)
    (E.nativeCutFactor_predictable a d c R)
    (fun t _ ω ↦ E.nativeCutFactor_le a d c R hR t ω)
    (Eventually.of_forall hac)
    (Eventually.of_forall fun ω ↦
      (E.nativeCutLoss_integrable a d c R ω).mul_continuousOn (hac ω).continuousOn)
    (Eventually.of_forall fun ω ↦
      integratedLossFactor_ae_deriv _ _ (E.nativeCutLoss_integrable a d c R ω))
    (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
      (E.nativeJointExit_expected_energy a d c R))
  filter_upwards [hp, E.linearNoise_jointExit_integral a d c R] with ω hpω hn t ht
  have h := hpω t ht
  change itoVecCont E.ground.brownian E.horizon
    (E.nativeAllWeightedRow a d c R hR) t ω = _ at h
  simp_rw [← hn] at h
  exact h

/-- All joint levels disappear uniformly over the working horizon on one
probability-one event. The original unbounded row and original integrable
loss remain in the resulting formula. -/
theorem nativeAllWeightedRow_remove (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow a d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
      integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω) t *
        E.linearNoise a t ω -
        ∫ s in (0 : ℝ)..(t : ℝ), E.linearNoise a s.toNNReal ω *
          (E.nativeDetailLoss d c s ω *
            integratedLossFactor (fun r ↦ E.nativeDetailLoss d c r ω) s) := by
  have := E.ground.probability
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    E.nativeAllWeightedRow_parts a d c (k+2)
      (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))] with ω hp
  filter_upwards [E.nativeJointExit_exhausts a d c ω E.horizon] with k hk t ht
  have hr : stopTime (E.nativeJointExit a d c (k+2) ω) E.horizon = E.horizon := by
    apply WithTop.coe_injective
    rw [coe_stopTime, min_eq_left hk.le]
  have hM {s : ℝ≥0} (hs : s ≤ E.horizon) :
      stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c (k+2)) s ω =
        E.linearNoise a s ω := by
    simp only [stoppedProcess, min_eq_left ((WithTop.coe_le_coe.mpr hs).trans hk.le)]
    rfl
  have hw {s : ℝ≥0} (hs : s ≤ E.horizon) :
      E.nativeCutFactor a d c (k+2) s ω =
        integratedLossFactor (fun r ↦ E.nativeDetailLoss d c r ω) s := by
    change integratedLossFactor (cutLoss _ _) s = _
    rw [hr, integratedLossFactor_cutLoss,
      min_eq_left (show (s : ℝ) ≤ E.horizon from hs)]
  have h := hp k t ht
  rw [hM ht, hw ht] at h
  have hI : (∫ s in (0 : ℝ)..(t : ℝ),
      stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c (k+2)) s.toNNReal ω *
        (E.nativeCutLoss a d c (k+2) s ω * E.nativeCutFactor a d c (k+2) s ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), E.linearNoise a s.toNNReal ω *
        (E.nativeDetailLoss d c s ω *
          integratedLossFactor (fun r ↦ E.nativeDetailLoss d c r ω) s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsH : s.toNNReal ≤ E.horizon :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
    rw [hM hsH]
    have hl : E.nativeCutLoss a d c (k+2) s ω = E.nativeDetailLoss d c s ω := by
      change cutLoss _ _ s = _
      rw [hr]
      exact cutLoss_eq _ _ (hs.2.trans ht)
    rw [hl]
    have hw' := hw hsH
    simpa only [Real.toNNReal_of_nonneg hs.1, NNReal.coe_mk] using
      congrArg (fun z ↦ E.linearNoise a s.toNNReal ω *
        (E.nativeDetailLoss d c s ω * z)) hw'
  exact h.trans (congrArg (fun z : ℝ ↦
    integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω) t *
      E.linearNoise a t ω - z) hI)

end
end MindFormal.StateExperiment
