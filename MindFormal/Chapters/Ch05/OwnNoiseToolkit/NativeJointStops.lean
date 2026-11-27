import MindFormal.Run.OwnNoiseToolkit.NativeEnergyStops
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRetellingAdaptation
import MindFormal.Run.OwnNoiseToolkit.AdaptedFactors
import MindFormal.Tools.OwnNoiseToolkit.ClosedExits
set_option linter.style.header false

/-! Joint localization of the actual state, correlated energy, F2 factor and
its accumulated variation. Each controller is constructed on the original
full filtration. Bounds are consequences of the stop, not native row caps. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

abbrev nativeDetailLoss (d c : Fin N) (t : ℝ) (ω : Ω) : ℝ :=
  Retelling.detailLoss (E.supportHistory ω) d c t

theorem nativeDetailLoss_progressive (d c : Fin N) :
    Progressive E.ground.filtration (fun t : ℝ≥0 ↦ E.nativeDetailLoss d c t) :=
  constructed_detailLoss_progressive E.own.data.toPhysicalNoiseData d c

theorem nativeDetailLoss_integrable (d c : Fin N) (ω : Ω) :
    IntervalIntegrable (fun t ↦ E.nativeDetailLoss d c t ω) volume 0 E.horizon :=
  Retelling.detailLoss_integrable (E.supportHistory ω) d c E.horizon.coe_nonneg

abbrev nativeDetailFactor (d c : Fin N) : ℝ≥0 → Ω → ℝ :=
  lossFactor E.horizon (E.nativeDetailLoss d c)

abbrev nativeDetailVariation (d c : Fin N) : ℝ≥0 → Ω → ℝ :=
  factorVariation E.horizon (E.nativeDetailLoss d c)

theorem nativeStateNorm_adapted : StronglyAdapted E.ground.filtration
    (fun t ω ↦ ‖(E.supportHistory ω).state t‖) := by
  have hs : IsStronglyProgressive E.ground.filtration
      (fun t ω ↦ (E.supportHistory ω).state t) :=
    constructed_state_progressive E.own.data.toPhysicalNoiseData
  intro t
  exact (hs.stronglyAdapted t).norm

def nativeJointControllers (a : CoordinateIndex (Fin N) n T Λ → ℝ) (d c : Fin N) :
    Fin 4 → ℝ≥0 → Ω → ℝ :=
  ![fun t ω ↦ ‖(E.supportHistory ω).state t‖, E.nativeEnergy a,
    E.nativeDetailFactor d c, E.nativeDetailVariation d c]

theorem nativeJointControllers_adapted (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (i : Fin 4) :
    StronglyAdapted E.ground.filtration (E.nativeJointControllers a d c i) := by
  fin_cases i
  · exact E.nativeStateNorm_adapted
  · exact E.nativeEnergy_adapted a
  · exact lossFactor_adapted _ _ (E.nativeDetailLoss_progressive d c)
  · exact factorVariation_adapted _ _ (E.nativeDetailLoss_progressive d c)
      (E.nativeDetailLoss_integrable d c)

theorem nativeJointControllers_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (i : Fin 4) (ω : Ω) :
    Continuous (fun t ↦ E.nativeJointControllers a d c i t ω) := by
  fin_cases i
  · exact ((E.supportHistory ω).state.continuous.comp NNReal.continuous_coe).norm
  · exact E.nativeEnergy_continuous a ω
  · exact lossFactor_continuous _ _ (E.nativeDetailLoss_integrable d c) ω
  · exact factorVariation_continuous _ _ (E.nativeDetailLoss_integrable d c) ω

def nativeJointExit (a : CoordinateIndex (Fin N) n T Λ → ℝ) (d c : Fin N) (R : ℝ≥0) :
    Ω → WithTop ℝ≥0 := closedJointExit (E.nativeJointControllers a d c) R

theorem nativeJointExit_stopping (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    IsStoppingTime E.ground.filtration (E.nativeJointExit a d c R) :=
  closedJointExit_stopping (E.nativeJointControllers_adapted a d c)
    (E.nativeJointControllers_continuous a d c) R

/-- One joint sequence exhausts every finite horizon on each continuous
native draw, allowing removal of all four local bounds together. -/
theorem nativeJointExit_exhausts (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (ω : Ω) (H : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, (H : WithTop ℝ≥0) < E.nativeJointExit a d c (k+2) ω :=
  closedJointExit_exhausts _ ω (fun i ↦ E.nativeJointControllers_continuous a d c i ω) H

theorem nativeJointExit_energy_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ,
      E.nativeStoppedEnergy a (E.nativeJointExit a d c R) E.horizon ω ≤ R := by
  filter_upwards [E.nativeStoppedEnergy_controller a (E.nativeJointExit a d c R)] with ω hω
  rw [hω, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  let r := stopTime (E.nativeJointExit a d c R ω) E.horizon
  change E.nativeEnergy a r ω ≤ R
  by_cases hr : r = 0
  · rw [hr, E.nativeEnergy_zero]
    exact R.coe_nonneg
  · have ht : (r : WithTop ℝ≥0) ≤ E.nativeJointExit a d c R ω := by
      rw [coe_stopTime]
      exact min_le_right _ _
    have hb := closedJointExit_le_controller _ R ω
      (fun i ↦ E.nativeJointControllers_continuous a d c i ω)
      (pos_iff_ne_zero.mpr hr) ht 1
    exact (le_abs_self _).trans hb

theorem nativeJointExit_expected_energy (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    (∫⁻ ω, E.nativeStoppedEnergy a (E.nativeJointExit a d c R) E.horizon ω ∂E.ground.μ) < ⊤ := by
  have := E.ground.probability
  apply lt_of_le_of_lt (lintegral_mono_ae (E.nativeJointExit_energy_le a d c R))
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.coe_lt_top

/-- The original stopped innovation is the original common-source integral
at the joint energy/state/factor/variation stop. -/
theorem linearNoise_jointExit_integral (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t,
      stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) t ω =
        itoVecCont E.ground.brownian E.horizon
          (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
            (E.nativeJointExit_expected_energy a d c R)) t ω :=
  E.linearNoise_stopped_eq_nativeIntegral a (E.nativeJointExit_stopping a d c R)
    (E.nativeJointExit_expected_energy a d c R)

/-- Positivity is needed only after the path's initial state is inside.
No deterministic bound on the original initial distribution is assumed. -/
theorem nativeJointExit_pos (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 < R) (ω : Ω)
    (hstate : ‖(E.supportHistory ω).state 0‖ < R) :
    0 < E.nativeJointExit a d c R ω := by
  apply closedJointExit_pos _ R ω
    (fun i ↦ E.nativeJointControllers_continuous a d c i ω)
  intro i
  fin_cases i
  · change |‖(E.supportHistory ω).state (0 : ℝ≥0)‖| < R
    simpa only [abs_norm, NNReal.coe_zero] using hstate
  · change |E.nativeEnergy a 0 ω| < R
    rw [E.nativeEnergy_zero, abs_zero]
    exact_mod_cast lt_trans zero_lt_one hR
  · change |E.nativeDetailFactor d c 0 ω| < R
    rw [nativeDetailFactor, lossFactor_zero, abs_one]
    exact_mod_cast hR
  · change |E.nativeDetailVariation d c 0 ω| < R
    rw [nativeDetailVariation, factorVariation_zero, abs_zero]
    exact_mod_cast lt_trans zero_lt_one hR

theorem nativeJointExit_factor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) (ω : Ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ E.nativeJointExit a d c R ω) :
    |E.nativeDetailFactor d c t ω| ≤ R := by
  by_cases ht0 : t = 0
  · simp only [ht0, nativeDetailFactor, lossFactor_zero, abs_one]
    exact_mod_cast hR
  · exact closedJointExit_le_controller _ R ω
      (fun i ↦ E.nativeJointControllers_continuous a d c i ω)
      (pos_iff_ne_zero.mpr ht0) ht 2

abbrev nativeStoppedFactor (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (E.nativeDetailFactor d c) (E.nativeJointExit a d c R)

theorem nativeStoppedFactor_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (ω : Ω) :
    Continuous (fun t ↦ E.nativeStoppedFactor a d c R t ω) :=
  (lossFactor_continuous _ _ (E.nativeDetailLoss_integrable d c) ω).comp
    (continuous_untopA_min _)

theorem nativeStoppedFactor_predictable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) :
    IsStronglyPredictable E.ground.filtration (E.nativeStoppedFactor a d c R) := by
  have ha := (lossFactor_adapted _ _ (E.nativeDetailLoss_progressive d c)).stoppedProcess
    (lossFactor_continuous _ _ (E.nativeDetailLoss_integrable d c))
    (E.nativeJointExit_stopping a d c R)
  exact ha.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (E.nativeStoppedFactor_continuous a d c R ω).continuousWithinAt)

theorem nativeStoppedFactor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) (t : ℝ≥0) (ω : Ω) :
    |E.nativeStoppedFactor a d c R t ω| ≤ R := by
  change |E.nativeDetailFactor d c (stopTime (E.nativeJointExit a d c R ω) t) ω| ≤ R
  apply E.nativeJointExit_factor_le a d c R hR ω
  rw [coe_stopTime]
  exact min_le_right _ _

theorem nativeStoppedFactor_boundedVariation (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (ω : Ω) :
    BoundedVariationOn (fun t ↦ E.nativeStoppedFactor a d c R t ω) univ := by
  have hv := lossFactor_boundedVariation _ _ (E.nativeDetailLoss_integrable d c) ω
  cases hτ : E.nativeJointExit a d c R ω using WithTop.recTopCoe with
  | top =>
    have he : (fun t ↦ E.nativeStoppedFactor a d c R t ω) =
        fun t ↦ E.nativeDetailFactor d c t ω := by
      funext t
      simp only [nativeStoppedFactor, stoppedProcess, hτ, min_top_right]
      rfl
    rw [he]
    exact hv
  | coe r =>
    have he : (fun t ↦ E.nativeStoppedFactor a d c R t ω) =
        fun t ↦ E.nativeDetailFactor d c (min t r) ω := by
      funext t
      change E.nativeDetailFactor d c
        (min (t : WithTop ℝ≥0) (E.nativeJointExit a d c R ω)).untopA ω = _
      rw [hτ, ← WithTop.coe_min]
      rfl
    rw [he]
    apply ne_top_of_le_ne_top hv
    exact eVariationOn.comp_le_of_monotoneOn (fun t ↦ E.nativeDetailFactor d c t ω)
      (fun t : ℝ≥0 ↦ min t r)
      (fun _ _ _ _ h ↦ min_le_min_right _ h) (fun _ _ ↦ mem_univ _)

/-- The levels are removed on one event before all finite-horizon times.
The original unbounded innovation is identified, with no expected-energy
hypothesis on its uncut loading. -/
theorem linearNoise_jointExit_remove (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      E.linearNoise a t ω = itoVecCont E.ground.brownian E.horizon
        (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c (k+2))
          (E.nativeJointExit_expected_energy a d c (k+2))) t ω := by
  have := E.ground.probability
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ E.linearNoise_jointExit_integral a d c (k+2)]
    with ω hω
  filter_upwards [E.nativeJointExit_exhausts a d c ω E.horizon] with k hk t ht
  have hstop : stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c (k+2)) t ω =
      E.linearNoise a t ω := by
    simp only [stoppedProcess, min_eq_left ((WithTop.coe_le_coe.mpr ht).trans hk.le)]
    rfl
  exact hstop.symm.trans (hω k t)

end
end MindFormal.StateExperiment
