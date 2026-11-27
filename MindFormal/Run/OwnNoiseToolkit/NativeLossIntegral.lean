import MindFormal.Run.OwnNoiseToolkit.NativeEnergyStops
import MindFormal.Run.OwnNoiseToolkit.NativeAdaptation
import MindFormal.Run.OwnNoiseToolkit.AdaptedFactors
import MindFormal.Tools.OwnNoiseToolkit.ClosedExits
import MindFormal.Tools.OwnNoiseToolkit.StoppedLoss
import MindFormal.Tools.OwnNoiseToolkit.ACParts
set_option linter.style.header false

/-! A progressive, pathwise integrable signed loss on the original native
experiment. State, original correlated energy, forward factor and its
variation share one constructed stop. No uncut loading moment is assumed. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A loss coefficient with its derived information and local regularity.
There is no sign, deterministic bound, or expected-integrability field. -/
structure NativeLoss (E : StateExperiment Ω N n T Λ J) where
  coefficient : ℝ → Ω → ℝ
  progressive : Progressive E.ground.filtration (fun t : ℝ≥0 ↦ coefficient t)
  integrable : ∀ ω, IntervalIntegrable (fun t ↦ coefficient t ω) volume 0 E.horizon

namespace NativeLoss
variable {E : StateExperiment Ω N n T Λ J} (L : NativeLoss E)

abbrev factor : ℝ≥0 → Ω → ℝ := lossFactor E.horizon L.coefficient
abbrev variation : ℝ≥0 → Ω → ℝ := factorVariation E.horizon L.coefficient

def nativeJointControllers (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    Fin 4 → ℝ≥0 → Ω → ℝ :=
  ![fun t ω ↦ ‖(E.supportHistory ω).state t‖, E.nativeEnergy a,
    L.factor, L.variation]

theorem nativeJointControllers_adapted (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (i : Fin 4) :
    StronglyAdapted E.ground.filtration (L.nativeJointControllers a i) := by
  fin_cases i
  · intro t
    have hs : IsStronglyProgressive E.ground.filtration
        (fun t ω ↦ (E.supportHistory ω).state t) :=
      constructed_state_progressive E.own.data.toPhysicalNoiseData
    exact (hs.stronglyAdapted t).norm
  · exact E.nativeEnergy_adapted a
  · exact lossFactor_adapted _ _ (L.progressive)
  · exact factorVariation_adapted _ _ (L.progressive)
      (L.integrable)

theorem nativeJointControllers_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (i : Fin 4) (ω : Ω) :
    Continuous (fun t ↦ L.nativeJointControllers a i t ω) := by
  fin_cases i
  · exact ((E.supportHistory ω).state.continuous.comp NNReal.continuous_coe).norm
  · exact E.nativeEnergy_continuous a ω
  · exact lossFactor_continuous _ _ (L.integrable) ω
  · exact factorVariation_continuous _ _ (L.integrable) ω

def nativeJointExit (a : CoordinateIndex (Fin N) n T Λ → ℝ) (R : ℝ≥0) :
    Ω → WithTop ℝ≥0 := closedJointExit (L.nativeJointControllers a) R

theorem nativeJointExit_stopping (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    IsStoppingTime E.ground.filtration (L.nativeJointExit a R) :=
  closedJointExit_stopping (L.nativeJointControllers_adapted a)
    (L.nativeJointControllers_continuous a) R

/-- One joint sequence exhausts every finite horizon on each continuous
native draw, allowing removal of all four local bounds together. -/
theorem nativeJointExit_exhausts (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ω : Ω) (H : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, (H : WithTop ℝ≥0) < L.nativeJointExit a (k+2) ω :=
  closedJointExit_exhausts _ ω (fun i ↦ L.nativeJointControllers_continuous a i ω) H

theorem nativeJointExit_energy_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ,
      E.nativeStoppedEnergy a (L.nativeJointExit a R) E.horizon ω ≤ R := by
  filter_upwards [E.nativeStoppedEnergy_controller a (L.nativeJointExit a R)] with ω hω
  rw [hω, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  let r := stopTime (L.nativeJointExit a R ω) E.horizon
  change E.nativeEnergy a r ω ≤ R
  by_cases hr : r = 0
  · rw [hr, E.nativeEnergy_zero]
    exact R.coe_nonneg
  · have ht : (r : WithTop ℝ≥0) ≤ L.nativeJointExit a R ω := by
      rw [coe_stopTime]
      exact min_le_right _ _
    have hb := closedJointExit_le_controller _ R ω
      (fun i ↦ L.nativeJointControllers_continuous a i ω)
      (pos_iff_ne_zero.mpr hr) ht 1
    exact (le_abs_self _).trans hb

theorem nativeJointExit_expected_energy (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    (∫⁻ ω, E.nativeStoppedEnergy a (L.nativeJointExit a R) E.horizon ω ∂E.ground.μ) < ⊤ := by
  have := E.ground.probability
  apply lt_of_le_of_lt (lintegral_mono_ae (L.nativeJointExit_energy_le a R))
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.coe_lt_top

/-- The original stopped innovation is the original common-source integral
at the joint energy/state/factor/variation stop. -/
theorem linearNoise_jointExit_integral (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t,
      stoppedProcess (E.linearNoise a) (L.nativeJointExit a R) t ω =
        itoVecCont E.ground.brownian E.horizon
          (E.stoppedNativeRow a (L.nativeJointExit_stopping a R)
            (L.nativeJointExit_expected_energy a R)) t ω :=
  E.linearNoise_stopped_eq_nativeIntegral a (L.nativeJointExit_stopping a R)
    (L.nativeJointExit_expected_energy a R)

theorem nativeJointExit_factor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (hR : 1 ≤ R) (ω : Ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ L.nativeJointExit a R ω) :
    |L.factor t ω| ≤ R := by
  by_cases ht0 : t = 0
  · simp only [ht0, factor, lossFactor_zero, abs_one]
    exact_mod_cast hR
  · exact closedJointExit_le_controller _ R ω
      (fun i ↦ L.nativeJointControllers_continuous a i ω)
      (pos_iff_ne_zero.mpr ht0) ht 2

abbrev nativeStoppedFactor (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (L.factor) (L.nativeJointExit a R)

theorem nativeStoppedFactor_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (ω : Ω) :
    Continuous (fun t ↦ L.nativeStoppedFactor a R t ω) :=
  (lossFactor_continuous _ _ (L.integrable) ω).comp
    (continuous_untopA_min _)

theorem nativeStoppedFactor_predictable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    IsStronglyPredictable E.ground.filtration (L.nativeStoppedFactor a R) := by
  have ha := (lossFactor_adapted _ _ (L.progressive)).stoppedProcess
    (lossFactor_continuous _ _ (L.integrable))
    (L.nativeJointExit_stopping a R)
  exact ha.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (L.nativeStoppedFactor_continuous a R ω).continuousWithinAt)

theorem nativeStoppedFactor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (hR : 1 ≤ R) (t : ℝ≥0) (ω : Ω) :
    |L.nativeStoppedFactor a R t ω| ≤ R := by
  change |L.factor (stopTime (L.nativeJointExit a R ω) t) ω| ≤ R
  apply L.nativeJointExit_factor_le a R hR ω
  rw [coe_stopTime]
  exact min_le_right _ _


def nativeCutLoss (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  cutLoss (fun t ↦ L.coefficient t ω)
    (stopTime (L.nativeJointExit a R ω) E.horizon) s

def nativeCutFactor (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  integratedLossFactor (fun t ↦ L.nativeCutLoss a R t ω) s

theorem nativeCutLoss_integrable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun t ↦ L.nativeCutLoss a R t ω) volume 0 E.horizon :=
  cutLoss_integrable _ _ (L.integrable ω) _

/-- The forward factor of the cut loss is exactly the original stopped
factor, including after the working horizon. -/
theorem nativeCutFactor_eq (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    L.nativeCutFactor a R s ω = L.nativeStoppedFactor a R s ω := by
  change integratedLossFactor
    (cutLoss (fun t ↦ L.coefficient t ω)
      (stopTime (L.nativeJointExit a R ω) E.horizon)) s = _
  rw [integratedLossFactor_cutLoss]
  change integratedLossFactor _ ((min s
      (stopTime (L.nativeJointExit a R ω) E.horizon) : ℝ≥0) : ℝ) =
    integratedLossFactor _ ((min
      (stopTime (L.nativeJointExit a R ω) s) E.horizon : ℝ≥0) : ℝ)
  congr 2
  apply WithTop.coe_injective
  simp only [WithTop.coe_min, coe_stopTime]
  ac_rfl

theorem nativeCutFactor_predictable (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) :
    IsStronglyPredictable E.ground.filtration
      (fun t : ℝ≥0 ↦ L.nativeCutFactor a R t) := by
  rw [show (fun t : ℝ≥0 ↦ L.nativeCutFactor a R t) =
    L.nativeStoppedFactor a R from
      funext fun t ↦ funext fun ω ↦ L.nativeCutFactor_eq a R t ω]
  exact L.nativeStoppedFactor_predictable a R

theorem nativeCutFactor_le (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (hR : 1 ≤ R) (t : ℝ≥0) (ω : Ω) :
    |L.nativeCutFactor a R t ω| ≤ R := by
  rw [L.nativeCutFactor_eq]
  exact L.nativeStoppedFactor_le a R hR t ω

def nativeAllWeightedRow (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (hR : 1 ≤ R) (j : J) :
    Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  mulWeightOn E.horizon (fun t ↦ L.nativeCutFactor a R t)
    (L.nativeCutFactor_predictable a R)
    (fun t _ ω ↦ L.nativeCutFactor_le a R hR t ω)
    (E.stoppedNativeRow a (L.nativeJointExit_stopping a R)
      (L.nativeJointExit_expected_energy a R) j)

/-- Absolute-continuity parts at every time on one event. The actual cut
loss supplies the a.e. derivative; no derivative is taken through the stop. -/
theorem nativeAllWeightedRow_parts (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (R : ℝ≥0) (hR : 1 ≤ R) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (L.nativeAllWeightedRow a R hR) t ω =
      L.nativeCutFactor a R t ω *
        stoppedProcess (E.linearNoise a) (L.nativeJointExit a R) t ω -
        ∫ s in (0 : ℝ)..(t : ℝ),
          stoppedProcess (E.linearNoise a) (L.nativeJointExit a R) s.toNNReal ω *
            (L.nativeCutLoss a R s ω * L.nativeCutFactor a R s ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hac (ω : Ω) : AbsolutelyContinuousOnInterval
      (fun s ↦ L.nativeCutFactor a R s ω) 0 E.horizon :=
    integratedLossFactor_ac _ _ (L.nativeCutLoss_integrable a R ω)
  have hp := itoVecCont_mulWeightOn_parts_ac_all hB E.horizon
    (L.nativeCutFactor a R)
    (fun s ω ↦ L.nativeCutLoss a R s ω * L.nativeCutFactor a R s ω)
    (L.nativeCutFactor_predictable a R)
    (fun t _ ω ↦ L.nativeCutFactor_le a R hR t ω)
    (Eventually.of_forall hac)
    (Eventually.of_forall fun ω ↦
      (L.nativeCutLoss_integrable a R ω).mul_continuousOn (hac ω).continuousOn)
    (Eventually.of_forall fun ω ↦
      integratedLossFactor_ae_deriv _ _ (L.nativeCutLoss_integrable a R ω))
    (E.stoppedNativeRow a (L.nativeJointExit_stopping a R)
      (L.nativeJointExit_expected_energy a R))
  filter_upwards [hp, L.linearNoise_jointExit_integral a R] with ω hpω hn t ht
  have h := hpω t ht
  change itoVecCont E.ground.brownian E.horizon
    (L.nativeAllWeightedRow a R hR) t ω = _ at h
  simp_rw [← hn] at h
  exact h

/-- All joint levels disappear uniformly over the working horizon on one
probability-one event. The original unbounded row and original integrable
loss remain in the resulting formula. -/
theorem nativeAllWeightedRow_remove (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (L.nativeAllWeightedRow a (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
      integratedLossFactor (fun s ↦ L.coefficient s ω) t *
        E.linearNoise a t ω -
        ∫ s in (0 : ℝ)..(t : ℝ), E.linearNoise a s.toNNReal ω *
          (L.coefficient s ω *
            integratedLossFactor (fun r ↦ L.coefficient r ω) s) := by
  have := E.ground.probability
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    L.nativeAllWeightedRow_parts a (k+2)
      (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))] with ω hp
  filter_upwards [L.nativeJointExit_exhausts a ω E.horizon] with k hk t ht
  have hr : stopTime (L.nativeJointExit a (k+2) ω) E.horizon = E.horizon := by
    apply WithTop.coe_injective
    rw [coe_stopTime, min_eq_left hk.le]
  have hM {s : ℝ≥0} (hs : s ≤ E.horizon) :
      stoppedProcess (E.linearNoise a) (L.nativeJointExit a (k+2)) s ω =
        E.linearNoise a s ω := by
    simp only [stoppedProcess, min_eq_left ((WithTop.coe_le_coe.mpr hs).trans hk.le)]
    rfl
  have hw {s : ℝ≥0} (hs : s ≤ E.horizon) :
      L.nativeCutFactor a (k+2) s ω =
        integratedLossFactor (fun r ↦ L.coefficient r ω) s := by
    change integratedLossFactor (cutLoss _ _) s = _
    rw [hr, integratedLossFactor_cutLoss,
      min_eq_left (show (s : ℝ) ≤ E.horizon from hs)]
  have h := hp k t ht
  rw [hM ht, hw ht] at h
  have hI : (∫ s in (0 : ℝ)..(t : ℝ),
      stoppedProcess (E.linearNoise a) (L.nativeJointExit a (k+2)) s.toNNReal ω *
        (L.nativeCutLoss a (k+2) s ω * L.nativeCutFactor a (k+2) s ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), E.linearNoise a s.toNNReal ω *
        (L.coefficient s ω *
          integratedLossFactor (fun r ↦ L.coefficient r ω) s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsH : s.toNNReal ≤ E.horizon :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
    rw [hM hsH]
    have hl : L.nativeCutLoss a (k+2) s ω = L.coefficient s ω := by
      change cutLoss _ _ s = _
      rw [hr]
      exact cutLoss_eq _ _ (hs.2.trans ht)
    rw [hl]
    have hw' := hw hsH
    simpa only [Real.toNNReal_of_nonneg hs.1, NNReal.coe_mk] using
      congrArg (fun z ↦ E.linearNoise a s.toNNReal ω *
        (L.coefficient s ω * z)) hw'
  exact h.trans (congrArg (fun z : ℝ ↦
    integratedLossFactor (fun s ↦ L.coefficient s ω) t *
      E.linearNoise a t ω - z) hI)

/-- The forward integral is constructed from the original localized L²
integrals. Its definition contains no integration-by-parts expression. -/
def integral (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  letI := E.ground.probability
  exact limUnder atTop (fun k : ℕ ↦ itoVecCont E.ground.brownian E.horizon
    (L.nativeAllWeightedRow a (k+2)
      (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω)

/-- A single full-measure event identifies the original forward integral
at every time of the finite run. The loss can have either sign. -/
theorem integral_parts (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      L.integral a t ω =
        integratedLossFactor (fun s ↦ L.coefficient s ω) t * E.linearNoise a t ω -
          ∫ s in (0 : ℝ)..(t : ℝ), E.linearNoise a s.toNNReal ω *
            (L.coefficient s ω * integratedLossFactor (fun r ↦ L.coefficient r ω) s) := by
  have := E.ground.probability
  filter_upwards [L.nativeAllWeightedRow_remove a] with ω hr t ht
  have he := hr.mono fun _ hk ↦ (hk t ht).symm
  exact (tendsto_const_nhds.congr' he).limUnder_eq

/-- One sufficiently large joint level works for all times at once. -/
theorem integral_localized (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (L.nativeAllWeightedRow a (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
        L.integral a t ω := by
  have := E.ground.probability
  filter_upwards [L.nativeAllWeightedRow_remove a, L.integral_parts a] with ω hr hp
  exact hr.mono fun _ hk t ht ↦ (hk t ht).trans (hp t ht).symm

theorem integral_adapted (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    StronglyAdapted E.ground.filtration (L.integral a) := by
  have := E.ground.probability
  intro t
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hm (k : ℕ) : StronglyMeasurable[E.ground.filtration t]
      (fun ω ↦ itoVecCont E.ground.brownian E.horizon
        (L.nativeAllWeightedRow a (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω) :=
    (itoVecCont_spec hB E.horizon
      (L.nativeAllWeightedRow a (k+2)
        (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega)))).2.2.1 t
  let : MeasurableSpace Ω := E.ground.filtration t
  exact StronglyMeasurable.limUnder hm

theorem integral_min (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    L.integral a (min t E.horizon) ω = L.integral a t ω := by
  simp only [integral, itoVecCont_min]

theorem integral_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, Continuous (fun t ↦ L.integral a t ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  filter_upwards [L.integral_localized a,
    ae_all_iff.mpr fun k : ℕ ↦
      (itoVecCont_spec hB E.horizon
        (L.nativeAllWeightedRow a (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega)))).1] with ω hl hc
  obtain ⟨k, hk⟩ := hl.exists
  have he : (fun t ↦ L.integral a t ω) = fun t ↦
      itoVecCont E.ground.brownian E.horizon
        (L.nativeAllWeightedRow a (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω := by
    funext t
    exact (L.integral_min a t ω).symm.trans
      ((hk (min t E.horizon) (min_le_right _ _)).symm.trans
        (itoVecCont_min E.horizon _ t ω))
  rw [he]
  exact hc k

end NativeLoss
end
end MindFormal.StateExperiment
