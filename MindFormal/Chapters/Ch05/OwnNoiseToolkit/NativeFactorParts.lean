import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeJointStops
import MindFormal.Tools.OwnNoiseToolkit.ACParts
import MindFormal.Tools.OwnNoiseToolkit.FVLocality
set_option linter.style.header false

/-! Finite-variation parts for the actual F2 factor and the original
correlated innovation, after their joint native localization. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

def nativeWeightedRow (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) (j : J) :
    Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  mulWeight E.horizon (E.nativeStoppedFactor a d c R)
    (E.nativeStoppedFactor_predictable a d c R) (E.nativeStoppedFactor_le a d c R hR)
    (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
      (E.nativeJointExit_expected_energy a d c R) j)

/-- This identity is about the original stopped innovation on the original
full filtration. Only the stopped factor has a deterministic bound. Its
finite variation is derived from the native integrable loss. -/
theorem nativeWeightedRow_parts (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) (R : ℝ≥0) (hR : 1 ≤ R) :
    haveI := E.ground.probability
    itoVecCont E.ground.brownian E.horizon (E.nativeWeightedRow a d c R hR) E.horizon =ᵐ[E.ground.μ]
      fun ω ↦ E.nativeStoppedFactor a d c R E.horizon ω *
        stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) E.horizon ω -
        StieltjesParts.localIntegral E.horizon (fun t ↦ E.nativeStoppedFactor a d c R t ω)
          (fun t ↦ stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) t ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hp := itoVecCont_mulWeight_parts hB E.horizon
    (E.nativeStoppedFactor a d c R) (E.nativeStoppedFactor_predictable a d c R)
    (E.nativeStoppedFactor_le a d c R hR)
    (Eventually.of_forall fun ω ↦ (E.nativeStoppedFactor_continuous a d c R ω).continuousOn)
    (Eventually.of_forall fun ω ↦
      (E.nativeStoppedFactor_boundedVariation a d c R ω).mono (subset_univ _))
    (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
      (E.nativeJointExit_expected_energy a d c R))
  filter_upwards [hp, E.linearNoise_jointExit_integral a d c R] with ω hpω hid
  have he : (fun t ↦ itoVecCont E.ground.brownian E.horizon
      (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
        (E.nativeJointExit_expected_energy a d c R)) t ω) =
      fun t ↦ stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c R) t ω :=
    funext fun t ↦ (hid t).symm
  rw [show itoVecCont E.ground.brownian E.horizon
      (E.stoppedNativeRow a (E.nativeJointExit_stopping a d c R)
        (E.nativeJointExit_expected_energy a d c R)) E.horizon ω = _ from (hid _).symm,
    he] at hpω
  exact hpω

/-- At the working horizon the jointly localized genuine integrals
stabilize to the original factor's by-parts expression. No terminal factor
is pulled outside an expectation. -/
theorem nativeWeightedRow_remove (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (d c : Fin N) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeWeightedRow a d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) E.horizon ω =
      integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω) E.horizon *
        E.linearNoise a E.horizon ω -
        ∫ s in (0 : ℝ)..(E.horizon : ℝ), E.linearNoise a s.toNNReal ω *
          (E.nativeDetailLoss d c s ω *
            integratedLossFactor (fun r ↦ E.nativeDetailLoss d c r ω) s) := by
  have := E.ground.probability
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    E.nativeWeightedRow_parts a d c (k+2)
      (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega)), E.ownDriver.continuous]
      with ω hp hpath
  filter_upwards [E.nativeJointExit_exhausts a d c ω E.horizon] with k hk
  have hM {t : ℝ≥0} (ht : t ≤ E.horizon) :
      stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c (k+2)) t ω =
        E.linearNoise a t ω := by
    simp only [stoppedProcess, min_eq_left ((WithTop.coe_le_coe.mpr ht).trans hk.le)]
    rfl
  have hw {t : ℝ≥0} (ht : t ≤ E.horizon) :
      E.nativeStoppedFactor a d c (k+2) t ω =
        integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω) t := by
    simp only [nativeStoppedFactor, stoppedProcess,
      min_eq_left ((WithTop.coe_le_coe.mpr ht).trans hk.le)]
    change integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω)
      (min (t : ℝ) E.horizon) = _
    rw [min_eq_left (show (t : ℝ) ≤ E.horizon from ht)]
  have he := hp k
  rw [hw le_rfl, hM le_rfl] at he
  have hI : StieltjesParts.localIntegral E.horizon
      (fun t ↦ E.nativeStoppedFactor a d c (k+2) t ω)
      (fun t ↦ stoppedProcess (E.linearNoise a) (E.nativeJointExit a d c (k+2)) t ω) =
      StieltjesParts.localIntegral E.horizon
        (fun t ↦ integratedLossFactor (fun s ↦ E.nativeDetailLoss d c s ω) t)
        (fun t ↦ E.linearNoise a t ω) := by
    rw [StieltjesParts.localIntegral_congr E.horizon _ (fun t ht ↦ hw ht.2)]
    exact StieltjesParts.localIntegral_congr_right _ _ (fun t ht ↦ hM ht.2)
  rw [hI] at he
  have hc : Continuous (fun t ↦ E.linearNoise a t ω) := by
    unfold linearNoise
    exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      ((continuous_apply c).comp hpath)
  rw [(accumulatedLoss_factor E.horizon _ (E.nativeDetailLoss_integrable d c ω)
    _ hc.continuousOn).2.2] at he
  exact he

end
end MindFormal.StateExperiment
