import MindFormal.Run.OwnNoiseToolkit.AdaptedFactors
import MindFormal.Tools.OwnNoiseToolkit.ClosedExits
import MindFormal.Tools.OwnNoiseToolkit.StoppedLoss
import MindFormal.Tools.OwnNoiseToolkit.ACParts

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration OwnNoiseToolkit

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} [Fintype J]

/-- Primitive regularity of a finite progressive signed loss. No moment
or deterministic bound on the uncut factor is required. -/
structure ForwardLoss (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0) where
  coefficient : ℝ → Ω → ℝ
  progressive : Progressive ℱ (fun t : ℝ≥0 ↦ coefficient t)
  integrable : ∀ ω, IntervalIntegrable (fun t ↦ coefficient t ω) volume 0 H

namespace ForwardLoss
variable {H : ℝ≥0} (L : ForwardLoss ℱ H)

abbrev factor := lossFactor H L.coefficient
abbrev variation := factorVariation H L.coefficient

def controllers : Fin 4 → ℝ≥0 → Ω → ℝ :=
  ![L.factor, L.variation, fun _ _ ↦ 0, fun _ _ ↦ 0]

theorem controllers_adapted (i : Fin 4) : StronglyAdapted ℱ (L.controllers i) := by
  fin_cases i
  · exact lossFactor_adapted _ _ L.progressive
  · exact factorVariation_adapted _ _ L.progressive L.integrable
  · intro t; exact stronglyMeasurable_const
  · intro t; exact stronglyMeasurable_const

theorem controllers_continuous (i : Fin 4) (ω : Ω) :
    Continuous (fun t ↦ L.controllers i t ω) := by
  fin_cases i
  · exact lossFactor_continuous _ _ L.integrable ω
  · exact factorVariation_continuous _ _ L.integrable ω
  · exact continuous_const
  · exact continuous_const

def exit (R : ℝ≥0) := closedJointExit L.controllers R

theorem exit_stopping (R : ℝ≥0) : IsStoppingTime ℱ (L.exit R) :=
  closedJointExit_stopping L.controllers_adapted L.controllers_continuous R

theorem exit_exhausts (ω : Ω) :
    ∀ᶠ k : ℕ in atTop, (H : WithTop ℝ≥0) < L.exit (k + 2) ω :=
  closedJointExit_exhausts _ ω (fun i ↦ L.controllers_continuous i ω) H

def cutCoefficient (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  cutLoss (fun t ↦ L.coefficient t ω) (stopTime (L.exit R ω) H) s

def cutFactor (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  integratedLossFactor (fun t ↦ L.cutCoefficient R t ω) s

theorem cut_integrable (R : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun s ↦ L.cutCoefficient R s ω) volume 0 H :=
  cutLoss_integrable _ _ (L.integrable ω) _

theorem cutFactor_eq (R : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    L.cutFactor R s ω = stoppedProcess L.factor (L.exit R) s ω := by
  change integratedLossFactor (cutLoss _ _) s = _
  rw [integratedLossFactor_cutLoss]
  change integratedLossFactor _ ((min s (stopTime (L.exit R ω) H) : ℝ≥0) : ℝ) =
    integratedLossFactor _ ((min (stopTime (L.exit R ω) s) H : ℝ≥0) : ℝ)
  congr 2
  apply WithTop.coe_injective
  simp only [WithTop.coe_min, coe_stopTime]
  ac_rfl

theorem cutFactor_predictable (R : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s : ℝ≥0 ↦ L.cutFactor R s) := by
  have hc (ω : Ω) : Continuous (fun t ↦ stoppedProcess L.factor (L.exit R) t ω) :=
    (lossFactor_continuous _ _ L.integrable ω).comp (continuous_untopA_min _)
  have ha := (lossFactor_adapted _ _ L.progressive).stoppedProcess
    (lossFactor_continuous _ _ L.integrable) (L.exit_stopping R)
  have he : (fun s : ℝ≥0 ↦ L.cutFactor R s) = stoppedProcess L.factor (L.exit R) :=
    funext fun s ↦ funext fun ω ↦ L.cutFactor_eq R s ω
  rw [he]
  exact ha.isStronglyPredictable_of_leftContinuous (fun ω _ ↦ (hc ω).continuousWithinAt)

theorem cutFactor_bound (R : ℝ≥0) (hR : 1 ≤ R) (s : ℝ≥0) (ω : Ω) :
    |L.cutFactor R s ω| ≤ R := by
  rw [L.cutFactor_eq]
  change |L.factor (stopTime (L.exit R ω) s) ω| ≤ R
  let r := stopTime (L.exit R ω) s
  by_cases hr : r = 0
  · change |L.factor r ω| ≤ R
    rw [hr]
    change |lossFactor H L.coefficient 0 ω| ≤ R
    rw [lossFactor_zero, abs_one]
    exact_mod_cast hR
  · have ht : (r : WithTop ℝ≥0) ≤ L.exit R ω := by
      rw [coe_stopTime]
      exact min_le_right _ _
    exact closedJointExit_le_controller _ R ω (fun i ↦ L.controllers_continuous i ω)
      (pos_iff_ne_zero.mpr hr) ht 0

def weightedRow (f : J → Lp ℝ 2 (predMeasure ℱ μ H))
    (R : ℝ≥0) (hR : 1 ≤ R) (j : J) : Lp ℝ 2 (predMeasure ℱ μ H) :=
  mulWeightOn H (fun t ↦ L.cutFactor R t) (L.cutFactor_predictable R)
    (fun t _ ω ↦ L.cutFactor_bound R hR t ω) (f j)

theorem weightedRow_parts (hB : BrownianFiltration μ ℱ B)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) (R : ℝ≥0) (hR : 1 ≤ R) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      itoVecCont B H (L.weightedRow f R hR) t ω =
        L.cutFactor R t ω * itoVecCont B H f t ω -
          ∫ s in (0 : ℝ)..(t : ℝ), itoVecCont B H f s.toNNReal ω *
            (L.cutCoefficient R s ω * L.cutFactor R s ω) := by
  have hac (ω : Ω) : AbsolutelyContinuousOnInterval (fun s ↦ L.cutFactor R s ω) 0 H :=
    integratedLossFactor_ac _ _ (L.cut_integrable R ω)
  exact itoVecCont_mulWeightOn_parts_ac_all hB H (L.cutFactor R)
    (fun s ω ↦ L.cutCoefficient R s ω * L.cutFactor R s ω)
    (L.cutFactor_predictable R) (fun t _ ω ↦ L.cutFactor_bound R hR t ω)
    (Eventually.of_forall hac)
    (Eventually.of_forall fun ω ↦
      (L.cut_integrable R ω).mul_continuousOn (hac ω).continuousOn)
    (Eventually.of_forall fun ω ↦ integratedLossFactor_ae_deriv _ _ (L.cut_integrable R ω)) f

theorem weightedRow_remove (hB : BrownianFiltration μ ℱ B)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ H,
      itoVecCont B H (L.weightedRow f (k + 2)
        (by exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega))) t ω =
        integratedLossFactor (fun s ↦ L.coefficient s ω) t * itoVecCont B H f t ω -
          ∫ s in (0 : ℝ)..(t : ℝ), itoVecCont B H f s.toNNReal ω *
            (L.coefficient s ω * integratedLossFactor (fun r ↦ L.coefficient r ω) s) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ L.weightedRow_parts hB f (k + 2)
    (by exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega))] with ω hp
  filter_upwards [L.exit_exhausts ω] with k hk t ht
  have hr : stopTime (L.exit (k + 2) ω) H = H := by
    apply WithTop.coe_injective
    rw [coe_stopTime, min_eq_left hk.le]
  have hw {s : ℝ≥0} (hs : s ≤ H) : L.cutFactor (k + 2) s ω =
      integratedLossFactor (fun r ↦ L.coefficient r ω) s := by
    change integratedLossFactor (cutLoss _ _) s = _
    rw [hr, integratedLossFactor_cutLoss, min_eq_left (show (s : ℝ) ≤ H from hs)]
  have hp' := hp k t ht
  rw [hw ht] at hp'
  refine hp'.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le t.coe_nonneg] at hs
  have hsH : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
  have hl : L.cutCoefficient (k + 2) s ω = L.coefficient s ω := by
    change cutLoss _ _ s = _
    rw [hr]
    exact cutLoss_eq _ _ (hs.2.trans ht)
  rw [hl]
  have hw' := hw hsH
  simpa only [Real.toNNReal_of_nonneg hs.1, NNReal.coe_mk] using
    congrArg (fun z ↦ itoVecCont B H f s.toNNReal ω * (L.coefficient s ω * z)) hw'

/-- Defined from genuine original-row L² Itô integrals, with adapted
bounded forward factors. This definition contains no parts expression. -/
def integral (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ itoVecCont B H (L.weightedRow f (k + 2)
    (by exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega))) t ω)

theorem integral_parts (hB : BrownianFiltration μ ℱ B)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, L.integral (B := B) f t ω =
      integratedLossFactor (fun s ↦ L.coefficient s ω) t * itoVecCont B H f t ω -
        ∫ s in (0 : ℝ)..(t : ℝ), itoVecCont B H f s.toNNReal ω *
          (L.coefficient s ω * integratedLossFactor (fun r ↦ L.coefficient r ω) s) := by
  filter_upwards [L.weightedRow_remove hB f] with ω hr t ht
  exact (tendsto_const_nhds.congr' (hr.mono fun _ hk ↦ (hk t ht).symm)).limUnder_eq

theorem integral_adapted (hB : BrownianFiltration μ ℱ B)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) :
    StronglyAdapted ℱ (L.integral (B := B) f) := by
  intro t
  have hm (k : ℕ) : StronglyMeasurable[ℱ t] (fun ω ↦ itoVecCont B H
      (L.weightedRow f (k + 2) (by exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega))) t ω) :=
    (itoVecCont_spec hB H _).2.2.1 t
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder hm

end ForwardLoss
end
end MindFormal.A617Choice
