import MindFormal.Run.CountableScopeRepair.CompleteEstimates
import MindFormal.Run.OwnNoiseToolkit.AdaptedFactors
import MindFormal.Tools.OwnNoiseToolkit.ClosedExits
import MindFormal.Tools.OwnNoiseToolkit.StoppedLoss
import MindFormal.Tools.OwnNoiseToolkit.ACParts

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ForwardIntegral
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration OwnNoiseToolkit
open GroupsWorld CountableScopeRepair.OriginalWindows
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- An integrable progressive coefficient and actual original equation
windows. No global innovation moment, bound or counterfactual solver is a field. -/
structure Data (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (loading : ℝ≥0 × Ω → J → ℝ) where
  loss : ℝ → Ω → ℝ
  progressive : Progressive ℱ (fun t : ℝ≥0 ↦ loss t)
  integrable : ∀ ω,IntervalIntegrable (fun s ↦ loss s ω) volume 0 H
  window : ℕ → Window hB H X loading
  covers : ∀ᵐ ω ∂μ,∃ k,(window k).time ω=H

namespace Data
variable (D : Data hB H X loading)

def controllers : Fin 4 → ℝ≥0 → Ω → ℝ :=
  ![lossFactor H D.loss,fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ 0]

omit [Fintype J] in
theorem controllers_continuous (i : Fin 4) (ω : Ω) :
    Continuous (fun t ↦ D.controllers i t ω) := by
  fin_cases i
  · exact lossFactor_continuous H D.loss D.integrable ω
  all_goals exact continuous_const

omit [Fintype J] in
theorem controllers_adapted (i : Fin 4) : StronglyAdapted ℱ (D.controllers i) := by
  fin_cases i
  · exact lossFactor_adapted H D.loss D.progressive
  all_goals intro t; exact stronglyMeasurable_const

def exit (R : ℝ≥0) : Ω → WithTop ℝ≥0 := closedJointExit D.controllers R

omit [Fintype J] in
theorem exit_stopping (R : ℝ≥0) : IsStoppingTime ℱ (D.exit R) :=
  closedJointExit_stopping D.controllers_adapted D.controllers_continuous R

def cut (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  cutLoss (fun t ↦ D.loss t ω) (stopTime (D.exit R ω) H) s

def factor (R : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  integratedLossFactor (fun t ↦ D.cut R t ω) s

omit [Fintype J] in
theorem cut_integrable (R : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun t ↦ D.cut R t ω) volume 0 H :=
  cutLoss_integrable H _ (D.integrable ω) _

omit [Fintype J] in
theorem factor_eq (R : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    D.factor R t ω=stoppedProcess (lossFactor H D.loss) (D.exit R) t ω := by
  change integratedLossFactor (cutLoss _ _) t = _
  rw [integratedLossFactor_cutLoss]
  change integratedLossFactor _ ((min t (stopTime (D.exit R ω) H):ℝ≥0):ℝ)=
    integratedLossFactor _ ((min (stopTime (D.exit R ω) t) H:ℝ≥0):ℝ)
  congr 2
  apply WithTop.coe_injective
  simp only [WithTop.coe_min,coe_stopTime]
  ac_rfl

omit [Fintype J] in
theorem factor_continuous (R : ℝ≥0) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ D.factor R t ω) := by
  simp_rw [D.factor_eq]
  exact (lossFactor_continuous H D.loss D.integrable ω).comp (continuous_untopA_min _)

omit [Fintype J] in
theorem factor_predictable (R : ℝ≥0) :
    IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ D.factor R t) := by
  have ha := (lossFactor_adapted H D.loss D.progressive).stoppedProcess
    (lossFactor_continuous H D.loss D.integrable) (D.exit_stopping R)
  have hh := ha.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ ((lossFactor_continuous H D.loss D.integrable ω).comp
      (continuous_untopA_min _)).continuousWithinAt)
  have heq : (fun t : ℝ≥0 ↦ D.factor R t)=
      stoppedProcess (lossFactor H D.loss) (D.exit R) := by
    funext t ω
    exact D.factor_eq R t ω
  rw [heq]
  exact hh

omit [Fintype J] in
theorem factor_bound (R : ℝ≥0) (hR : 1 ≤ R) (t : ℝ≥0) (ω : Ω) :
    |D.factor R t ω| ≤ R := by
  rw [D.factor_eq]
  let r := stopTime (D.exit R ω) t
  change |lossFactor H D.loss r ω| ≤ R
  by_cases hz : r=0
  · rw [hz,lossFactor_zero,abs_one]
    exact_mod_cast hR
  · have hh := closedJointExit_le_controller D.controllers R ω
      (fun i ↦ D.controllers_continuous i ω) (pos_iff_ne_zero.mpr hz)
      (by rw [coe_stopTime]; exact min_le_right _ _) 0
    exact hh

def localWindow (k : ℕ) :=
  (Window.cumulative D.window k).stop (D.exit (k+2)) (D.exit_stopping (k+2))

def weighted (k : ℕ) (j : J) : Lp ℝ 2 (predMeasure ℱ μ H) :=
  mulWeightOn H (fun t ↦ D.factor (k+2) t)
    (D.factor_predictable (k+2))
    (fun t _ ω ↦ D.factor_bound (k+2) (by exact_mod_cast (show 1≤k+2 by omega)) t ω)
    ((D.localWindow k).row j)

theorem local_parts (k : ℕ) :
    ∀ᵐ ω ∂μ,∀ t ≤ H,itoVecCont B H (D.weighted k) t ω=
      D.factor (k+2) t ω*
        X (stopTime (D.exit (k+2) ω) (min t ((Window.cumulative D.window k).time ω))) ω-
      ∫ s in (0:ℝ)..(t:ℝ),
        X (stopTime (D.exit (k+2) ω)
          (min s.toNNReal ((Window.cumulative D.window k).time ω))) ω*
            (D.cut (k+2) s ω*D.factor (k+2) s ω) := by
  have hp := itoVecCont_mulWeightOn_parts_ac_all hB H
    (D.factor (k+2)) (fun s ω ↦ D.cut (k+2) s ω*D.factor (k+2) s ω)
    (D.factor_predictable (k+2))
    (fun t _ ω ↦ D.factor_bound (k+2) (by exact_mod_cast (show 1≤k+2 by omega)) t ω)
    (Eventually.of_forall fun ω ↦ integratedLossFactor_ac H _ (D.cut_integrable _ ω))
    (Eventually.of_forall fun ω ↦ (D.cut_integrable _ ω).mul_continuousOn
      (integratedLossFactor_ac H _ (D.cut_integrable _ ω)).continuousOn)
    (Eventually.of_forall fun ω ↦ integratedLossFactor_ae_deriv H _ (D.cut_integrable _ ω))
    (D.localWindow k).row
  filter_upwards [hp,(D.localWindow k).path_native,
    rowCont_finite hB H (D.localWindow k).row] with ω hp hn hv t ht
  change ∀ t ≤ H,itoVecCont B H (D.weighted k) t ω=_ at hp
  rw [hp t ht,← hv t,hn t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le t.coe_nonneg] at hs
  rw [← hv s.toNNReal,hn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht))]
  rfl

theorem remove : ∀ᵐ ω ∂μ,∀ᶠ k : ℕ in atTop,∀ t ≤ H,
    itoVecCont B H (D.weighted k) t ω=
      integratedLossFactor (fun s ↦ D.loss s ω) t*X t ω-
        ∫ s in (0:ℝ)..(t:ℝ),X s.toNNReal ω*
          (D.loss s ω*integratedLossFactor (fun r ↦ D.loss r ω) s) := by
  filter_upwards [Window.cumulative_exhausts D.window D.covers,
    ae_all_iff.mpr D.local_parts] with ω ⟨K,hK⟩ hp
  filter_upwards [closedJointExit_exhausts D.controllers ω
    (fun i ↦ D.controllers_continuous i ω) H,eventually_ge_atTop K] with k hk hKk t ht
  have hs : stopTime (D.exit (k+2) ω) H=H := by
    apply WithTop.coe_injective
    rw [coe_stopTime]
    change min (H : WithTop ℝ≥0) (closedJointExit D.controllers (k+2) ω)=H
    exact min_eq_left hk.le
  have hM (s : ℝ≥0) (h : s ≤ H) : stopTime (D.exit (k+2) ω) s=s :=
    stopTime_of_le ((WithTop.coe_le_coe.mpr h).trans hk.le)
  have hw (s : ℝ≥0) (h : s ≤ H) : D.factor (k+2) s ω=
      integratedLossFactor (fun r ↦ D.loss r ω) s := by
    change integratedLossFactor (cutLoss _ _) s=_
    rw [hs,integratedLossFactor_cutLoss,min_eq_left (show (s:ℝ)≤H from h)]
  rw [hp k t ht,hK k hKk,min_eq_left ht,hM t ht,hw t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hst
  dsimp only
  rw [uIcc_of_le t.coe_nonneg] at hst
  have h : s.toNNReal≤H := Real.toNNReal_le_iff_le_coe.mpr (hst.2.trans ht)
  rw [min_eq_left h,hM _ h]
  have hc : D.cut (k+2) s ω=D.loss s ω := by
    change cutLoss _ _ s=_
    rw [hs]
    exact cutLoss_eq _ _ (hst.2.trans ht)
  rw [hc]
  have hw' := hw s.toNNReal h
  simpa only [Real.toNNReal_of_nonneg hst.1,NNReal.coe_mk] using
    congrArg (fun z ↦ X s.toNNReal ω*(D.loss s ω*z)) hw'

/-- The forward integral is a limit of original predictable L² integrals;
it is not defined by its later integration-by-parts identity. -/
def integral (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun k ↦ itoVecCont B H (D.weighted k) t ω)

theorem integral_parts : ∀ᵐ ω ∂μ,∀ t ≤ H,D.integral t ω=
    integratedLossFactor (fun s ↦ D.loss s ω) t*X t ω-
      ∫ s in (0:ℝ)..(t:ℝ),X s.toNNReal ω*
        (D.loss s ω*integratedLossFactor (fun r ↦ D.loss r ω) s) := by
  filter_upwards [D.remove] with ω hr t ht
  exact (tendsto_const_nhds.congr' (hr.mono fun _ hk ↦ (hk t ht).symm)).limUnder_eq

theorem integral_adapted : StronglyAdapted ℱ D.integral := by
  intro t
  have hm (k : ℕ) : StronglyMeasurable[ℱ t]
      (fun ω ↦ itoVecCont B H (D.weighted k) t ω) :=
    (itoVecCont_spec hB H (D.weighted k)).2.2.1 t
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder hm

end Data
end
end MindFormal.A641Awareness.ForwardIntegral
