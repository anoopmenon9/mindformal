import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Tools.GroupsWorld.LocalizedIto
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option linter.style.longLine false

/-! C² reads of a GIVEN complete interacting continuation. The coordinate
equation is the installed I–III/D4 equation, with the actual input, both
writers and native pulses. Its normal push is retained as Stieltjes FV.
No finiteness condition on the original source type is introduced. -/
namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H)

def windowState (a : A) (t : ℝ≥0) (ω : Ω) :=
  E.observed.path a (min (min t H) (w.time ω)) ω

def windowFV (a : A) (i : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  continuousPatch (driftPath (w.drift a) H) t ω i +
    E.observed.push a (min (min t H) (w.time ω)) ω i

omit [Countable J] in
theorem windowState_continuous (a : A) (ω : Ω) :
    Continuous fun t ↦ windowState E w a t ω :=
  (E.observed.continuous a ω).comp ((continuous_id.min continuous_const).min continuous_const)

omit [Countable J] in
theorem windowState_adapted (a : A) : StronglyAdapted ℱ (windowState E w a) := by
  have hs := (E.observed.adapted a).stoppedProcess (E.observed.continuous a) w.stopping
  intro t
  have hh := (hs (min t H)).mono (ℱ.mono (min_le_left t H))
  convert hh using 1
  funext ω
  dsimp only [windowState, MeasureTheory.stoppedProcess]
  rw [← WithTop.coe_min]
  rfl

omit [Countable J] in
theorem window_drift_continuous (a : A) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ driftPath (w.drift a) H t ω := by
  filter_upwards [ae_integrableOn_section ((w.drift_square a).integrable one_le_two)] with ω hi
  exact continuous_driftPath H hi

omit [Countable J] in
theorem windowFV_adapted
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) (a : A)
    (i : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) :
    StronglyAdapted ℱ (windowFV E w a i) := by
  have hd := continuousPatch_adapted hnull (stronglyAdapted_driftPath
    (w.drift_predictable a) H) (window_drift_continuous E w a)
  have hp := (E.observed.push_adapted a).stoppedProcess (E.observed.push_continuous a) w.stopping
  intro t
  have hp' := (hp (min t H)).mono (ℱ.mono (min_le_left t H))
  have hp'' : StronglyMeasurable[ℱ t] (fun ω ↦
      E.observed.push a (min (min t H) (w.time ω)) ω) := by
    convert hp' using 1
    funext ω
    dsimp only [MeasureTheory.stoppedProcess]
    rw [← WithTop.coe_min]
    rfl
  exact ((continuous_apply i).comp_stronglyMeasurable (hd t)).add
    ((continuous_apply i).comp_stronglyMeasurable hp'')

omit [Countable J] in
theorem windowFV_continuous (a : A)
    (i : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) (ω : Ω) :
    Continuous fun t ↦ windowFV E w a i t ω := by
  change Continuous (fun t ↦ continuousPatch (driftPath (w.drift a) H) t ω i +
    E.observed.push a (min (min t H) (w.time ω)) ω i)
  exact ((continuous_apply i).comp (continuousPatch_continuous (driftPath (w.drift a) H) ω)).add
    (((continuous_apply i).comp (E.observed.push_continuous a ω)).comp
      ((show Continuous (fun t : ℝ≥0 ↦ min (min t H) (w.time ω)) from
        (continuous_id.min continuous_const).min continuous_const)))

omit [Countable J] in
theorem windowFV_variation (a : A)
    (i : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowFV E w a i t ω) (Icc 0 H) := by
  filter_upwards [ae_integrableOn_section ((w.drift_square a).integrable one_le_two),
    continuousPatch_ae (window_drift_continuous E w a), E.normal.lower_monotone,
    E.normal.upper_monotone, E.normal.net] with ω hi hp hl hu hn
  have hpi : IntegrableOn (fun t ↦ w.drift a (t,ω) i) (Ioc 0 H) timeMeasure :=
    (ContinuousLinearMap.proj i : MindState (Fin (M a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integrable_comp hi
  have hd : BoundedVariationOn
      (fun t ↦ continuousPatch (driftPath (w.drift a) H) t ω i) (Icc 0 H) := by
    have he : EqOn (fun t ↦ continuousPatch (driftPath (w.drift a) H) t ω i)
        (timePrimitive H (fun t ↦ w.drift a (t,ω) i)) (Icc 0 H) := by
      intro t _
      change continuousPatch (driftPath (w.drift a) H) t ω i = _
      rw [hp t]
      exact ((ContinuousLinearMap.proj i : MindState (Fin (M a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integral_comp_comm (hi.mono_set (Ioc_subset_Ioc_right (min_le_right t H)))).symm
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact timePrimitive_boundedVariation H _ hpi
  have hb : BoundedVariationOn (fun t ↦
      E.observed.push a (min (min t H) (w.time ω)) ω i) (Icc 0 H) := by
    let v := fun t ↦ min (min t H) (w.time ω)
    have hv : Continuous v := (continuous_id.min continuous_const).min continuous_const
    have hvm : Monotone v := fun s t hst ↦ min_le_min_right _ (min_le_min_right _ hst)
    have hlo := bv_monotone ((hl a i).comp hvm)
      (((continuous_apply i).comp (E.normal.lower_continuous a ω)).comp hv) H
    have hup := bv_monotone ((hu a i).comp hvm)
      (((continuous_apply i).comp (E.normal.upper_continuous a ω)).comp hv) H
    have he : (fun t ↦ E.observed.push a (v t) ω i) =
        fun t ↦ E.normal.lower a (v t) ω i + -E.normal.upper a (v t) ω i := by
      funext t
      exact (congrFun (hn a (v t)) i).trans (sub_eq_add_neg _ _)
    rw [he]
    exact boundedVariationOn_add_real hlo (bv_neg hup)
  exact boundedVariationOn_add_real hd hb

omit [Countable J] in
theorem window_decomposition (a : A) :
    ∀ᵐ ω ∂μ, ∀ t i, windowState E w a t ω i = E.observed.path a 0 ω i +
      windowFV E w a i t ω + rowCont hB H (w.rows a i) t ω := by
  filter_upwards [w.equation, continuousPatch_ae (window_drift_continuous E w a)]
    with ω he hp t i
  have hh := congrFun (he a (min t H) (min_le_right _ _)) i
  dsimp only [windowState, windowFV]
  rw [hp t]
  simp only [Pi.add_apply] at hh
  rw [rowCont_min hB H (w.rows a i) t] at hh
  have hm : driftPath (w.drift a) H (min t H) ω = driftPath (w.drift a) H t ω := by
    simp only [driftPath, min_assoc, min_self]
  rw [hm] at hh
  linarith only [hh]

theorem complete_window_ito
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) (a : A)
    {F : MindState (Fin (M a)) (n a) (V a) (Λ a) → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ≥0) :
    ∃ C : ℝ, ∃ hC : ∀ i t ω, |stateFirst F (stateLocalization (windowState E w a) R t ω) i| ≤ C,
      ∀ᵐ ω ∂μ, F (stateLocalization (windowState E w a) R H ω) -
        F (stateLocalization (windowState E w a) R 0 ω) =
        finiteStieltjes F (fun t ↦ stateLocalization (windowState E w a) R t ω)
          (fun t i ↦ localizedFiniteVariation (windowState E w a) R (windowFV E w a) i t ω) H +
        finiteStochasticTerm hB H hF
          (stateLocalization_predictable (windowState_adapted E w a) (windowState_continuous E w a) R)
          hC (fun i ↦ stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
            (windowState_continuous E w a) R (w.rows a i)) ω +
        (1/2:ℝ) * finiteCovarianceTerm F H
          (fun i ↦ stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
            (windowState_continuous E w a) R (w.rows a i)) (stateLocalization (windowState E w a) R) ω := by
  exact localizedRowIto hB hF H (w.rows a) (E.observed.path a 0) (windowFV E w a)
    (windowState E w a) (windowState_adapted E w a) (windowState_continuous E w a)
    (window_decomposition E w a) (((E.observed.adapted a 0).mono (ℱ.le 0)).measurable)
    (windowFV_adapted E w hnull a) (windowFV_continuous E w a) (windowFV_variation E w a) R

end
end MindFormal.A595Trade
