import MindFormal.Example.Coholding.SourceOutcome
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: all source conclusions refer to one pair of constructed native
own-noise histories. The almost-sure own-integral representation is retained
on the very same measurable event as the strict comparisons. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] Classical.propDecidable

def OriginalOwnRun (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : Prop :=
  let E := experiment joint e he G hG
  ∃ k : ℕ, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
    E.supportHistory ω = (E.level k).toNoise.data.toPhysicalNoiseData.globalData ω ∧
      (E.level k).OnOwnNoise ω E.horizon

theorem actual_target_identification (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (shortHorizon : ℝ)) :
    ((experiment joint e he G hG).supportHistory ω).target 0 t = actualTarget joint e he G hG ω t := by
  let X := (experiment joint e he G hG).supportHistory ω
  have hi := actual_input joint e he G hG ω hω t t.property.1
  have hq : X.pulse t = sourceFocus :=
    ((native_focus_window joint e he G hG ω).2.2 t t.property).trans source_focus_eq.symm
  have hh := explicit_drift joint epsilon epsilon_positive epsilon_admissible e sourceFocus
    (X.state t) (X.realPath t).property (.inr (.inl 0))
  have heq : X.data = (mind joint epsilon epsilon_positive epsilon_admissible e).drift := rfl
  have hd : assembledDrift X.data (X.input t) (X.pulse t) (X.state t) (.inr (.inl 0)) =
      explicitDrift joint epsilon sourceFocus (X.state t) (.inr (.inl 0)) := by
    rw [hi,hq,heq]
    exact hh
  have hν : X.data.activity.ν = 1 := by
    rw [heq]
    norm_num [mind,RationalMind.toInstance,EquationInstance.drift,data]
  change X.data.activity.ν*(X.target 0 t-mindActivity (X.state t) 0) = _ at hd
  rw [hν,one_mul] at hd
  change X.target 0 t = sourceTarget joint epsilon (X.state t)
  rw [source_target_as_drift]
  linarith

/-- All fields are conclusions constructed below, not a preparation
or probability premise. x, W, v, D4 and the complete native records belong
to the same two admitted source minds, with positive loading in all 15 rows. -/
structure Realization (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  source_start : ∀ joint,
    ((experiment joint e he G hG).supportHistory ω).state 0 = (start joint epsilon).val
  original_own_run : ∀ joint, OriginalOwnRun joint e he G hG ω
  complete_state_error : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
    ‖((experiment joint e he G hG).supportHistory ω).state t-
      (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap
  original_innovations : ∀ joint, ∀ t : ℝ≥0, t ≤ shortHorizon → ∀ c,
    |((experiment joint e he G hG).supportHistory ω).driver t c| < noiseAllowance
  received_input : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
    ((experiment joint e he G hG).supportHistory ω).input t = sourceInput joint epsilon
  actual_target : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
    ((experiment joint e he G hG).supportHistory ω).target 0 t = actualTarget joint e he G hG ω t
  positive_targets : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
    (epsilon : ℝ)/8 < ((experiment joint e he G hG).supportHistory ω).target 0 t
  first_focus : ∀ joint,
    ((((experiment joint e he G hG).supportHistory ω).native shortHorizon true).search 0).event = some (0,0)
  focus_release : ∀ joint,
    (((experiment joint e he G hG).supportHistory ω).native shortHorizon true).release 1 = 1
  no_further_focus : ∀ joint, ∀ m : ℕ, 0 < m →
    ((((experiment joint e he G hG).supportHistory ω).native shortHorizon true).search m).event = none
  actual_pulse : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
    ((experiment joint e he G hG).supportHistory ω).pulse t = heldMode (some 0)
  no_actions : ∀ joint, ∀ m : ℕ,
    ((((experiment joint e he G hG).supportHistory ω).native shortHorizon false).search m).event = none
  awareness_and_Y : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ), ∀ i : Fin 3,
    joint = true ∨ i = 0 →
      1/20 < actualActivity joint e he G hG ω t i ∧
      1/20 < (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores true
        (((experiment joint e he G hG).supportHistory ω).realPath t) i
  early_cost : actualActivity true e he G hG ω earlyTime 0 < actualActivity false e he G hG ω earlyTime 0
  late_gain : actualActivity false e he G hG ω lateTime 0 < actualActivity true e he G hG ω lateTime 0
  late_activity_coefficient :
    |(actualActivity true e he G hG ω lateTime 0-actualActivity false e he G hG ω lateTime 0)-
      198*(epsilon : ℝ)^2/505| ≤ 2*errorCap
  initial_target_coefficient :
    |actualTarget true e he G hG ω 0-actualTarget false e he G hG ω 0+(epsilon : ℝ)/101| ≤
      1000001*(epsilon : ℝ)^2
  initial_target_rate_coefficient :
    |initialTargetRate true epsilon-initialTargetRate false epsilon-199/202000| ≤ 1000000*(epsilon : ℝ)
  late_target_coefficient :
    |actualTarget true e he G hG ω lateTime-actualTarget false e he G hG ω lateTime-
        (149/5050)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2
  initial_target_cost : actualTarget true e he G hG ω 0 < actualTarget false e he G hG ω 0
  cross_target_gain : actualTarget false e he G hG ω crossTime < actualTarget true e he G hG ω crossTime
  late_target_gain : actualTarget false e he G hG ω lateTime < actualTarget true e he G hG ω lateTime
  cross_link_cutoff :
    let ell := mindRelation (((experiment true e he G hG).supportHistory ω).state crossTime) 0 1
    let chi := fullCutoff epsilon (((experiment true e he G hG).supportHistory ω).state crossTime)
      (((experiment false e he G hG).supportHistory ω).state crossTime)
    |ell-(3/40)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2 ∧
      |chi-(103/4000)*(epsilon : ℝ)| ≤ 100000001*(epsilon : ℝ)^2 ∧ 0 < chi ∧ chi < ell

/-- Source 05.25's positive-noise existence family. P: any completed
ground with the source's 15 independent Brownian innovations; E: confidence
0<zeta<1. The entire two-arm preparation, epsilon, positive amplitudes,
reference, full drift errors and native outcomes are constructed. There is
no acquired-bank, target sign, Taylor certificate or probability hypothesis. -/
theorem source_realization {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, Realization (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω := by
  have : IsProbabilityMeasure G.μ := G.probability
  let e := noiseSize ζ
  have he : 0 < e := noise_size_positive hζ hζ1
  obtain ⟨good,hm,hp,hgood⟩ := paired_reference_event hζ hζ1 G hG
  have hown : ∀ᵐ ω ∂G.μ, ∀ joint, OriginalOwnRun joint e he G hG ω :=
    ae_all_iff.mpr fun joint ↦ (experiment joint e he G hG).own_run
  let bad := toMeasurable G.μ {ω | ¬ ∀ joint, OriginalOwnRun joint e he G hG ω}
  have hbadm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbad0 : G.μ.real bad = 0 := by
    rw [measureReal_def,show G.μ bad = 0 from (by
      rw [measure_toMeasurable]
      exact ae_iff.mp hown),ENNReal.toReal_zero]
  refine ⟨good\bad,hm.diff hbadm,?_,?_⟩
  · rw [measureReal_sdiff_null hbad0]
    exact hp
  · intro ω hω
    have ho : ∀ joint, OriginalOwnRun joint e he G hG ω := by
      by_contra hn
      exact hω.2 (subset_toMeasurable G.μ _ hn)
    have hc := fun joint ↦ (hgood ω hω.1 joint).2.1
    have ht := actual_target_coefficients e he G hG ω hc
    have hx := actual_activity_reversal e he G hG ω hc
    refine {
      source_start := fun joint ↦ physicalGlobal_state_zero ((experiment joint e he G hG).supportHistory ω)
      original_own_run := ho
      complete_state_error := hc
      original_innovations := fun joint ↦ (hgood ω hω.1 joint).2.2
      received_input := fun joint t ↦ actual_input joint e he G hG ω (hgood ω hω.1 joint).1 t t.property.1
      actual_target := fun joint t ↦ actual_target_identification joint e he G hG ω (hgood ω hω.1 joint).1 t
      positive_targets := ?_
      first_focus := fun joint ↦ native_initial_focus joint e he G hG ω
      focus_release := fun joint ↦ (native_focus_window joint e he G hG ω).1
      no_further_focus := fun joint ↦ (native_focus_window joint e he G hG ω).2.1
      actual_pulse := fun joint t ↦ (native_focus_window joint e he G hG ω).2.2 t t.property
      no_actions := fun joint ↦ native_no_actions joint e he G hG ω (hc joint)
      awareness_and_Y := fun joint t i hi ↦ actual_awareness_and_Y joint e he G hG ω (hc joint) t i hi
      early_cost := hx.1
      late_gain := hx.2.1
      late_activity_coefficient := hx.2.2
      initial_target_coefficient := ht.1
      initial_target_rate_coefficient := initial_target_rate_bound (by norm_num [epsilon])
      late_target_coefficient := ht.2.1
      initial_target_cost := ht.2.2.1
      cross_target_gain := ht.2.2.2.1
      late_target_gain := ht.2.2.2.2
      cross_link_cutoff := actual_cutoff_crossing e he G hG ω hc }
    intro joint t
    rw [actual_target_identification joint e he G hG ω (hgood ω hω.1 joint).1 t]
    exact actual_targets_positive joint e he G hG ω (hc joint) t

end
end MindFormal.CoholdingSource
