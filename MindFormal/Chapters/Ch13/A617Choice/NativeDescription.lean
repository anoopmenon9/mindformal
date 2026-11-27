import MindFormal.Example.A617Choice.Catalogue
import MindFormal.Example.A617Choice.Residuals
import MindFormal.Example.A617Choice.Alternatives
import MindFormal.Chapters.Ch13.A617Choice.Prospect
import MindFormal.Chapters.Ch13.A617Choice.Memory
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory ProbabilityTheory DescriptionFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The nonlinear coefficient is read on the actual initial native state,
with its calibrated likelihood, not on a separately supplied answer path. -/
theorem calibrated_native {χ p e s : ℝ} (hχ : 0 < χ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hs : 0 < s) (convex : Bool)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) :
    let P := parameters 3 (by omega) he hs
    let X := calibrated hχ hp.1
    let u : Fin 3 → ℝ := fun _ ↦ 1
    let hu : 0 ≤ u := fun _ ↦ by norm_num
    let E := experiment P convex false X u hu G hG
    Continuing P convex false X u hu G hG 0 0 ∧
    ∀ ω, mindActivity ((E.supportHistory ω).state 0) 2 / χ = p ∧
      (if convex then
        DescriptionFamily.presence convex (mindTrace ((E.supportHistory ω).state 0) 2) /
          DescriptionFamily.presence convex (fun _ ↦ χ) < p
      else p < DescriptionFamily.presence convex (mindTrace ((E.supportHistory ω).state 0) 2) /
          DescriptionFamily.presence convex (fun _ ↦ χ)) := by
  dsimp only
  refine ⟨continuing _ _ _ _ _ _ G hG _ _
    (calibrated_winner e s he hs hχ hp convex true)
    (calibrated_winner e s he hs hχ hp convex false), ?_⟩
  intro ω
  rw [own_start]
  refine ⟨(calibrated_likelihood hχ hp.1).1, ?_⟩
  rw [(calibrated_likelihood hχ hp.1).2]
  cases convex
  · exact (opposite_distortions hχ hp).2.2.1
  · exact (opposite_distortions hχ hp).2.2.2

/-- 16.21.6: both exact DW1.8 distortions at calibrated likelihood,
full C1/C2 admission, actual native gates, unequal writers, nonconstant
gain, positive original loadings, focus and causal returned input. DW1.9
constructs arbitrary positive finite support fields with received inputs
and proves their high-probability positive continuation windows. Learned
codes are permitted; no arbitrary semantic acquisition is asserted. -/
@[clause "16.21" 6]
theorem result_16_21_6_L621 :
    Proven (@opposite_distortions) ∧ Proven (@calibrated_native) ∧
      Proven (@source_embedding) :=
  ⟨@opposite_distortions, @calibrated_native, @source_embedding⟩

/-- 16.21.7: the complete code/value/context residual, exact retained
trace and presence error, and explicit admitted same-activity states with
different initial traces, stakes and valued contexts. Every member has
computed initial focus/action maxima and an original noisy continuation;
no stationary or current-probability identification is inserted. -/
@[clause "16.21" 7]
theorem result_16_21_7_L621 :
    Proven (@ChoiceCurvature.full_residual) ∧ Proven (@result_16_21_4_L621) ∧
      Proven (@trace_value_context_counterexamples) ∧
      Proven (@residual_continuing) ∧ Proven (@source_embedding) :=
  ⟨@ChoiceCurvature.full_residual, @result_16_21_4_L621,
    @trace_value_context_counterexamples, @residual_continuing, @source_embedding⟩

theorem activity_native_counter {e s : ℝ} (he : 0 < e) (hs : 0 < s) (convex : Bool)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) :
    let P := parameters 3 (by omega) he hs
    let u : Fin 3 → ℝ := fun _ ↦ 1
    let hu : 0 ≤ u := fun _ ↦ by norm_num
    let E := experiment P convex true activityCounter u hu G hG
    Continuing P convex true activityCounter u hu G hG 0 0 ∧
    ∀ ω,
      DescriptionFamily.presence convex (mindTrace ((E.supportHistory ω).state 0) 0) *
          mindValue ((E.supportHistory ω).state 0) 0 0 () <
        DescriptionFamily.presence convex (mindTrace ((E.supportHistory ω).state 0) 1) *
          mindValue ((E.supportHistory ω).state 0) 1 0 () := by
  dsimp only
  refine ⟨continuing _ _ _ _ _ _ G hG _ _
    (activity_counter_winner e s he hs convex true)
    (activity_counter_winner e s he hs convex false), ?_⟩
  intro ω
  rw [own_start]
  exact activity_counter_forecast convex

/-- 16.21.8: the larger appetitive forecast contribution is at option
one, while the actual native first act is option zero under the admitted
activity-only O. Both clocks, all rivals and the continuing DW1.9 features
are retained. The strict forecast inequality persists on a positive
window with arbitrarily high probability by the constructed continuation. -/
@[clause "16.21" 8]
theorem result_16_21_8_L621 : Proven (@activity_native_counter) := @activity_native_counter

/-- 16.22.9: arbitrary simultaneously feasible finite target catalogues,
including zero targets, are realized by complete positive supports and an
actual DW1.9 mind. The displayed three-point catalogue is nonmonotone,
nonaffine and has two changes of distortion sign. Thus neither that shape
nor the affine family's signs are imposed by I--V. -/
@[clause "16.22" 9]
theorem result_16_22_9_L621 :
    Proven (@finite_catalogue) ∧ Proven (@catalogue_native) ∧
      Proven catalogue_shape_counterexample :=
  ⟨@finite_catalogue, @catalogue_native, catalogue_shape_counterexample⟩

/-- A loaded but below-cutoff alternative has zero actual initial target,
yet its nonzero original activity innovation prevents a constant path.
The finite-variation contribution includes the physical floor regulator. -/
theorem weak_alternative_native {s : ℝ} (hs : 0 < s) (convex : Bool)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G)
    {H : ℝ≥0} (hH : 0 < H) (hH1 : H ≤ 1) :
    let P := parameters 3 (by omega) (show (0 : ℝ) < 1 / 1000 by norm_num) hs
    let hu : 0 ≤ weakInput := fun i ↦ (weak_input_positive i).le
    let E := experiment P convex true activityCounter weakInput hu G hG
    Continuing P convex true activityCounter weakInput hu G hG 0 0 ∧
    (∀ᵐ ω ∂G.μ, (E.supportHistory ω).target 2 0 = 0 ∧
      ∀ c : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ≥0) H,
        mindActivity ((E.supportHistory ω).state t) 2 = c) := by
  dsimp only
  have hz := weak_alternative_target hs convex G hG
  refine ⟨hz.2, ?_⟩
  filter_upwards [hz.1, activity_not_constant
    (parameters 3 (by omega) (show (0 : ℝ) < 1 / 1000 by norm_num) hs)
    convex true activityCounter weakInput (fun i ↦ (weak_input_positive i).le) G hG 2 hH hH1]
      with ω ht hn
  exact ⟨ht, hn⟩

/-- 16.23.5: a positive entered alternative continues at certainty;
uncertainty need not recruit it above cutoff; even a zero target cannot
erase the original nonzero innovation's activity quadratic variation.
Both native gates, positive primary input, unequal writers, nonconstant
gain and strict-past returns remain on the admitted examples. -/
@[clause "16.23" 5]
theorem result_16_23_5_L621 :
    Proven (@positive_alternative_continues) ∧ Proven (@weak_alternative_native) ∧
      Proven (@native_activity_variation) :=
  ⟨@positive_alternative_continues, @weak_alternative_native, @native_activity_variation⟩

end
end MindFormal.A617Choice
