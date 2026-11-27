import MindFormal.Example.Coholding.SourceNative
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: strict early and late activity signs on the constructed pair,
with the complete-state residual and both noise bills already paid. This
module does not assert the separate target/cutoff asymptotic calculations. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def earlyTime : HorizonTime (shortHorizon : ℝ) :=
  ⟨epsilon,by rw [short_horizon_value]; norm_num [epsilon]⟩

def lateTime : HorizonTime (shortHorizon : ℝ) :=
  ⟨shortHorizon,⟨shortHorizon.coe_nonneg,le_rfl⟩⟩

theorem early_time_value : (earlyTime : ℝ) = (epsilon : ℝ) := rfl
theorem late_time_value : (lateTime : ℝ) = 40*(epsilon : ℝ) := rfl

def actualActivity (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (i : Fin 3) : ℝ :=
  mindActivity (((experiment joint e he G hG).supportHistory ω).state t) i

theorem paired_activity_error (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    |(actualActivity true e he G hG ω t 0-actualActivity false e he G hG ω t 0)-
      (-((epsilon : ℝ)*t)/101+199*(t : ℝ)^2/404000)| ≤ 2*errorCap := by
  have hj : |actualActivity true e he G hG ω t 0-mindActivity (approximate true epsilon t) 0| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,actualActivity,
      ContinuousMap.coe_mk] using
      (norm_le_pi_norm _ (.inr (.inl 0))).trans (hclose true t)
  have hs : |actualActivity false e he G hG ω t 0-mindActivity (approximate false epsilon t) 0| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,actualActivity,
      ContinuousMap.coe_mk] using
      (norm_le_pi_norm _ (.inr (.inl 0))).trans (hclose false t)
  have hd := item_difference (epsilon : ℝ) (t : ℝ)
  rcases abs_le.mp hj with ⟨hj0,hj1⟩
  rcases abs_le.mp hs with ⟨hs0,hs1⟩
  apply abs_le.mpr
  constructor <;> linarith

theorem actual_activity_reversal (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) :
    actualActivity true e he G hG ω earlyTime 0 < actualActivity false e he G hG ω earlyTime 0 ∧
    actualActivity false e he G hG ω lateTime 0 < actualActivity true e he G hG ω lateTime 0 ∧
    |(actualActivity true e he G hG ω lateTime 0-actualActivity false e he G hG ω lateTime 0)-
      198*(epsilon : ℝ)^2/505| ≤ 2*errorCap := by
  have hearly := paired_activity_error e he G hG ω hclose earlyTime
  have hlate := paired_activity_error e he G hG ω hclose lateTime
  rw [early_time_value] at hearly
  rw [late_time_value] at hlate
  have hid : -((epsilon : ℝ)*(40*(epsilon : ℝ)))/101+
      199*(40*(epsilon : ℝ))^2/404000 = 198*(epsilon : ℝ)^2/505 := by ring
  rw [hid] at hlate
  have heMargin : -((epsilon : ℝ)*(epsilon : ℝ))/101+199*(epsilon : ℝ)^2/404000+2*errorCap < 0 := by
    norm_num [errorCap,epsilon]
  have hlMargin : 2*errorCap < 198*(epsilon : ℝ)^2/505 := by norm_num [errorCap,epsilon]
  rw [early_time_value,late_time_value]
  exact ⟨by linarith [(abs_le.mp hearly).2],by linarith [(abs_le.mp hlate).1],hlate⟩

/-- The native noisy reversal is obtained from a single measurable event
of mass at least 1-zeta. All guards, both complete own-noise runs and the
15+15 innovation rows are supplied by proofs, rather than by this theorem's
hypotheses. The separate printed target/cutoff jet remains a further task. -/
theorem noisy_activity_reversal {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (actualActivity true (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω earlyTime 0 <
          actualActivity false (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω earlyTime 0) ∧
        (actualActivity false (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω lateTime 0 <
          actualActivity true (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω lateTime 0) ∧
        (∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ), ∀ i : Fin 3,
          joint = true ∨ i = 0 →
            1/20 < actualActivity joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω t i) ∧
        ∀ joint, ∀ m : ℕ,
          ((((experiment joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG).supportHistory ω).native
            shortHorizon false).search m).event = none := by
  obtain ⟨good,hm,hp,hgood⟩ := paired_reference_event hζ hζ1 G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  have hc := fun joint ↦ (hgood ω hω joint).2.1
  have hr := actual_activity_reversal (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω hc
  refine ⟨hr.1,hr.2.1,?_,?_⟩
  · intro joint t i hi
    exact (actual_awareness_and_Y joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω
      (hc joint) t i hi).1
  · intro joint
    exact native_no_actions joint (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω (hc joint)

end
end MindFormal.CoholdingSource
