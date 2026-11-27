import MindFormal.Chapters.Ch12.LeadConfidence.Control
import MindFormal.Chapters.Ch12.LeadConfidence.NativeStatistics
import MindFormal.Example.LeadConfidence.ControlFamily
import MindFormal.Tools.ScalarExit.SourceScale
import MindFormal.Tools.ScalarExit.NumericEffects
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Judgment
open scoped NNReal BigOperators
section
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
  (hG : CompletedEquationGround G) (R : ℝ≥0) {r : ℚ} (hr : 0<r)
local notation "E" => controlExperiment G hG R hr

/-- The source-compatible cue/key counterexample uses the very same native
moving experiment and a positive completed bin. Both constant external keys
are admissible and absent from its input rule. They yield different actual
accuracies with exactly the same reports; representative sampling of this
completed population is not calibrated. -/
theorem moving_control_noncalibration (hR : (300:ℝ≥0) ≤ R) (hr4 : (r:ℝ)<1/4)
    (closeW : (r:ℝ)^2+300*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (closeV : 300*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (exclude : 219*(r:ℝ)<2/5) (allowance : 217*(r:ℝ) ≤ 1/1000)
    (rep : Bool → Set Ω) (hrepm : ∀ b, MeasurableSet (rep b))
    (rep_mass : ∀ b, 1-(1/10000-208*300*(r:ℝ)^2) ≤ G.μ.real (rep b))
    (slot : Bool → Ω → ℕ) (ell : Bool → Fin 6 → ℝ) (band : Bool → Set (Fin 6))
    (delay : Bool → ℝ) (slot_measurable : ∀ b, Measurable (slot b))
    (range : ∀ b k, k ∈ band b → ell b k ∈ Icc (1/2:ℝ) 1)
    (report : ∀ b ω, ω ∈ rep b → ∀ t w,
      (((((E) b).supportHistory ω).native 300 false).search 0).event=some (t,w) →
      w ∈ ({0,1}:Set (Fin 6)) →
      ∃ tr k, ((E) b).supportRecord R false (slot b ω) ω=(tr,Sum.inl k) ∧ k ∈ band b ∧
        t ≤ tr ∧ tr ≤ t+delay b ∧
        |ell b k-ScalarExit.sourceScale (|mindActivity ((((E) b).supportHistory ω).state t) 0-
          mindActivity ((((E) b).supportHistory ω).state t) 1|)| ≤ 1/1000) :
    let D := fun b ↦ feeCompleted ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (slot b) (band b) (delay b) ∩ (feeRating ((E) b) R (slot b) (ell b)) ⁻¹' Ioo (7/10) (8/10)
    let C := fun b ↦ {ω | (feeAnswerRecord ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 0}
    let Q := feeRating ((E) true) R (slot true) (ell true)
    let A := fun k ↦ G.μ.real (D true ∩ {ω | (feeAnswerRecord ((E) true) R
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl k})/G.μ.real (D true)
    0<G.μ.real (D true) ∧ A 0≠A 1 ∧
      ¬ ((G.μ[|D true])[ (C true).indicator (fun _ ↦ (1:ℝ)) |
        MeasurableSpace.comap Q inferInstance] =ᵐ[G.μ[|D true]] Q) := by
  let := G.probability
  have result := moving_control_intervals G hG R hr hR hr4 closeW closeV exclude allowance
    rep hrepm rep_mass slot ell band delay slot_measurable range report
  let D := feeCompleted ((E) true) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    (slot true) (band true) (delay true) ∩ (feeRating ((E) true) R (slot true) (ell true)) ⁻¹' Ioo (7/10) (8/10)
  let C := {ω | (feeAnswerRecord ((E) true) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 0}
  let Q := feeRating ((E) true) R (slot true) (ell true)
  have hDm : MeasurableSet D :=
    (completed_measurable ((E) true) R _ _ _ measurable_const measurable_const measurable_const
      (slot true) (slot_measurable true) (band true) (delay true)).inter
      ((rating_measurable ((E) true) R (slot true) (slot_measurable true) (ell true)) measurableSet_Ioo)
  have hCm : MeasurableSet C := measurableSet_eq_fun
    (answer_record_measurable ((E) true) R _ _ _ measurable_const measurable_const measurable_const).snd measurable_const
  have hQm : Measurable Q := rating_measurable ((E) true) R (slot true) (slot_measurable true) (ell true)
  have hQi : Integrable Q G.μ := rating_integrable ((E) true) R (slot true) (slot_measurable true) (ell true)
  have hD : 0<G.μ.real D := result.1 true
  have hQlo : (7/10:ℝ) ≤ (∫ ω in D,Q ω ∂G.μ)/G.μ.real D := by
    apply (le_div_iff₀ hD).mpr
    have hh := setIntegral_mono_on (integrable_const (7/10:ℝ)) hQi.integrableOn hDm
      (fun ω (hω : ω ∈ D) ↦ hω.2.1.le)
    simpa only [setIntegral_const,smul_eq_mul,mul_comm] using hh
  have hgap : (∫ ω in D,Q ω ∂G.μ)/G.μ.real D-G.μ.real (D ∩ C)/G.μ.real D ∈
      Icc (17570/10^5:ℝ) (19471/10^5) := result.2.2.1
  have hA : 1/2<G.μ.real (D ∩ C)/G.μ.real D := by linarith [hgap.2]
  have hswap := native_key_exchange ((E) true) R 0 1 (by decide) (slot true)
    (slot_measurable true) (ell true) (band true) (delay true) (Ioo (7/10) (8/10)) measurableSet_Ioo hD
  refine ⟨hD,?_,?_⟩
  · intro he
    let A1 := G.μ.real (D ∩ {ω | (feeAnswerRecord ((E) true) R (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 1})/G.μ.real D
    change G.μ.real (D ∩ C)/G.μ.real D=A1 at he
    change G.μ.real (D ∩ C)/G.μ.real D+A1=1 at hswap
    linarith
  · intro hc
    have hDne : G.μ D≠0 := by intro hh; simp [Measure.real,hh] at hD
    have hp := cond_isProbabilityMeasure hDne
    have hQic : Integrable Q G.μ[|D] := by
      rw [ProbabilityTheory.cond]
      exact hQi.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hDne)
    have hb := (completed_calibration G.μ D hDne Q hQm hQic C hCm).mp hc univ MeasurableSet.univ (by simp)
    have hmean := completed_residual_mean G.μ D C hCm Q hQi.integrableOn
    have hcmean : (∫ ω,Q ω-C.indicator (fun _ ↦ (1:ℝ)) ω ∂G.μ[|D])=0 := by
      rw [integral_sub hQic ((integrable_const _).indicator hCm),integral_indicator hCm,setIntegral_const]
      simpa using hb
    rw [hmean] at hcmean
    linarith [hgap.1]

end
end
end MindFormal.LeadConfidence
