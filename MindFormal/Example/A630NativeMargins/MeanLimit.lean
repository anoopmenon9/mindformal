import MindFormal.Example.A630NativeMargins.Envelope
import MindFormal.Example.A630NativeMargins.SampleCorridor
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

def scaledActivity {γ : ℝ} (hγ : 0 < γ) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (negative : Bool) (t ε : ℝ) (ω : Ω) : ℝ :=
  if hε : 0 < ε then mindActivity ((global hγ hε G hG negative ω).state t) 0
  else referenceActivity hγ negative t

theorem scaledActivity_pos {γ ε : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (t : ℝ) (hε : 0 < ε) :
    scaledActivity hγ G hG negative t ε =
      fun ω ↦ mindActivity ((global hγ hε G hG negative ω).state t) 0 := by
  funext ω
  exact dite_eq_left hε

theorem scaled_activity_measurable {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (t ε : ℝ) : Measurable (scaledActivity hγ G hG negative t ε) := by
  classical
  change Measurable (fun ω ↦ if hε : 0 < ε then
    mindActivity ((global hγ hε G hG negative ω).state t) 0
    else referenceActivity hγ negative t)
  by_cases hε : 0 < ε
  · simp_rw [dite_eq_left hε]
    exact activity_measurable hγ hε G hG negative t
  · simp_rw [dite_eq_right hε]
    exact measurable_const

/-- The uniform moment bound is derived from the actual activity floor
comparison and the three Brownian maximum estimates. It implies uniform
integrability for every loading in (0,1]. -/
theorem learning_uniformIntegrable {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    UniformIntegrable (fun ε : Ioc (0 : ℝ) 1 ↦
      scaledActivity hγ G hG negative t ε) 2 G.μ := by
  let := G.probability
  have hm := uniform_envelope_memLp G H
  have hu : UniformIntegrable (fun _ : Ioc (0 : ℝ) 1 ↦ uniformEnvelope G H) 2 G.μ :=
    uniformIntegrable_const (by norm_num) (by norm_num) hm
  have hb (ε : Ioc (0 : ℝ) 1) : ∀ᵐ ω ∂G.μ,
      ‖scaledActivity hγ G hG negative t ε ω‖ₑ ≤ ‖uniformEnvelope G H ω‖ₑ := by
    filter_upwards [uniform_activity_moments hγ G hG negative H] with ω hω
    have hF : 0 ≤ uniformEnvelope G H ω := by
      exact add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg (fun j _ ↦ A617Settling.noiseMaximum_nonneg _ _ _)))
    apply enorm_le_iff_norm_le.mpr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hF]
    simpa only [scaledActivity_pos hγ G hG negative t ε.property.1] using
      hω ε ε.property.1 ε.property.2 t
  refine ⟨hu.1.ae_mono (fun ε ↦
    (scaled_activity_measurable hγ G hG negative t ε).aestronglyMeasurable) hb, ?_⟩
  obtain ⟨C,hC⟩ := hu.2
  exact ⟨C, fun ε ↦ (eLpNorm_mono_enorm_ae
    (scaled_activity_measurable hγ G hG negative t ε).aestronglyMeasurable (hb ε)).trans
      (hC ε)⟩

theorem sample_activity_tendsto {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0)
    (branch : ∀ t ∈ Icc 0 (H : ℝ), 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t))
    (t : HorizonTime (H : ℝ)) :
    ∀ᵐ ω ∂G.μ, Tendsto (fun ε ↦ scaledActivity hγ G hG negative t ε ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (referenceActivity hγ negative t)) := by
  filter_upwards [physicalBrownian_good_ae
    (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData,
    (source_maximum_memLp G H).2] with ω good hb
  let S := sourceMaximum G H ω
  let B := ‖referencePath hγ negative H‖
  let K := referenceConstant hγ negative H B
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hz : Tendsto (fun ε : ℝ ↦ 2*(ε*S)*Real.exp (2*K*H))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, mul_zero, zero_mul] using ((tendsto_const_nhds.mul
      ((tendsto_id.mono_left inf_le_left :
        Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const S)).mul_const
        (Real.exp (2*K*H)))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, hz.eventually (gt_mem_nhds hδ),
    hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε hδb hclose
  have hdist := sample_corridor hγ hε G hG negative H branch (norm_nonneg _)
    (fun s ↦ ContinuousMap.norm_coe_le_norm _ s) ω good hS hb hclose t t.property
  rw [dist_eq_norm]
  rw [scaledActivity_pos hγ G hG negative t hε]
  exact lt_of_le_of_lt ((norm_le_pi_norm
    ((global hγ hε G hG negative ω).state t - (reference hγ negative).state t)
    (.inr (.inl 0))).trans hdist) hδb

/-- The means of the two complete positive-noise learning families
converge to their native noiseless learning continuations. The dominated
convergence hypotheses are consequences of the constructed runs. -/
theorem learning_mean_tendsto {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0)
    (branch : ∀ t ∈ Icc 0 (H : ℝ), 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t))
    (t : HorizonTime (H : ℝ)) :
    Tendsto (fun ε ↦ ∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (referenceActivity hγ negative t)) := by
  let := G.probability
  have hm := uniform_envelope_memLp G H
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂G.μ,
      ‖scaledActivity hγ G hG negative t ε ω‖ ≤ uniformEnvelope G H ω := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono inf_le_left]
      with ε hε hε1
    filter_upwards [uniform_activity_moments hγ G hG negative H] with ω hω
    rw [Real.norm_eq_abs]
    simpa only [scaledActivity_pos hγ G hG negative t hε] using hω ε hε hε1.le t
  have he := tendsto_integral_filter_of_dominated_convergence (uniformEnvelope G H)
    (Eventually.of_forall (fun ε ↦
      (scaled_activity_measurable hγ G hG negative t ε).aestronglyMeasurable))
    hb (hm.integrable (by norm_num)) (sample_activity_tendsto hγ G hG negative H branch t)
  simpa using he

end
end MindFormal.A630NativeMargins.Learning
