import MindFormal.Example.A695LearningValue.MeanContrast
import MindFormal.Run.FrozenMargin
import Mathlib.MeasureTheory.Integral.Prod

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_x_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (i : Fin 4) (t : ℝ) :
    Measurable (fun ω ↦ x (native hn B hB side ω) i t) :=
  frozen_coordinate_measurable (nativeData hn B hB side).toPhysicalNoiseData
    (.inr (.inl i)) t

theorem native_r_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (i : Fin 4) (t : ℝ) :
    Measurable (fun ω ↦ r (native hn B hB side ω) i t) :=
  frozen_coordinate_measurable (nativeData hn B hB side).toPhysicalNoiseData
    (.inr (.inr (.inr (i,())))) t

theorem native_v_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (i : Fin 4) (b : Fin 2) (t : ℝ) :
    Measurable (fun ω ↦ v (native hn B hB side ω) i b t) :=
  frozen_coordinate_measurable (nativeData hn B hB side).toPhysicalNoiseData
    (.inr (.inr (.inl (i,b,())))) t

theorem native_delta_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) (t : ℝ) :
    Measurable (fun ω ↦ delta (native hn B hB false ω) b t) := by
  apply measurable_const.add
  apply Finset.measurable_sum
  intro j _
  exact ((native_x_measurable hn B hB false j t).sub
    ((native_r_measurable hn B hB false j t).const_mul 2)).mul
      (native_v_measurable hn B hB false j b t)

theorem native_contrast_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) (t : ℝ) :
    Measurable (fun ω ↦ contrast (native hn B hB false ω) b t) := by
  exact (((native_r_measurable hn B hB false 0 t).const_mul (drift.η b)).mul
    (native_delta_measurable hn B hB b t)).sub
    (((native_r_measurable hn B hB false 1 t).const_mul (drift.η b)).mul
      (native_delta_measurable hn B hB b t))

def normalizedIntegral {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) (t : ℝ) (ω : Ω) : ℝ :=
  (∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s)/t^2

theorem normalized_measurable {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) (t : ℝ) : Measurable (normalizedIntegral hn B hB b t) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ contrast_continuous (native hn B hB false ω) b)
    (native_contrast_measurable hn B hB b)
  have h1 := hm.stronglyMeasurable.integral_prod_left
    (μ:=volume.restrict (Ioc (0:ℝ) t))
  have h2 := hm.stronglyMeasurable.integral_prod_left
    (μ:=volume.restrict (Ioc t (0:ℝ)))
  exact (h1.sub h2).measurable.div_const _

theorem normalized_bound {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 (horizon : ℝ)) :
    ∀ᵐ ω ∂B.μ, ‖normalizedIntegral hn B hB b t ω‖ ≤
      10000*Real.exp (1+4*(maximum B ω)^2) := by
  filter_upwards [contrast_bound hn hn1 B hB b] with ω hω
  have he := quadratic_integral_bound (contrast (native hn B hB false ω) b) ht.1.le
    ((contrast_continuous _ b).intervalIntegrable _ _)
    (fun s hs ↦ hω s ⟨hs.1,hs.2.trans ht.2⟩)
  change ‖(∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s)/t^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht.1)]
  apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
  nlinarith

theorem normalized_mean_limit {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (b : Fin 2) :
    Tendsto (fun t ↦ ∫ ω, normalizedIntegral hn B hB b t ω ∂B.μ)
      (𝓝[>] (0:ℝ)) (𝓝 (drift.η b/160)) := by
  let : IsProbabilityMeasure B.μ := B.probability
  have hi := (integrable_exponential B (C:=4) (K:=1) (by norm_num)).const_mul 10000
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (horizon : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num [horizon] : (0:ℝ) < horizon)).filter_mono
        nhdsWithin_le_nhds] with t ht htH
    exact ⟨ht,htH.le⟩
  have he := tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ 10000*Real.exp (1+4*(maximum B ω)^2))
    (Eventually.of_forall (fun t ↦ (normalized_measurable hn B hB b t).aestronglyMeasurable))
    (ht.mono (fun _ ht ↦ normalized_bound hn hn1 B hB b ht)) hi
    (Eventually.of_forall (fun ω ↦ contrast_limit hn B hB ω b))
  simpa only [integral_const,probReal_univ,one_smul] using he

theorem native_value_integrable {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (i : Fin 4) (b : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (horizon : ℝ)) :
    Integrable (fun ω ↦ v (native hn B hB side ω) i b t) B.μ := by
  apply ((integrable_exponential B (C:=2) (K:=1) (by norm_num)).const_mul 2).mono'
    (native_v_measurable hn B hB side i b t).aestronglyMeasurable
  filter_upwards [native_envelope hn hn1 B hB side] with ω hω
  rw [Real.norm_eq_abs]
  exact (hω t ht).2.2.1 i b

/-- The actual native value bank has a derived finite fourth moment.
The same random envelope holds throughout the whole short interval. -/
theorem native_value_fourth_integrable {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (i : Fin 4) (b : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (horizon : ℝ)) :
    Integrable (fun ω ↦ |v (native hn B hB side ω) i b t|^4) B.μ := by
  apply ((integrable_exponential B (C:=8) (K:=4) (by norm_num)).const_mul 16).mono'
    ((native_v_measurable hn B hB side i b t).abs.pow_const 4).aestronglyMeasurable
  filter_upwards [native_envelope hn hn1 B hB side] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he := pow_le_pow_left₀ (abs_nonneg _) ((hω t ht).2.2.1 i b) 4
  apply he.trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  ring

end
end MindFormal.A695LearningValue.NativeMean
