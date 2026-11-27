import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic
set_option linter.style.header false

/-! ST10 from a fresh positive excitation event. The damping itself may
depend on the whole entering state and the same innovations as that event. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def contraction (p h : ℝ) : ℝ := 1 - p * (1 - Real.exp (-2 * h))

theorem contraction_mem {p h : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) (hh : 0 < h) :
    contraction p h ∈ Ico (0 : ℝ) 1 := by
  have he0 := Real.exp_pos (-2 * h)
  have he1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold contraction
  rcases hp with ⟨hp0, hp1⟩
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hp1 (by linarith : 0 ≤ 1 - Real.exp (-2 * h))]
  · nlinarith [mul_pos hp0 (sub_pos.mpr he1)]

/-- A nonnegative damping dose which is at least h on a fresh event E
has the required conditional exponential contraction. Only E, rather than
the endogenous dose, is independent of the past. In applications the event
and its positive mass are derived from the original Brownian source. -/
theorem conditional_exponential_bound (past future : MeasurableSpace Ω)
    (hpast : past ≤ mΩ) (hfuture : future ≤ mΩ)
    (hind : Indep future past μ) (E : Set Ω) (hE : MeasurableSet[future] E)
    (D : Ω → ℝ) (hDm : @Measurable Ω ℝ mΩ inferInstance D) {h : ℝ}
    (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω) (hDE : ∀ᵐ ω ∂μ, ω ∈ E → h ≤ D ω) :
    μ[fun ω ↦ Real.exp (-2 * D ω) | past] ≤ᵐ[μ]
      fun _ ↦ contraction (μ.real E) h := by
  let I : Ω → ℝ := E.indicator (fun _ ↦ 1)
  let k := 1 - Real.exp (-2 * h)
  have hEa : @MeasurableSet Ω mΩ E := hfuture _ hE
  have hImf : StronglyMeasurable[future] I := stronglyMeasurable_const.indicator hE
  have hIi : Integrable I μ := (integrable_const (1 : ℝ)).indicator hEa
  have hIk : Integrable (fun ω ↦ k * I ω) μ := hIi.const_mul k
  have hmajor : Integrable (fun ω ↦ 1 - k * I ω) μ := (integrable_const (1 : ℝ)).sub hIk
  have hmexp : @Measurable Ω ℝ mΩ inferInstance (fun ω ↦ Real.exp (-2 * D ω)) :=
    Real.continuous_exp.measurable.comp (hDm.const_mul (-2))
  have hDi : Integrable (fun ω ↦ Real.exp (-2 * D ω)) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' hmexp.aestronglyMeasurable
    filter_upwards [hD0] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hpoint : (fun ω ↦ Real.exp (-2 * D ω)) ≤ᵐ[μ] fun ω ↦ 1 - k * I ω := by
    filter_upwards [hD0, hDE] with ω h0 hEω
    by_cases he : ω ∈ E
    · have hd := hEω he
      have hh' := Real.exp_le_exp.mpr (show -2 * D ω ≤ -2 * h by linarith)
      simpa only [I, indicator_of_mem he, mul_one, k, sub_sub_cancel] using hh'
    · simpa only [I, indicator_of_notMem he, mul_zero, sub_zero] using
        Real.exp_le_one_iff.mpr (show -2 * D ω ≤ 0 by linarith)
  have hmono := condExp_mono (m := past) hDi hmajor hpoint
  have hI := condExp_indep_eq hfuture hpast hImf hind
  have hlin := condExp_sub (integrable_const (1 : ℝ)) hIk past
  have hscale := condExp_smul (μ := μ) k I past
  change μ[fun ω ↦ k * I ω | past] =ᵐ[μ] fun ω ↦ k * μ[I | past] ω at hscale
  have hInt : (∫ ω, I ω ∂μ) = μ.real E := by
    rw [show I = E.indicator (fun _ ↦ (1 : ℝ)) from rfl, integral_indicator hEa]
    simp
  filter_upwards [hmono, hI, hlin, hscale] with ω hm hIω hlinω hscaleω
  change μ[fun ω ↦ 1 - k * I ω | past] ω =
    μ[fun _ ↦ (1 : ℝ) | past] ω - μ[fun ω ↦ k * I ω | past] ω at hlinω
  rw [condExp_const hpast (1 : ℝ), hscaleω, hIω, hInt] at hlinω
  rw [hlinω] at hm
  simpa only [smul_eq_mul, contraction, k, mul_comm] using hm

end
end MindFormal.A617Settling
