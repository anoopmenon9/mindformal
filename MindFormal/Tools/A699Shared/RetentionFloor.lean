import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- A finite positive exponential mixture with no mass at zero tends to
zero. No moment or density assumption on the mixing law is imposed. -/
theorem mixture_without_zero_tendsto (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ]
    (hρ : ρ {0} = 0) :
    Tendsto (fun d : ℝ≥0 ↦ ∫ r : ℝ≥0, Real.exp (-((d : ℝ) * r)) ∂ρ) atTop (𝓝 0) := by
  have hne : ∀ᵐ r ∂ρ, r ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using hρ
  have hd : Tendsto (fun d : ℝ≥0 ↦ (d : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (l := atTop)
    (F := fun d : ℝ≥0 ↦ fun r : ℝ≥0 ↦ Real.exp (-((d : ℝ) * r)))
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun d ↦ by fun_prop)
    (.of_forall fun d ↦ .of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg d.coe_nonneg r.coe_nonneg)))
    (integrable_const 1) (hne.mono fun r hr ↦ ?_)
  · simpa only [integral_zero] using h
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hd.atTop_mul_const (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)))

/-- A fixed positive lower bound excludes every retention curve tending
to zero, hence both a decaying exponential and a finite positive mixture
with no zero-rate mass. These are properties of the actual scalar read. -/
theorem positive_floor_exclusions (P : ℝ≥0 → ℝ) {p : ℝ} (hp : 0 < p)
    (hP : ∀ d, p ≤ P d) :
    (¬ Tendsto P atTop (𝓝 0)) ∧
    (∀ c lam : ℝ, 0 < lam → ¬ ∀ d : ℝ≥0, P d = c * Real.exp (-(lam * d))) ∧
    (∀ ρ : Measure ℝ≥0, IsFiniteMeasure ρ → ρ {0} = 0 →
      ¬ ∀ d : ℝ≥0, P d = ∫ r : ℝ≥0, Real.exp (-((d : ℝ) * r)) ∂ρ) := by
  have hn : ¬ Tendsto P atTop (𝓝 0) := fun h ↦
    (not_le_of_gt hp) (ge_of_tendsto h (.of_forall hP))
  refine ⟨hn, ?_, ?_⟩
  · intro c lam hlam he
    apply hn
    have hd : Tendsto (fun d : ℝ≥0 ↦ (d : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hd.const_mul_atTop hlam)).const_mul c
    simpa only [Function.comp_apply, ← he, mul_zero] using hh
  · intro ρ hfin hρ he
    let : IsFiniteMeasure ρ := hfin
    exact hn (by simpa only [← he] using mixture_without_zero_tendsto ρ hρ)

end
end MindFormal.A699Shared
