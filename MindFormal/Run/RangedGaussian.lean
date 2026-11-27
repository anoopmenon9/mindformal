import MindFormal.Run.RangedConvolution
import MindFormal.Run.RangedConstantSupport
set_option linter.style.header false

/-! Gaussian native convolutions in the held-loading corner, at declared ranges. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration

namespace StateMindData
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

theorem globalRow_expWeight_constant {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 ≤ ν)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j) (j : J) :
    mulWeightOn M.horizon (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
      (expWeight_predictable ν M.horizon) (expWeight_bound hν M.horizon)
      (M.globalRow hG hKa c hC j) =
        deterministicLp M.horizon (expWeightLp hν M.horizon (σ j)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  rw [M.globalRow_constant hG hKa c hC σ hσ]
  apply Lp.ext
  filter_upwards [coeFn_mulWeightOn M.horizon
      (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
      (expWeight_predictable ν M.horizon) (expWeight_bound hν M.horizon)
      (constRow M.horizon (σ j)), coeFn_constRow M.horizon (σ j),
    coeFn_deterministicLp (μ := M.μ) (ℱ := M.filtration) M.horizon
      (expWeightLp hν M.horizon (σ j)),
    (time_projection_preserving (μ := M.μ) (ℱ := M.filtration)
      M.horizon).quasiMeasurePreserving.ae (memLp_expWeight hν M.horizon (σ j)).coeFn_toLp]
      with z h1 h2 h3 h4
  exact h1.trans ((congrArg (expWeight ν M.horizon z.1 * ·) h2).trans (h3.trans h4).symm)

/-- **02.20.11 / 10.11.3, held-loading corner:** the actual global convolution is Gaussian
with variance `(Σ σⱼ²)(1-exp(-2νH))/(2ν)`. The reflected state is not claimed Gaussian. -/
theorem globalConvolution_gaussian {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 < ν)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j) :
    HasLaw (M.globalConvolution c ν) (gaussianReal 0
      ((∑ j, (σ j) ^ 2) * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν))).toNNReal) M.μ := by
  have he := M.globalConvolution_eq_integral hG hKa c hC hν.le
  have hr := funext (M.globalRow_expWeight_constant hG hKa c hC hν.le σ hσ)
  rw [hr] at he
  have hg := itoVec_deterministic_hasLaw M.brownian M.horizon
    (fun j ↦ expWeightLp hν.le M.horizon (σ j))
  simp_rw [expWeightLp_norm_sq hν, ← Finset.sum_mul] at hg
  exact hg.congr (he.trans (itoVecCont_terminal M.brownian M.horizon _))

/-- The native held convolution is independent of all information known at the entering
time zero, including an enlarged ground filtration's random entering state. -/
theorem globalConvolution_indep_start {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 ≤ ν)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j)
    {S : Type*} [MeasurableSpace S] {X : Ω → S} (hX : Measurable[M.filtration 0] X) :
    IndepFun X (M.globalConvolution c ν) M.μ := by
  have he := M.globalConvolution_eq_integral hG hKa c hC hν
  have hr := funext (M.globalRow_expWeight_constant hG hKa c hC hν σ hσ)
  rw [hr] at he
  exact (itoVec_deterministic_indep_start M.brownian M.horizon hX
    (fun j ↦ expWeightLp hν M.horizon (σ j))).congr (ae_eq_refl X)
      (he.trans (itoVecCont_terminal M.brownian M.horizon _)).symm

end StateMindData
end
end MindFormal
