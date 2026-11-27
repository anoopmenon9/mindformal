import MindFormal.Run.RangedIntegral
import MindFormal.Tools.JointDeterministicGaussian
set_option linter.style.header false

/-! Zero mean and exact energy of the actual native innovation at bounded stopping times.
This uses predictable cutting, so it does not require a restart kernel or Dynkin's formula. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration
namespace StateMindData
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- The actual global innovation at a bounded stopping time is the terminal integral of
its own row cut predictably at that stopping time, with the original declared ranges. -/
theorem globalInnovation_stopped_integral {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime M.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ᵐ ω ∂M.μ, τ ω ≤ M.horizon) :
    (fun ω ↦ M.globalInnovation (τ ω) ω c) =ᵐ[M.μ]
      ⇑(itoVec M.brownian M.horizon (fun j ↦
        restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
          (M.globalRow hG hKa c hC j))) := by
  filter_upwards [M.globalInnovation_eq_integral hG hKa c hC,
    itoVecCont_stopSet M.brownian M.horizon (M.globalRow hG hKa c hC) hτ,
    itoVecCont_terminal M.brownian M.horizon (fun j ↦
      restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
        (M.globalRow hG hKa c hC j)), hτH] with ω hi hs he hb
  rw [← he, hs M.horizon]
  change M.globalInnovation (τ ω) ω c = itoVecCont M.sources M.horizon
    (M.globalRow hG hKa c hC) (min (M.horizon : WithTop ℝ≥0) (τ ω)).untopA ω
  rw [min_eq_right (WithTop.coe_le_coe.mpr hb)]
  exact hi (τ ω)

/-- The native innovation at any bounded stopping time is integrable and has mean zero.
The stop must actually be proved a stopping time of the common filtration. -/
theorem globalInnovation_stopped_mean {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime M.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ᵐ ω ∂M.μ, τ ω ≤ M.horizon) :
    Integrable (fun ω ↦ M.globalInnovation (τ ω) ω c) M.μ ∧
      (∫ ω, M.globalInnovation (τ ω) ω c ∂M.μ) = 0 := by
  have he := M.globalInnovation_stopped_integral hG hKa c hC τ hτ hτH
  exact ⟨((Lp.memLp _).integrable one_le_two).congr he.symm,
    (integral_congr_ae he).trans (integral_itoVec_zero M.brownian M.horizon _)⟩

/-- Exact second moment of the actual stopped innovation: sum of the native row energies
before the stopping time. No deterministic or continuous-loading assumption is present. -/
theorem globalInnovation_stopped_energy {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime M.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ᵐ ω ∂M.μ, τ ω ≤ M.horizon) :
    (∫ ω, M.globalInnovation (τ ω) ω c ^ 2 ∂M.μ) =
      ∑ j, ‖restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hτ) (M.globalRow hG hKa c hC j)‖ ^ 2 := by
  have he := M.globalInnovation_stopped_integral hG hKa c hC τ hτ hτH
  calc
    _ = ∫ ω, (itoVec M.brownian M.horizon (fun j ↦
        restrictPred (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
          (M.globalRow hG hKa c hC j)) ω) ^ 2 ∂M.μ :=
      integral_congr_ae (he.mono fun _ h ↦ congrArg (· ^ 2) h)
    _ = _ := by
      rw [← itoVec_norm_sq M.brownian M.horizon,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end StateMindData
end
end MindFormal
