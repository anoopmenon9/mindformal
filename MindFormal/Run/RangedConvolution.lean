import MindFormal.Run.RangedIntegralParts
import MindFormal.Tools.ExponentialIntegral
set_option linter.style.header false

/-! The native activity-noise convolution at declared floors and caps. Its sharp second
moment uses the actual bounded row and all sources on the ground's common filtration. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration
namespace StateMindData
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- The actual terminal noise convolution, expressed pathwise by integration by parts. -/
def globalConvolution (c : CoordinateIndex (Fin N) n T Λ) (ν : ℝ) (ω : Ω) : ℝ :=
  M.globalInnovation M.horizon ω c -
    ∫ s in (0 : ℝ)..(M.horizon : ℝ),
      M.globalInnovation s.toNNReal ω c * (ν * expWeight ν M.horizon s)

theorem globalConvolution_eq_parts (c : CoordinateIndex (Fin N) n T Λ) (ν : ℝ) :
    M.globalConvolution c ν = M.globalParts c
      (fun s _ ↦ expWeight ν M.horizon s)
      (fun s _ ↦ ν * expWeight ν M.horizon s) M.horizon := by
  funext ω
  simp [globalConvolution, globalParts, expWeight]

/-- **02.20.6–8, 10.11.3: exact native convolution identity.** This is the integral of
the exponential kernel times the global state's actual row, without truncation and with
the declared reflection retained. The rate is nonnegative and the native row bounded. -/
theorem globalConvolution_eq_integral {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 ≤ ν) :
    M.globalConvolution c ν =ᵐ[M.μ]
      itoVecCont M.sources M.horizon (fun j ↦ mulWeightOn M.horizon
        (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
        (expWeight_predictable ν M.horizon) (expWeight_bound hν M.horizon)
        (M.globalRow hG hKa c hC j)) M.horizon := by
  rw [M.globalConvolution_eq_parts]
  exact (M.globalParts_eq_integral hG hKa c hC _ _
    (expWeight_predictable ν M.horizon) (expWeight_bound hν M.horizon)
    (Eventually.of_forall fun _ ↦ by unfold expWeight; fun_prop)
    (Eventually.of_forall fun _ s _ ↦ expWeight_derivative ν M.horizon s)).mono
      fun _ h ↦ h _ le_rfl

/-- The native decaying convolution is integrable with zero mean, for adapted bounded rows. -/
theorem globalConvolution_mean {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 ≤ ν) :
    Integrable (M.globalConvolution c ν) M.μ ∧ ∫ ω, M.globalConvolution c ν ω ∂M.μ = 0 := by
  rw [M.globalConvolution_eq_parts]
  exact M.globalParts_mean hG hKa c hC _ _
    (expWeight_predictable ν M.horizon) (expWeight_bound hν M.horizon)
    (Eventually.of_forall fun _ ↦ by unfold expWeight; fun_prop)
    (Eventually.of_forall fun _ s _ ↦ expWeight_derivative ν M.horizon s) _ le_rfl

/-- **RP3's sharp native variance factor.** For a positive rate and a row bounded in
sum of squares by `C²`, the actual convolution has second moment at most
`C² (1-exp(-2νH))/(2ν)`. No time regularity or determinism of the amplitude is required. -/
theorem globalConvolution_second_moment {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (hν : 0 < ν) :
    (∫ ω, M.globalConvolution c ν ω ^ 2 ∂M.μ) ≤
      C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν)) := by
  rw [M.globalConvolution_eq_parts,
    M.globalParts_isometry hG hKa c hC _ _
      (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
      (Eventually.of_forall fun _ ↦ by unfold expWeight; fun_prop)
      (Eventually.of_forall fun _ s _ ↦ expWeight_derivative ν M.horizon s)]
  exact sum_norm_expWeight_sq_le hν M.horizon (M.globalRow hG hKa c hC)
    (M.globalRow_sq_sum_le hG hKa c hC)

end StateMindData
end
end MindFormal
