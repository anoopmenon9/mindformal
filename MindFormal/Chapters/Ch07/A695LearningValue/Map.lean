import MindFormal.Run.A695LearningValue.MapClosure
import MindFormal.Tools.A695LearningValue.MapMatrix
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter NormedSpace
open scoped NNReal Topology Matrix

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- P: 12.30.17 / RC10.16, the learned row under conditional-moment
closure. H: the supplied complete native run, minimal activity reflection,
the printed finite-moment/Fubini conditions, true original-row martingale
innovations, and conditional matrix/force means given the actual entire
row at every time. The constant matrix is Hurwitz with the printed sign.
C: the closed mean ODE, its exact homogeneous evolution and decay, the
real Cramer endpoint, and the necessary and sufficient map calibration.
Both II writers and their gain/presence/activity correlations are in the
native coefficients. No diagonalizability, frozen physical writer,
pathwise convergence or mean-to-threshold inference is assumed. -/
@[clause "12.30" 17]
theorem result_12_30_17_L698 (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (i : Fin (N a))
    (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ) (b₀ : Fin (N a) → ℝ)
    (h : ConditionalRowMoments E a i A₀ b₀)
    (hs : ∀ ζ, Module.End.HasEigenvalue (complexOperator A₀).toLinearMap ζ → 0 < ζ.re) :
    let y := A₀⁻¹ *ᵥ b₀
    (∀ H : ℝ≥0, ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (rowMean E a i)
        (b₀ - A₀ *ᵥ rowMean E a i t) (Ici t) t) ∧
    (∀ t : ℝ, 0 ≤ t → complexVector (rowMean E a i t) = complexVector y +
      exp ((-t : ℂ) • complexOperator A₀) (complexVector (rowMean E a i 0 - y))) ∧
    Tendsto (rowMean E a i) atTop (𝓝 y) ∧
    (∀ j, y j = (A₀.updateCol j b₀).det / A₀.det) ∧
    (∀ calibratedRow : Fin (N a) → ℝ, y = calibratedRow ↔ A₀ *ᵥ calibratedRow = b₀) := by
  exact ⟨row_mean_deriv E floor a i A₀ b₀ h,
    stable_affine_endpoint A₀ b₀ hs (rowMean E a i)
      (row_mean_continuous E floor a i A₀ b₀ h)
      (row_mean_deriv E floor a i A₀ b₀ h)⟩

end
end MindFormal.A695LearningValue
