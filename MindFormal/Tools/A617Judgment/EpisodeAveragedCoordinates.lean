import MindFormal.Tools.A617Judgment.AveragedRowRegularity
set_option linter.style.header false

/-! Coordinates of the constructed averaged row solve the full finite ODE.
The maximum-coordinate and total-variation bounds follow from coercivity. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators RealInnerProductSpace
variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixLearningCoordinates (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ) (t : ℝ) : I → ℝ :=
  WithLp.ofLp (matrixLearningRow M m f t)

theorem matrixLearningCoordinates_continuous (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ) :
    Continuous (matrixLearningCoordinates M m f) := by
  apply continuous_pi
  intro i
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).continuous.comp
    (learningRow_continuous (matrixOperator M) m (WithLp.toLp 2 f))

theorem matrixLearningCoordinates_ode (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ) (t : ℝ) :
    HasDerivAt (matrixLearningCoordinates M m f)
      (m • (f - M *ᵥ matrixLearningCoordinates M m f t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (learningRow_ode (matrixOperator M) m (WithLp.toLp 2 f) t)
  simpa only [matrixLearningCoordinates,matrixLearningRow,Pi.smul_apply,Pi.sub_apply,
    PiLp.proj_apply,matrixOperator_apply,WithLp.ofLp_toLp,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul,Function.comp_def] using hd

theorem matrixLearningCoordinates_integral (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ)
    (T : ℝ) :
    matrixLearningCoordinates M m f T =
      m • (∫ s in 0..T, f - M *ᵥ matrixLearningCoordinates M m f s) := by
  have hc := matrixLearningCoordinates_continuous M m f
  have hd : Continuous (fun s ↦ m • (f - M *ᵥ matrixLearningCoordinates M m f s)) := by
    have hb : Continuous (fun s ↦ f - M *ᵥ matrixLearningCoordinates M m f s) := by
      apply Continuous.sub continuous_const
      apply continuous_pi
      intro i
      exact continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hc)
    exact hb.const_smul m
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ matrixLearningCoordinates_ode M m f s) (hd.intervalIntegrable 0 T)
  have hz : matrixLearningCoordinates M m f 0 = 0 := by
    simp [matrixLearningCoordinates,matrixLearningRow]
  rw [hz,sub_zero,intervalIntegral.integral_smul] at he
  exact he.symm

theorem matrixLearningCoordinates_ac (M : Matrix I I ℝ) (m : ℝ) (f : I → ℝ)
    (T : ℝ) (i : I) :
    AbsolutelyContinuousOnInterval (fun t ↦ matrixLearningCoordinates M m f t i) 0 T :=
  learningRow_coordinate_ac (matrixOperator M) m (WithLp.toLp 2 f) T i

theorem matrixLearningCoordinates_bounds (M : Matrix I I ℝ) {c m : ℝ}
    (hc : 0 < c) (hm : 0 ≤ m)
    (hM : ∀ v : I → ℝ, c*(∑ j, v j^2) ≤ v ⬝ᵥ (M *ᵥ v))
    (f : I → ℝ) {T : ℝ} (hT : 0 ≤ T) (i : I) :
    |matrixLearningCoordinates M m f T i| ≤ ‖WithLp.toLp 2 f‖/c ∧
      (∫ s in 0..T, |deriv (fun t ↦ matrixLearningCoordinates M m f t i) s|) ≤
        ‖WithLp.toLp 2 f‖/c :=
  learningRow_coordinate_bounds (matrixOperator M) hc hm (matrixOperator_coercive M c hM)
    (WithLp.toLp 2 f) hT i

end
end MindFormal.A617Judgment
