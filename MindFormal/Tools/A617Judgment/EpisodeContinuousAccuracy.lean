import MindFormal.Tools.A617Judgment.EpisodeMatrixAccuracy
import Mathlib
set_option linter.style.header false

/-! Continuity plus the proved coercive dose estimate gives a finite
choice. The hypotheses concern calculation coefficients, not an actual
acquisition event or a desired read. -/
namespace MindFormal.A617Judgment
noncomputable section
open Matrix Set Filter
open scoped BigOperators Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem coefficient_residual_continuousAt
    (M : ℝ → Matrix I I ℝ) (f : ℝ → I → ℝ) (w : I → ℝ)
    (hM : ContinuousAt M 0) (hf : ContinuousAt f 0) :
    ContinuousAt (fun t ↦ ‖WithLp.toLp 2 (f t-M t *ᵥ w)‖) 0 := by
  have hm : ContinuousAt (fun t ↦ M t *ᵥ w) 0 := by
    apply continuousAt_pi.mpr
    intro i
    dsimp only [Matrix.mulVec,dotProduct]
    exact tendsto_finsetSum _ fun j _ ↦
      ((((continuous_apply j).continuousAt).comp
        (((continuous_apply i).continuousAt).comp hM)).mul_const (w j))
  exact (((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt).comp (hf.sub hm)).norm

theorem finite_continuous_row_accuracy
    (M : ℝ → Matrix I I ℝ) (f : ℝ → I → ℝ) (w : I → ℝ)
    (hM : ContinuousAt M 0) (hf : ContinuousAt f 0) (heq : f 0 = M 0 *ᵥ w)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : I → ℝ,
      c*(∑ j, v j^2) ≤ v ⬝ᵥ (M t *ᵥ v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ dose ≥ D, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      |matrixLearningCoordinates (M t) 1 (f t) dose j-w j| < ε := by
  have hr : Tendsto (fun t ↦ ‖WithLp.toLp 2 (f t-M t *ᵥ w)‖/c)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hh := (coefficient_residual_continuousAt M f w hM hf).tendsto.div_const c
    simpa only [heq,sub_self,WithLp.toLp_zero,norm_zero,zero_div] using hh
  have hres : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖WithLp.toLp 2 (f t-M t *ᵥ w)‖/c < ε/2 :=
    (hr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/2))).filter_mono
      nhdsWithin_le_nhds
  have hct : Tendsto (fun D : ℝ ↦ c*D) atTop atTop := tendsto_id.const_mul_atTop hc
  have hexp : Tendsto (fun D : ℝ ↦ Real.exp (-c*D)*‖WithLp.toLp 2 w‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hct).mul_const ‖WithLp.toLp 2 w‖
  obtain ⟨D,hD,hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (hexp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/2)))).exists
  refine ⟨D,hD,?_⟩
  intro dose hdose
  have htail : Real.exp (-c*dose)*‖WithLp.toLp 2 w‖ < ε/2 := by
    apply lt_of_le_of_lt ?_ hsmall
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith
  filter_upwards [hco,hres] with t ht hr
  intro j
  have hh := matrixLearningCoordinates_comparison (M t) hc (by norm_num : (0 : ℝ) ≤ 1)
    ht (f t) w (hD.le.trans hdose) j
  simp only [one_mul] at hh
  linarith

end
end MindFormal.A617Judgment
