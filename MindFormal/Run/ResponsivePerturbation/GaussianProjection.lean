import MindFormal.Tools.JointDeterministicGaussian

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Nondegenerate deterministic projections of the original joint Brownian
integral. This does not identify a native state fluctuation with that integral. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem gaussian_center_halves {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) (hv : v ≠ 0) :
    μ.real {ω | X ω < 0} = 1/2 ∧ μ.real {ω | 0 < X ω} = 1/2 := by
  let ν := gaussianReal 0 v
  let : NullSingletonClass ν := nullSingletonClass_gaussianReal hv
  have hn := gaussianReal_neg (HasLaw.id (μ := ν))
  have he : ν.real (Iio (0:ℝ)) = ν.real (Ioi (0:ℝ)) := by
    have hh := hn.measureReal_eq (measurableSet_Ioi (a := (0:ℝ)))
    simpa only [ν,neg_zero,Pi.neg_apply,id_eq,neg_pos,Iio,Ioi] using hh
  have hs := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Ioi (a := (0:ℝ)))
  have hco : ν.real (Iic (0:ℝ)) = ν.real (Iio (0:ℝ)) := by
    exact congrArg ENNReal.toReal (measure_congr Iio_ae_eq_Iic.symm)
  rw [compl_Ioi,hco] at hs
  have hsum : ν.real (Ioi (0:ℝ))+ν.real (Iio (0:ℝ)) = 1 := by simpa using hs
  have hlo : ν.real (Iio (0:ℝ)) = 1/2 := by linarith
  have hhi : ν.real (Ioi (0:ℝ)) = 1/2 := by linarith
  exact ⟨(hX.measureReal_eq measurableSet_Iio).trans hlo,
    (hX.measureReal_eq measurableSet_Ioi).trans hhi⟩

/-- A nonzero time-L2 kernel coordinate gives the exact centered Gaussian
projection, strictly positive variance and equal strict sign masses. -/
theorem joint_projection {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))))
    (j : J) (hj : f j ≠ 0) :
    let X := ItoFiltration.itoVec hB T (fun j ↦ ItoFiltration.deterministicLp T (f j))
    0 < ∑ k, ‖f k‖^2 ∧
    HasLaw X (gaussianReal 0 (∑ k, ‖f k‖^2).toNNReal) μ ∧
    μ.real {ω | X ω < 0} = 1/2 ∧ μ.real {ω | 0 < X ω} = 1/2 := by
  have hp : 0 < ∑ k, ‖f k‖^2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖f k‖) (Finset.mem_univ j))
  have hX := ItoFiltration.itoVec_deterministic_hasLaw hB T f
  exact ⟨hp,hX,gaussian_center_halves hX (ne_of_gt (Real.toNNReal_pos.mpr hp))⟩

end
end MindFormal.ResponsivePerturbation
