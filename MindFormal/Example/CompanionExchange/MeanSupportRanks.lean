import MindFormal.Example.CompanionExchange.MeanSupportStatistics

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

theorem nativeLoading_gram (singular : Bool) (d e : Fin 2) :
    (∑ j, nativeLoading singular d j * nativeLoading singular e j) =
      if singular then 1 else if d = e then 1 else 0 := by
  cases singular <;> fin_cases d <;> fin_cases e <;>
    norm_num [nativeLoading, Fin.sum_univ_two]

theorem full_loading_range : Set.range (matrixLoading (nativeLoading false)) = univ := by
  apply Set.eq_univ_of_forall
  intro z
  refine ⟨z, ?_⟩
  ext d
  simp only [nativeLoading_apply, Bool.false_eq_true, ite_false]

theorem singular_loading_range : Set.range (matrixLoading (nativeLoading true)) =
    {z : Fin 2 → ℝ | z 0 = z 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simp only [mem_ofPred_eq, nativeLoading_apply, ite_true]
  · intro hz
    refine ⟨fun _ ↦ z 0, ?_⟩
    ext d
    rw [nativeLoading_apply]
    fin_cases d
    · rfl
    · exact hz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

def covarianceMatrix (μ : Measure Ω) (V : Ω → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun d e ↦ cov[fun ω ↦ V ω d, fun ω ↦ V ω e; μ]

theorem native_covariance (L : r.Regulator) {H : ℝ≥0} (hH : 0 < H) (d e : Fin 2) :
    covarianceMatrix μ (nativeValues r H) d e =
      if singular then nativeMeanClock hB H else
        if d = e then nativeMeanClock hB H else 0 := by
  rw [covarianceMatrix, (native_values_statistics L hH).covariance, nativeLoading_gram]
  split_ifs <;> ring

theorem full_covariance_rank
    {r : PrimitiveGroup.NativeContinuation (group false) hB}
    (L : r.Regulator) {H : ℝ≥0} (hH : 0 < H) :
    (covarianceMatrix μ (nativeValues r H)).rank = 2 := by
  have hq := (native_values_statistics L hH).clock_positive
  have hd : (covarianceMatrix μ (nativeValues r H)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp_rw [native_covariance L hH]
    norm_num
    exact hq.ne'
  exact Matrix.rank_of_det_ne_zero hd

theorem singular_covariance_rank
    {r : PrimitiveGroup.NativeContinuation (group true) hB}
    (L : r.Regulator) {H : ℝ≥0} (hH : 0 < H) :
    (covarianceMatrix μ (nativeValues r H)).rank = 1 := by
  let A := covarianceMatrix μ (nativeValues r H)
  change A.rank = 1
  have he : A = Matrix.vecMulVec (fun _ : Fin 2 ↦ nativeMeanClock hB H) (fun _ ↦ 1) := by
    ext d e
    simp [A, native_covariance L hH, Matrix.vecMulVec]
  apply Nat.le_antisymm
  · rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  · have hq := (native_values_statistics L hH).clock_positive
    have hr : (A.submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)).rank = 1 := by
      apply Matrix.rank_of_det_ne_zero
      simpa [Matrix.det_fin_one, A, Matrix.submatrix, native_covariance L hH] using hq.ne'
    have hh := Matrix.rank_submatrix_le A (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
    rwa [hr] at hh

end
end MindFormal.CompanionExchange.MeanSupport
