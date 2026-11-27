import MindFormal.Chapters.Ch12.Stationary
import MindFormal.Tools.StationaryWriterRows.Moments
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Every coefficient is evaluated on the same actual complete training run;
the stream, release clocks, vector values, attention and returned inputs
remain in supportHistory. The sender type is all of Fin N, including self. -/
def nativeRow (E : StateExperiment Ω N n T Λ J) (i : Fin N) : RowData Ω (Fin N) where
  M ω := currentGain (E.supportHistory ω).data ((E.supportHistory ω).input 0)
    ((E.supportHistory ω).state 0)
  C ω := (E.supportHistory ω).p 0
  x ω := (E.supportHistory ω).x 0
  W ω := (E.supportHistory ω).W 0 i
  e ω := (E.supportHistory ω).e 0 i

/-- Printed U1--U2 stationary/martingale holds. No mean drift or row balance
is a field. Unlike J7's weaker moment description, 15.16 explicitly stipulates
the required integrable martingale expectations. -/
structure RowRegime (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (i : Fin N) : Prop where
  positive : 0 < t
  moments : (nativeRow E i).Moments E.ground.μ i
  jointDrift : ∀ j, Integrable (fun p : Ω × ℝ ↦
    assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
      ((E.supportHistory p.1).pulse p.2) ((E.supportHistory p.1).state p.2) (.inl (i, j)))
    (E.ground.μ.prod (volume.restrict (Ioc 0 t)))
  meanOwn : ∀ j, Judgment.OwnInnovationMeanZero E t (.inl (i, j))
  stationary : ∀ j, IdentDistrib (fun ω ↦ (E.supportHistory ω).W t i j)
    (fun ω ↦ (E.supportHistory ω).W 0 i j) E.ground.μ E.ground.μ
  stationaryDrift : ∀ j s, s ∈ Ioc (0 : ℝ) t → IdentDistrib
    (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
      ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i, j)))
    (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inl (i, j)))
    E.ground.μ E.ground.μ

theorem native_mean_drift_zero (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (j : Fin N) :
    (∫ ω, (nativeRow E i).drift E.mind.drift.β i j ω ∂E.ground.μ) = 0 := by
  have hh := Judgment.stationary_drift_balance_own E t H.positive (.inl (i, j))
    (H.moments.W j) (H.jointDrift j) (integrable_zero _ _ _)
    (H.meanOwn j) (H.stationary j) (H.stationaryDrift j)
  simp only [integral_zero, zero_div, add_zero] at hh
  convert hh using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only
  rw [Judgment.row_rank_one]
  rfl

theorem native_balance (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) :
    let R := nativeRow E i
    let μ := E.ground.μ
    rowMap (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β (R.mean μ) =
      rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) E.mind.drift.β :=
  RowData.mean_balance H.moments _ (native_mean_drift_zero E t i H)

/-- The actual balance yields compatibility in all cases, and the inverse
formula only when the supplied matrix is bijective. It asserts no stationary
law, convergence, or uniqueness of an interacting stationary process. -/
theorem native_solutions (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let A := rowMap (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β
    let rhs := rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) E.mind.drift.β
    rhs ∈ LinearMap.range A ∧
      (∀ w, A w = rhs ↔ w - R.mean μ ∈ LinearMap.ker A) ∧
      (∀ hA : Function.Bijective A,
        R.mean μ = (LinearEquiv.ofBijective A hA).symm rhs) := by
  dsimp only
  have hb := native_balance E t i H
  exact ⟨(solution_coset _ _ _ hb).1, (solution_coset _ _ _ hb).2,
    fun hA ↦ ((LinearEquiv.ofBijective _ hA).symm_apply_eq.mpr hb.symm).symm⟩

theorem native_residual (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (proposed : Fin N → ℝ) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let A := rowMap (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β
    let b := rowResidual (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β
      (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) proposed
    b = (1 - E.mind.drift.β) • (R.f μ - (R.G μ).mulVecLin proposed - R.Kcor μ) +
        E.mind.drift.β • (R.h μ i - R.d μ i • proposed - R.Kbind μ i) ∧
      A (R.mean μ - proposed) = b ∧
      (b = 0 ↔ A proposed = A (R.mean μ)) ∧
      (∀ hA : Function.Bijective A,
        R.mean μ - proposed = (LinearEquiv.ofBijective A hA).symm b ∧
          (b = 0 ↔ R.mean μ = proposed)) := by
  dsimp only
  have hb := native_balance E t i H
  refine ⟨residual_expansion _ _ _ _ _ _ _ _,
    (residual_obstruction _ _ _ _ _ _ _ hb).1, ?_,
    fun hA ↦ inverse_residual _ _ _ _ _ _ _ hb hA⟩
  rw [hb]
  exact (residual_obstruction _ _ _ _ _ _ _ hb).2

end
end MindFormal.StationaryWriterRows
