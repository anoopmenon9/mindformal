import MindFormal.Tools.A617Settling.IndependentDensity
import MindFormal.Tools.DeterministicBrownianShift.TubePrice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Null score levels for free noisy values and any measurable activity
functional of its own independent source path. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem sourcePaths_independent (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    iIndepFun (fun j ω ↦ sourcePaths hB H ω j) μ := by
  have hi : iIndepFun (fun j ω t ↦ continuousSource hB j t ω) μ := by
    apply hB.joint_independent.congr
    intro j
    filter_upwards [common_source_version hB] with ω hω
    exact funext fun t ↦ (hω j t).symm
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le hi.iIndep
  intro j
  let X := fun ω t ↦ continuousSource hB j t ω
  let P := fun ω ↦ sourcePaths hB H ω j
  change MeasurableSpace.comap P inferInstance ≤ MeasurableSpace.comap X inferInstance
  let : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  apply Measurable.comap_le
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω ↦ X ω (t : ℝ≥0))
  have hm : Measurable X := comap_measurable X
  exact (measurable_pi_apply (t : ℝ≥0)).comp hm

variable [IsProbabilityMeasure μ]

theorem source_path_score_ne (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : H ≠ 0) (x v w : J) (hxv : x ≠ v) (hwv : w ≠ v)
    (F : C(Icc (0 : ℝ≥0) H, ℝ) → ℝ) (hF : Measurable F)
    (c : Bool) (v₀ w₀ ε a : ℝ) (hε : ε ≠ 0) :
    ∀ᵐ ω ∂μ,
      score c (F (sourcePaths hB H ω x))
        (v₀ + ε * sourcePaths hB H ω v ⟨H, bot_le, le_rfl⟩)
        (w₀ + ε * sourcePaths hB H ω w ⟨H, bot_le, le_rfl⟩) ≠ a := by
  let e : Icc (0 : ℝ≥0) H := ⟨H, bot_le, le_rfl⟩
  have hm j : Measurable (fun ω ↦ sourcePaths hB H ω j) :=
    (measurable_pi_apply j).comp (sourcePaths_measurable hB H)
  have hi := (sourcePaths_independent hB H).indepFun_prodMk hm x w v hxv hwv
  have hφ : Measurable (fun p : C(Icc (0 : ℝ≥0) H, ℝ) ×
      C(Icc (0 : ℝ≥0) H, ℝ) ↦ (F p.1, w₀ + ε * p.2 e)) :=
    (hF.comp measurable_fst).prodMk
      (measurable_const.add (measurable_const.mul
        ((ContinuousMap.measurable_eval e).comp measurable_snd)))
  have he : Measurable (fun p : C(Icc (0 : ℝ≥0) H, ℝ) ↦ p e) :=
    ContinuousMap.measurable_eval e
  have hY : HasLaw (fun ω ↦ sourcePaths hB H ω v e) (gaussianReal 0 H) μ := by
    apply ((hB.brownian v).hasLaw_eval H).congr
    filter_upwards [common_source_version hB] with ω hω
    exact hω v H
  exact independent_gaussian_score_ne
    ((hF.comp (hm x)).prodMk (measurable_const.add (measurable_const.mul (he.comp (hm w)))))
    (he.comp (hm v)) (hi.comp hφ he) hH hY c v₀ ε a hε

end
end MindFormal.A617Settling
