import MindFormal.Example.A695LogicPaper.Fields
import MindFormal.Example.A695LogicPaper.World
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily NativeCore
variable {N : ℕ}
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem core_matrix (P : Parameters) (c : Core N) (j : Coord N) :
    liveMatrix (N := N) P (coreIndex 2 c) j=
      PageReductions.Flat.matrix (flat P) (coreIndex 1 c) j := by
  rcases c with ij | (i | i)
  · rfl
  · rfl
  · dsimp [liveMatrix,liveSource,liveScale,coreIndex,PageReductions.Flat.matrix]
    exact ite_self _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two experiments use identical original W/x/r drivers, proved from
their constant original loadings, rather than supplied as a coupling hold. -/
theorem core_driver_ae (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind (N := N) P) B) :
    let E := liveExperiment (N := N) P ε α hε hε1 hα B hB H W
    let R := experimentWorld P B hB H W
    ∀ᵐ ω ∂B.μ, E.own.data.toPhysicalNoiseData.Good ω ∧
      R.own.data.toPhysicalNoiseData.Good ω ∧ ∀ t ≤ H,
        coreState ((E.supportHistory ω).driver t)=
          coreState ((R.supportHistory ω).driver t) := by
  intro E R
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae R.own.data.toPhysicalNoiseData,
    E.ownPath_constant (liveConstant (N := N) P ε α hε hα),
    R.ownPath_constant (constantNoise P)] with ω he hr hne hnr
  refine ⟨he,hr,fun t ht ↦ ?_⟩
  funext c
  change (E.supportHistory ω).driver t (coreIndex 2 c)=
    (R.supportHistory ω).driver t (coreIndex 1 c)
  rw [E.own_driver_eq he,R.own_driver_eq hr,hne t ht,hnr t ht]
  change loadedSum (liveMatrix (N := N) P (coreIndex 2 c)) B.brownian t ω=
    loadedSum (PageReductions.Flat.matrix (flat P) (coreIndex 1 c)) B.brownian t ω
  congr 1
  funext j
  exact core_matrix P c j


end
end MindFormal.A695LogicPaper.Live
