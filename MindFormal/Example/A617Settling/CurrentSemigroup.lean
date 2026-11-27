import MindFormal.Example.A617Settling.CurrentFlow
import MindFormal.Tools.ContinuousSourceRestart
import MindFormal.Run.CurrentSegmentLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The full native transition semigroup, derived from the original independent sources. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev transition (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) := (A595Continuing.groupProgram .settling ε hε G complete H).kernel
      (A595Continuing.groupFreshLaw .settling ε hε G complete)

theorem Residual.fullState_next_distribution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (c H : ℝ≥0) :
    G.μ.map (fullState ε hε G complete s (c+H)) =
      transition ε hε G complete H ∘ₘ G.μ.map (fullState ε hε G complete s c) := by
  let : IsProbabilityMeasure G.μ := G.probability
  let B := Sum.elim G.brownian (fun j : Empty ↦ nomatch j)
  let hB : BrownianFiltration G.μ G.filtration B := A595Continuing.sourceLaw_empty G
  let hτ := isStoppingTime_const G.filtration c
  let X := fullState ε hε G complete s c
  let Y := BrownianFiltration.continuousFuture B (fun _ ↦ c)
  have hX : Measurable[hτ.measurableSpace] X := by
    exact (fullState_adapted ε hε G complete s c).mono
      (IsStoppingTime.measurableSpace_const G.filtration c).ge le_rfl
  have hXa := hX.mono hτ.measurableSpace_le le_rfl
  have hY : Measurable Y := hB.continuousFuture_measurable complete hτ
  have hind : IndepFun X Y G.μ := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (hB.continuousFuture_indep hτ).symm hX.comap_le)
  have hp := hind.map_prod_eq_prod_map_map hXa.aemeasurable hY.aemeasurable
  have hmap : G.μ.map Y = A595Continuing.groupFreshLaw .settling ε hε G complete := by
    exact hB.map_continuousFuture complete hτ
  rw [hmap] at hp
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  have he : (fun ω ↦ P.update (X ω,Y ω)) = fullState ε hε G complete s (c+H) := by
    funext ω
    exact current_update_add ε hε G complete c H s (residualSources G ω)
  rw [← he]
  change G.μ.map (P.update ∘ fun ω ↦ (X ω,Y ω)) = _
  rw [← Measure.map_map P.update_measurable (hXa.prodMk hY), hp]
  exact (P.kernel_comp _ (G.μ.map X)).symm

theorem transition_add (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (c H : ℝ≥0) (s : A595Continuing.GroupState A) :
    transition ε hε G complete (c+H) s =
      transition ε hε G complete H ∘ₘ transition ε hε G complete c s := by
  simpa only [Residual.fullState_distribution] using
    Residual.fullState_next_distribution ε hε G complete s c H

theorem transition_comp (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (c H : ℝ≥0) :
    transition ε hε G complete H ∘ₖ transition ε hε G complete c =
      transition ε hε G complete (c+H) := by
  ext s : 1
  exact (transition_add ε hε G complete c H s).symm

end
end MindFormal.A617Settling
