import MindFormal.Example.A617Settling.Invariant
import Mathlib.Probability.Kernel.Composition.Lemmas
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The native full-state flow with its retained original source future. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev NativeSample (A : Type) [Fintype A] :=
  A595Continuing.GroupState A × A595Continuing.GroupSource A

def nativeShift (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (t : ℝ≥0) (p : NativeSample A) : NativeSample A :=
  ((A595Continuing.groupProgram .settling ε hε G complete t).update p,
    fun j ↦ SourceReplay.shifted t (p.2 j))

theorem nativeShift_joint_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Measurable (fun p : ℝ≥0 × NativeSample A ↦ nativeShift ε hε G complete p.1 p.2) := by
  apply Measurable.prodMk
  · exact (variable_update_measurable ε hε G complete).comp
      (measurable_snd.prodMk measurable_fst)
  · exact Measurable.of_eval fun j ↦ SourceReplay.measurable_shifted.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd))

theorem nativeShift_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (t : ℝ≥0) : Measurable (nativeShift ε hε G complete t) :=
  (nativeShift_joint_measurable ε hε G complete).comp (measurable_const.prodMk measurable_id)

theorem nativeShift_add (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (c t : ℝ≥0) (p : NativeSample A) :
    nativeShift ε hε G complete t (nativeShift ε hε G complete c p) =
      nativeShift ε hε G complete (c+t) p := by
  apply Prod.ext
  · exact current_update_add ε hε G complete c t p.1 p.2
  · funext j
    exact SourceReplay.shifted_shifted c t (p.2 j)

theorem nativeShift_fresh_distribution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (t : ℝ≥0) :
    (A595Continuing.groupFreshLaw .settling ε hε G complete).map
      (fun w ↦ nativeShift ε hε G complete t (s,w)) =
      (transition ε hε G complete t s).prod
        (A595Continuing.groupFreshLaw .settling ε hε G complete) := by
  let : IsProbabilityMeasure G.μ := G.probability
  let B := Sum.elim G.brownian (fun j : Empty ↦ nomatch j)
  let hB : BrownianFiltration G.μ G.filtration B := A595Continuing.sourceLaw_empty G
  let hτ := isStoppingTime_const G.filtration t
  let X := Residual.fullState ε hε G complete s t
  let Y := BrownianFiltration.continuousFuture B (fun _ ↦ t)
  have hX : Measurable[hτ.measurableSpace] X :=
    (Residual.fullState_adapted ε hε G complete s t).mono
      (IsStoppingTime.measurableSpace_const G.filtration t).ge le_rfl
  have hXa := hX.mono hτ.measurableSpace_le le_rfl
  have hY : Measurable Y := hB.continuousFuture_measurable complete hτ
  have hind : IndepFun X Y G.μ := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (hB.continuousFuture_indep hτ).symm hX.comap_le)
  have hp := hind.map_prod_eq_prod_map_map hXa.aemeasurable hY.aemeasurable
  have hy : G.μ.map Y = A595Continuing.groupFreshLaw .settling ε hε G complete :=
    hB.map_continuousFuture complete hτ
  rw [hy, Residual.fullState_distribution] at hp
  change (G.μ.map (residualSources G)).map
    (fun w ↦ nativeShift ε hε G complete t (s,w)) = _
  have hw : Measurable (fun w : A595Continuing.GroupSource A ↦
      nativeShift ε hε G complete t (s,w)) :=
    (nativeShift_measurable ε hε G complete t).comp measurable_prodMk_left
  have hs : Measurable (residualSources G) := hB.continuousSources_measurable complete
  rw [Measure.map_map hw hs]
  exact hp

theorem nativeShift_preserves (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (π : ProbabilityMeasure (A595Continuing.GroupState A))
    (hπ : FullStateInvariant ε hε G complete π) (t : ℝ≥0) :
    MeasurePreserving (nativeShift ε hε G complete t)
      ((π : Measure (A595Continuing.GroupState A)).prod
        (A595Continuing.groupFreshLaw .settling ε hε G complete))
      ((π : Measure (A595Continuing.GroupState A)).prod
        (A595Continuing.groupFreshLaw .settling ε hε G complete)) := by
  let ν := A595Continuing.groupFreshLaw .settling ε hε G complete
  let μ := (π : Measure (A595Continuing.GroupState A)).prod ν
  have hm := nativeShift_measurable ε hε G complete t
  refine ⟨hm, ?_⟩
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hm (hU.prod hV), Measure.prod_apply (hm (hU.prod hV)),
    Measure.prod_prod]
  have hh (s : A595Continuing.GroupState A) :
      ν ((fun w ↦ nativeShift ε hε G complete t (s,w)) ⁻¹' (U ×ˢ V)) =
        transition ε hε G complete t s U * ν V := by
    have hw : Measurable (fun w : A595Continuing.GroupSource A ↦
        nativeShift ε hε G complete t (s,w)) := hm.comp measurable_prodMk_left
    rw [← Measure.map_apply hw (hU.prod hV),
      nativeShift_fresh_distribution, Measure.prod_prod]
  change (∫⁻ s, ν ((fun w ↦ nativeShift ε hε G complete t (s,w)) ⁻¹' (U ×ˢ V)) ∂π) = _
  simp_rw [hh]
  rw [lintegral_mul_const _ (Kernel.measurable_coe _ hU)]
  have ht := congrArg (fun m : Measure (A595Continuing.GroupState A) ↦ m U) (hπ t)
  rw [Measure.bind_apply hU (Kernel.aemeasurable _)] at ht
  exact congrArg (fun x ↦ x*ν V) ht

end
end MindFormal.A617Settling
