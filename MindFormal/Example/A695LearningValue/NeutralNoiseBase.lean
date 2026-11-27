import MindFormal.Example.A695LearningValue.NeutralPair
import MindFormal.Run.LearningBrownianEvent

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_amplitude_independent (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    R eps winner a = R 1 winner a := rfl

theorem first_focus_of_start (D : PhysicalGlobalData 2 1 Unit Unit) (eps : ℝ)
    (winner : Fin 2) (a : ℝ≥0) (hs : D.start = initial winner a)
    (hr : D.reads = (mind eps).reads) (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    ((D.native H true).search 0).event = some (0,winner) := by
  have hi : D.realPath 0 = initial winner a := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero D).trans (congrArg Subtype.val hs)
  have hg (i : Fin 2) : D.reads.guards true (D.realPath 0) i =
      if i = winner then (a : ℝ) else 0 := by
    rw [hr,hi]
    simp [PhysicalNativeReads.guards,physicalReadState,mind,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply,initial,mindActivity]
  have hf (i : Fin 2) : D.reads.scores true (D.realPath 0) i =
      if i = winner then (a : ℝ) else 0 := by
    rw [hr,hi]
    simp [PhysicalNativeReads.scores,physicalReadState,mind,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply,initial,mindActivity]
  let S := D.native H true
  apply (native_event_iff (S.search 0) winner).mpr
  refine ⟨by rw [S.initial_release],H.coe_nonneg,?_,?_,?_,?_⟩
  · rw [hg,ite_eq_left rfl]
    exact a.coe_nonneg
  · intro s hs hslt
    rw [S.initial_release] at hs
    exact False.elim ((not_lt_of_ge hs) hslt)
  · intro j _
    rw [hf,hf,ite_eq_left rfl]
    split_ifs <;> simp_all
  · intro j _ he
    by_cases hj : j = winner
    · subst j
      exact le_rfl
    · rw [hf,hf,ite_eq_right hj,ite_eq_left rfl] at he
      have ha : a = 0 := Subtype.ext he.symm
      rw [hzero ha]
      exact Fin.zero_le j

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev noiseData (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  (experiment eps heps winner a G hG).data.toPhysicalNoiseData

def actual (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :=
  (noiseData eps heps winner a G hG).globalData ω

theorem actual_input (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps winner a G hG).Good ω) (t : ℝ) :
    (actual eps heps winner a G hG ω).input t = fun _ ↦ 100 := by
  change (if (noiseData eps heps winner a G hG).Good ω then
    (fun _ : Fin 2 ↦ (100 : ℝ)) else (0 : Fin 2 → ℝ)) = _
  rw [ite_eq_left hg]

theorem actual_first_focus (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    (((actual eps heps winner a G hG ω).native H true).search 0).event = some (0,winner) :=
  first_focus_of_start _ eps winner a rfl rfl hzero H

theorem actual_first_pulse (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hzero : a = 0 → winner = 0) {t : ℝ} (ht : 0 ≤ t) (ht3 : t < 3) (i : Fin 2) :
    (actual eps heps winner a G hG ω).pulse t i = if i = winner then 1 else 0 := by
  exact ResponsivePerturbation.first_focus_pulse _ 3 winner
    (actual_first_focus eps heps winner a G hG ω hzero 3) t ⟨ht,ht3.le⟩ ht3 i

end
end MindFormal.A695LearningValue.Neutral
