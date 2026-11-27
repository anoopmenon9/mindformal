import MindFormal.Example.A641Awareness.ParameterFamily
import MindFormal.Run.A641Awareness.ShortHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem global_drift (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) (ω : Ω) :
    (global P G hG x r W v ω).data=(mind P).drift := rfl

theorem first_return (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hv : 0 ≤ v 0-v 1/2) (ω : Ω)
    (hw : ∀ t h,(global P G hG x r W v ω).read t h=UnconfinedLearning.bitWorld t h ω)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (global P G hG x r W v ω).input t=fun _ ↦ 2 := by
  let R := global P G hG x r W v ω
  have hp : R.pause false=2 := rfl
  have hh : ((R.toFinite 1).coupledHistory false).val=
      recordAction (emptyHistory (Fin 1)) 0 0 0 := by
    rw [physicalGlobal_native_history]
    apply native_history_one_before_pause _ (by rw [hp];norm_num)
    exact first_act P G hG x r W v hv ω 1
  rw [physicalGlobal_input_eq R 1 t ⟨ht.1.le,ht.2.le⟩]
  change R.read (max t 0) (actionPast (max t 0) ((R.toFinite 1).coupledHistory false).val)=_
  rw [max_eq_left ht.1.le,hw,hh]
  ext i
  exact UnconfinedLearning.bitRead_at_and_after_zero.2 t ht.1

end
end MindFormal.A641Awareness.ParameterFamily
