import MindFormal.Example.CompanionExchange.MeanSupportBank
import MindFormal.Example.CompanionExchange.MeanSupportIII
import MindFormal.Tools.CompanionExchange.LoadedBank

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

def nativeLoading (singular : Bool) (d j : Fin 2) : ℝ :=
  if j = (if singular then 0 else d) then 1 else 0

theorem nativeLoading_apply (singular : Bool) (z : Fin 2 → ℝ) (d : Fin 2) :
    matrixLoading (nativeLoading singular) z d = z (if singular then 0 else d) := by
  rw [matrixLoading_apply]
  simp only [nativeLoading, ite_mul, one_mul, zero_mul]
  exact Fintype.sum_ite_eq' _ _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

def nativeValues (r : PrimitiveGroup.NativeContinuation (group singular) hB)
    (H : ℝ≥0) (ω : Ω) (d : Fin 2) : ℝ := r.path () H ω (valueIndex d)

def nativeMeanClock (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) : ℝ :=
  meanClock 1 1 H (fun ω ↦ closedPresence H (originalSubsystem hB ω)) μ

theorem native_values_statistics (L : r.Regulator) {H : ℝ≥0} (hH : 0 < H) :
    ValueStatistics μ (nativeLoading singular) (nativeMeanClock hB H) (nativeValues r H) := by
  have hs := loadedBank_statistics (valuesGround hB) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hH
    (fun ω ↦ closedPresence H (originalSubsystem hB ω))
    ((closedPresence_measurable H).comp (originalSubsystem_measurable hB))
    (presence_bank_independent hB H) (nativeLoading singular)
  apply hs.congr
  filter_upwards [native_value_formula L H, valuesBank_original hB] with ω hf hb
  funext d
  rw [nativeLoading_apply]
  change codedValue 1 1 H (closedPresence H (originalSubsystem hB ω)).val
    (sourceBank (valuesGround hB) ω (if singular then 0 else d)) = _
  rw [hb]
  exact (hf d).symm

end
end MindFormal.CompanionExchange.MeanSupport
