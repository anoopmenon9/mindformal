import MindFormal.Example.A640SharedReports.Primitives
import MindFormal.Run.A595Carried.FullReference
import MindFormal.Run.ReferenceConvolution
import MindFormal.Tools.A595Carried.TraceSettling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The paper's comparison changes the three named primitives, retaining
both relation terms, every value coordinate and the complete physical pool. -/
def comparisonData (floor:Bool):MindDriftData (Fin 3) 2 Unit Unit:=
  {(data floor false true).drift (data_admitted floor false true) with
    drive:=fun u _ _ ↦ u
    reward:=fun _ _ ↦ 0
    gain:=fun _ ↦ teachingGain}

theorem comparison_regular (floor:Bool):PhysicalCoefficientRegularity (comparisonData floor):=by
  have A:=(data floor false true).admission (data_admitted floor false true) (by norm_num : (0:ℝ)<1)
  have hbase:=canonicalPresence_regular_of_primitives _ A.regular A.presence_derivative_lipschitz
  refine {hbase with
    drive:=fun _ _ ↦ lipschitzOnBalls_of_locallyLipschitz LipschitzWith.prod_fst.locallyLipschitz _
    reward:=lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const _) _
    gain:=lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const _) _
    drive_growth:=⟨1,by norm_num,fun u hu _ _ v ↦ by
      change |u|≤1*(1+u+‖v‖)
      rw [abs_of_nonneg hu]
      linarith [norm_nonneg v]⟩
    reward_growth:=⟨0,le_rfl,fun _ _ ↦ by simp [comparisonData]⟩
    gain_bound:=⟨teachingGain,teachingGain_positive.le,fun _ _ ↦ by
      change |teachingGain|≤teachingGain
      rw [abs_of_pos teachingGain_positive]⟩}

/-- A deterministic complete trajectory is produced by the physical solver,
from the actual zero preparation. It contains no assigned acquired bank. -/
def comparison (floor:Bool) (H:ℝ≥0) (u:ℝ→Fin 3→ℝ) (hu:Measurable u)
    {U:ℝ} (hU:0≤U) (hub:∀ t∈Icc (0:ℝ) H,‖u t‖≤U)
    (hun:∀ t∈Icc (0:ℝ) H,0≤u t):LearningReference (comparisonData floor) H:=
  A595Carried.fullReference _ (comparison_regular floor) (by intro l;norm_num [comparisonData,data,
    RationalMind.drift,RationalMind.toInstance,EquationInstance.drift]) H zeroStart u 0 hu
    measurable_const hU hub hun (by intro t ht i;simp)

/-- Every relation row of the comparison is the full two-term writer. -/
theorem comparison_relation (floor:Bool) (u q:Fin 3→ℝ) (z:State) (i j:Fin 3):
    assembledDrift (comparisonData floor) u q z (.inl (i,j))=
      teachingGain*((1/2)*mindTrace z j ()*(u i-∑ k,mindRelation z i k*mindActivity z k)+
        (1/2)*mindActivity z i*(mindTrace z j ()-mindRelation z i j)):=by
  simp [assembledDrift,comparisonData,RationalMind.drift,RationalMind.toInstance,
    EquationInstance.drift,data,mul_comm]
  norm_num

theorem comparison_inputs (floor:Bool) (u q:Fin 3→ℝ) (z:State) (i:Fin 3):
    assembledInputs (comparisonData floor) u q z i=
      max (u i+∑ j,mindRelation z i j*mindActivity z j) 0:=by
  simp [assembledInputs,comparisonData,RationalMind.drift,RationalMind.toInstance,
    EquationInstance.drift,data,positivePartTransform,oneContentDriftData,rawInput]

theorem comparison_trace (floor:Bool) (u q:Fin 3→ℝ) (z:State) (i:Fin 3):
    assembledDrift (comparisonData floor) u q z (.inr (.inr (.inr (i,()))))=
      1000000*(mindActivity z i-mindTrace z i ()):=rfl

end
end MindFormal.A640SharedReports.Source
