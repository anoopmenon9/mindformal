import MindFormal.Chapters.Ch07.SequenceRead
import MindFormal.Run.StateAdapter
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Open native-run countercase propositions for L43. These are statements,
not axioms or proved claims. Constructing their particular prepared experiment
and positive-mass event belongs to the worked-mind stage. -/
namespace MindFormal.PracticeOpen
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def opposing_value : Prop :=
    ∃ (C : ℕ → StateLearning Ω N n T Λ J) (a b k : ℕ) (i cue rival : Fin N) (B : Set Ω),
      a < b ∧ (C a).experiment.mind=(C b).experiment.mind ∧
      (C a).Contained ∧ (C b).Contained ∧ (C a).control.εu=0 ∧ (C b).control.εu=0 ∧
      (C a).run.data.μ=(C b).run.data.μ ∧ MeasurableSet B ∧ 0 < (C a).run.data.μ.real B ∧
      (∀ᵐ z ∂ (C a).run.data.μ, z ∈ B →
        (C a).experiment.OnOwnNoise z (C a).horizon ∧
        (C b).experiment.OnOwnNoise z (C b).horizon) ∧
      ∀ z ∈ B,
        let G := (C a).run.data.toPhysicalNoiseData.globalData z
        let G' := (C b).run.data.toPhysicalNoiseData.globalData z
        let s := (G.realPath 0).val
        let s' := (G'.realPath 0).val
        i ≠ rival ∧
        mindRelation s i cue*mindActivity s cue < mindRelation s' i cue*mindActivity s' cue ∧
        ((G'.reads.output ⟨(0,mindValue s' i),le_rfl⟩ <
          G.reads.output ⟨(0,mindValue s i),le_rfl⟩)) ∧
        ∃ t u, ((G.native (C a).horizon false).search k).event=some (t,i) ∧
          ((G'.native (C b).horizon false).search k).event=some (u,i) ∧ t ≤ u

def competing_support : Prop :=
    ∃ (C : ℕ → StateLearning Ω N n T Λ J) (a b k : ℕ) (i cue rival : Fin N) (B : Set Ω),
      a < b ∧ (C a).experiment.mind=(C b).experiment.mind ∧
      (C a).Contained ∧ (C b).Contained ∧ (C a).control.εu=0 ∧ (C b).control.εu=0 ∧
      (C a).run.data.μ=(C b).run.data.μ ∧ MeasurableSet B ∧ 0 < (C a).run.data.μ.real B ∧
      (∀ᵐ z ∂ (C a).run.data.μ, z ∈ B →
        (C a).experiment.OnOwnNoise z (C a).horizon ∧
        (C b).experiment.OnOwnNoise z (C b).horizon) ∧
      ∀ z ∈ B,
        let G := (C a).run.data.toPhysicalNoiseData.globalData z
        let G' := (C b).run.data.toPhysicalNoiseData.globalData z
        let s := (G.realPath 0).val
        let s' := (G'.realPath 0).val
        i ≠ rival ∧
        mindRelation s i cue*mindActivity s cue < mindRelation s' i cue*mindActivity s' cue ∧
        ((∑ j, assembledInputs G.data (G.input 0) (G.pulse 0) s j) <
          (∑ j, assembledInputs G'.data (G'.input 0) (G'.pulse 0) s' j) ∧
        PracticeSequence.score G' 0 rival > PracticeSequence.score G 0 rival) ∧
        ∃ t u, ((G.native (C a).horizon false).search k).event=some (t,i) ∧
          ((G'.native (C b).horizon false).search k).event=some (u,i) ∧ t ≤ u

def release_limit : Prop :=
    ∃ (C : ℕ → StateLearning Ω N n T Λ J) (a b k : ℕ) (i cue rival : Fin N) (B : Set Ω),
      a < b ∧ (C a).experiment.mind=(C b).experiment.mind ∧
      (C a).Contained ∧ (C b).Contained ∧ (C a).control.εu=0 ∧ (C b).control.εu=0 ∧
      (C a).run.data.μ=(C b).run.data.μ ∧ MeasurableSet B ∧ 0 < (C a).run.data.μ.real B ∧
      (∀ᵐ z ∂ (C a).run.data.μ, z ∈ B →
        (C a).experiment.OnOwnNoise z (C a).horizon ∧
        (C b).experiment.OnOwnNoise z (C b).horizon) ∧
      ∀ z ∈ B,
        let G := (C a).run.data.toPhysicalNoiseData.globalData z
        let G' := (C b).run.data.toPhysicalNoiseData.globalData z
        let s := (G.realPath 0).val
        let s' := (G'.realPath 0).val
        i ≠ rival ∧
        mindRelation s i cue*mindActivity s cue < mindRelation s' i cue*mindActivity s' cue ∧
        (0 < k ∧ (G.native (C a).horizon false).release k ≤
          (G'.native (C b).horizon false).release k) ∧
        ∃ t u, ((G.native (C a).horizon false).search k).event=some (t,i) ∧
          ((G'.native (C b).horizon false).search k).event=some (u,i) ∧ t ≤ u

end
end MindFormal.PracticeOpen
