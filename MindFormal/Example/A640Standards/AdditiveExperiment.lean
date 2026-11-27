import MindFormal.Example.ReadWitness
import MindFormal.Run.ChapterBundles

set_option linter.style.header false

namespace MindFormal.A640Standards.AdditiveExample
noncomputable section
open Set MeasureTheory

theorem admission :
    (ReadWitness.data 1 (1/10) (1/5) (fun _ _ ↦ 0) (fun _ _ ↦ 0) true).Admissible :=
  ReadWitness.admissible (σ := 1) (g := 1/10) (α := 1/5)
  (W := fun _ _ ↦ 0) (v := fun _ _ ↦ 0) (race := true)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def mind := ReadWitness.mind admission

def constant : ConstantInstanceNoise mind where
  matrix c _ := (1/1000000000000000 : ℝ) *
    (ReadWitness.data 1 (1/10) (1/5) (fun _ _ ↦ 0) (fun _ _ ↦ 0) true).loading c ()
  constant _ := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A nonempty admitted additive subclass with nonconstant gain, unequal
value rates, primary deliveries, both native clocks and strict-past
own-act-dependent returns. No run, successful event or law is supplied. -/
def experiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 4 2 Unit Unit Unit where
  mind := mind
  admission := (ReadWitness.data 1 (1/10) (1/5) (fun _ _ ↦ 0) (fun _ _ ↦ 0) true).admission
    admission (by norm_num)
  constant := constant
  ground := G
  completed := hG
  world := ReadWitness.world admission G (fun _ ↦ 1) (fun _ ↦ by norm_num)
  start := ⟨fun _ ↦ ReadWitness.start 1 (1/10) (1/5) (fun _ _ ↦ 0) (fun _ _ ↦ 0) true,
    measurable_const⟩

theorem all_moving :
    mind.gain (fun _ _ ↦ 0) < mind.gain (fun _ _ ↦ 1) ∧
    mind.η 0 < mind.η 1 ∧ mind.drive 0 0 0 < mind.drive 0 1 0 ∧
    (∀ z i,0 < mind.amplitude z (.inr (.inl i)) ()) ∧
    (∀ z i j,0 < mind.amplitude z (.inl (i,j)) ()) ∧
    (∀ z i b,0 < mind.amplitude z (.inr (.inr (.inl (i,b,())))) ()) :=
  ReadWitness.mechanisms admission

theorem activity_loading (i : Fin 4) (j : Unit) :
    constant.matrix (.inr (.inl i)) j = if j = () then (1/1000000000000000 : ℝ) else 0 := by
  cases j
  norm_num [constant,ReadWitness.data]

end
end MindFormal.A640Standards.AdditiveExample
