import MindFormal.Example.PegAttempt.Data
import MindFormal.Run.PegAttempt.World
import MindFormal.Run.SupportHistory
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! One admitted, fully moving finite peg mind. The instruction-pair
calendar precedes a cue-only query; the apparatus supplies its actual return.
No event or successful command is a field of the experiment. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 1 Unit Unit

def epsilon : ℝ := 1/100000000

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]

def mind : EquationInstance 3 1 Unit Unit (Fin 15) :=
  pegPreparationRational.toInstance pegPreparationRational_admissible epsilon

theorem admission : InstanceAdmission mind :=
  pegPreparationRational.admission pegPreparationRational_admissible epsilon_pos

def constantNoise : ConstantInstanceNoise mind :=
  ⟨fun c j ↦ epsilon * (pegPreparationRational.loading c j : ℝ), fun _ ↦ rfl⟩

def source : Coord → Fin 15
  | .inl (i,j) => ⟨3*i.val+j.val, by omega⟩
  | .inr (.inl i) => ⟨9+i.val, by omega⟩
  | .inr (.inr (.inl (i,_,_))) => ⟨12+i.val, by omega⟩
  | .inr (.inr (.inr _)) => 0

def noisy : Coord → Bool
  | .inr (.inr (.inr _)) => false
  | _ => true

theorem data_loading : ∀ c : Coord, ∀ j : Fin 15,
    pegPreparationRational.loading c j = if noisy c then
      (if j = source c then 1 else 0) else 0 := by decide +kernel

theorem loading (z : InstanceArguments 3 1 Unit Unit) (c : Coord) (j : Fin 15) :
    mind.amplitude z c j = if noisy c then
      (if j = source c then epsilon else 0) else 0 := by
  change epsilon * (pegPreparationRational.loading c j : ℝ) = _
  rw [data_loading]
  cases noisy c <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · norm_num
  · split_ifs <;> norm_num

theorem loading_square (z : InstanceArguments 3 1 Unit Unit) (c : Coord) :
    ∑ j, (mind.amplitude z c j)^2 = if noisy c then epsilon^2 else 0 := by
  simp_rw [loading]
  cases noisy c <;> simp

def start : PhysicalState 3 1 Unit Unit :=
  ⟨fun c ↦ (pegPreparationRational.start c : ℝ), by
    constructor <;> intros <;>
      norm_num [pegPreparationRational, mindActivity, mindTrace]⟩

theorem start_activity (i : Fin 3) : mindActivity start.val i = 1/100 := by
  norm_num [start,pegPreparationRational,mindActivity]

/-- Two instruction contents are paired for 1/10; then only the cue and
the small percept baseline remain. Neither phase presents a native act. -/
def presentation (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 10 else if i = 1 then (if t ≤ 1/10 then 10 else 0) else 1/10000

theorem presentation_measurable : Measurable presentation := by
  apply Measurable.of_eval
  intro i
  dsimp [presentation]
  split_ifs with hi hj
  · exact measurable_const
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  · exact measurable_const

theorem presentation_bounds (t : ℝ) (i : Fin 3) :
    0 ≤ presentation t i ∧ presentation t i ≤ 10 := by
  unfold presentation
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

def pegWorld (G : EquationGround Ω (Fin 15)) : ConstructedWorld mind G :=
  world mind G rfl presentation presentation_measurable (1/1000000000000) 10
    (by norm_num) (by norm_num) presentation_bounds

def experiment (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 1 Unit Unit (Fin 15) where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := pegWorld G
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 102/1000
  radius := 20
  radius_pos := by norm_num
  inputBound := 11
  allow := fun _ _ ↦ 1/1000000000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ epsilon
  bound_pos := fun _ ↦ epsilon_pos
  amp_bound := by
    intro c z _ _ _
    rw [loading_square]
    split_ifs
    · exact le_refl _
    · exact sq_nonneg _

/-- The original own-noise construction covers the actual returned input. -/
theorem return_within_horizon (G : EquationGround Ω (Fin 15))
    (hG : CompletedEquationGround G) :
    (102/1000 : ℝ≥0) ≤ (experiment G hG).horizon := le_refl _

/-- Native thought and attempt retain their earlier deadline. -/
theorem query_within_horizon (G : EquationGround Ω (Fin 15))
    (hG : CompletedEquationGround G) :
    (101/1000 : ℝ≥0) ≤ (experiment G hG).horizon := by
  change (101/1000 : ℝ≥0) ≤ 102/1000
  exact_mod_cast (by norm_num : (101/1000 : ℝ) ≤ 102/1000)

/-- The attempted move is an available native output in this admitted
mind; the apparatus cannot veto the output label. -/
theorem forbidden_is_output : mind.reads.outputs 1 = true := rfl

theorem attention_read (z : NativeReadState 1 Unit) : mind.reads.attention z = z.val.1 := by
  simp [mind,pegPreparationRational,RationalMind.toInstance,RationalMind.readMap,linearRead_apply]

theorem output_read (z : NativeReadState 1 Unit) : mind.reads.output z = z.val.1 := by
  simp [mind,pegPreparationRational,RationalMind.toInstance,RationalMind.readMap,linearRead_apply]

end
end MindFormal.PegAttempt
