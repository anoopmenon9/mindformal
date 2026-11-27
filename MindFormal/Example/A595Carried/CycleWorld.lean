import MindFormal.Example.A595Carried.CycleInstance
import MindFormal.Run.A595Carried.ReleaseLattice
import MindFormal.Run.A595Carried.Trace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- On chronological histories the last occupied index is even precisely
after an odd number of acts. Empty histories select the low delivery. -/
def high (h : FiniteActionHistory (Fin 2)) : Prop :=
  ∃ k : ℕ,Even k ∧ (h.val k).2=Sum.inl 0 ∧
    (h.val (k+1)).2=Sum.inr ()

theorem high_measurable : MeasurableSet {h : FiniteActionHistory (Fin 2) | high h} := by
  simp only [high,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (if h : Even k then by
    simp only [h,true_and]
    exact (measurableSet_eq_fun
      (((measurable_pi_apply k).comp measurable_subtype_coe).snd) measurable_const).inter
        (measurableSet_eq_fun
          (((measurable_pi_apply (k+1)).comp measurable_subtype_coe).snd) measurable_const)
    else by simp [h])

def returned (h : FiniteActionHistory (Fin 2)) : Fin 2 → ℝ :=
  if high h then ![101,100] else ![100,100]

def program : InputProgram 2 where
  read := fun p ↦ returned p.2
  measurable := (Measurable.ite high_measurable measurable_const measurable_const).comp measurable_snd
  bound := 101
  bound_nonneg := by norm_num
  bounded := by
    intro p
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤ 101)).mpr
    intro i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num
  nonnegative := by
    intro p i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num

def reference : PhysicalGlobalData 2 2 Unit Unit :=
  program.nativeReference (mind 1) (admitted (by norm_num)) initial

theorem reference_initial : reference.state 0=initial.val :=
  program.reference_initial _ _ _

theorem reference_input_bounds (t : ℝ) (i : Fin 2) :
    100≤ reference.input t i ∧ reference.input t i≤ 101 := by
  change 100≤ program.read _ i ∧ program.read _ i≤ 101
  fin_cases i <;> dsimp [program,returned] <;> split_ifs <;> norm_num

theorem reference_guard (t : ℝ) (i : Fin 2) :
    reference.reads.guards false (reference.realPath t) i=
      if i=0 then output (physicalReadState i (reference.realPath t)).val-1 else -1 := by
  simp [PhysicalNativeReads.guards,reference,InputProgram.nativeReference,mind,base,
    Source.withAttention,Source.withGain,Source.withDrive,data,RationalMind.toInstance]

theorem reference_actions (H : ℝ≥0) (k : ℕ) (hk : (k:ℝ)≤ H) :
    ((reference.native H false).search k).event=some ((k:ℝ),0) := by
  have h := native_release_lattice (reference.native H false) 0
    (reference.native H false).initial_release 0
    (fun t _ ↦ by
      rw [reference_guard,ite_eq_left rfl]
      linarith [output_lower (physicalReadState 0 (reference.realPath t))])
    (fun t _ j hj hq ↦ by
      rw [reference_guard,ite_eq_right hj] at hq
      linarith) k
  have hp : reference.pause false=1 := by
    norm_num [reference,InputProgram.nativeReference,mind,base,Source.withAttention,
      Source.withGain,Source.withDrive,data,RationalMind.toInstance]
  convert! h (by simpa only [hp,mul_one,zero_add] using hk) using 1
  · exact congrArg (fun n : ℕ ↦ ((reference.native H false).search n).event)
      (Nat.zero_add k).symm
  · simp [hp]


variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ε : ℝ) (hε : 0<ε) (H : ℝ≥0) : StateExperiment Ω 2 2 Unit Unit Coord :=
  episodeExperiment (mind ε) (admitted hε) B hB program
    (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))) initial ⟨0,0,0,H⟩
    (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z _ c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;>
        simp only [PageFamily.matrix]
      all_goals simp only [ite_pow,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,le_refl]
      all_goals simp [sq_nonneg])


end
end MindFormal.A595Carried.Cycle
