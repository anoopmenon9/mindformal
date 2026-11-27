import MindFormal.Example.RetellingSeparation.PermutationInstance
import MindFormal.Example.RetellingSeparation.Symmetric.OriginalNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem separation_readState (swap : Bool) (X : PhysicalState 15 1 Unit Unit) (i : Contents) :
    physicalReadState i (physicalPermute (separationPermutation swap) X)=
      physicalReadState (separationPermutation swap i) X := rfl

theorem separation_guards (s : ℝ) (swap c : Bool) (X : PhysicalState 15 1 Unit Unit) (i :
  Contents) :
    (mind s).reads.guards c (physicalPermute (separationPermutation swap) X) i=
      (mind s).reads.guards c X (separationPermutation swap i) := by
  cases c <;> simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,
    Bool.false_eq_true,ite_false,ite_true]
  · rw [separation_outputs]
    rfl
  · rfl

theorem separation_scores (s : ℝ) (swap c : Bool) (X : PhysicalState 15 1 Unit Unit) (i :
  Contents) :
    (mind s).reads.scores c (physicalPermute (separationPermutation swap) X) i=
      (mind s).reads.scores c X (separationPermutation swap i) := by
  cases c <;> rfl

theorem receiver_preparation_same :
    physicalPermute (separationPermutation false) Symmetric.preparation=Symmetric.preparation := by
  apply Subtype.ext
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · fin_cases i <;> fin_cases j <;>
      norm_num [physicalPermute,state,coord,Symmetric.preparation,Symmetric.preparedState,
        Symmetric.initialRelation,separationPermutation,Equiv.swap_apply_def,
        original, replacement, cue, source, event, rival, highOne, highTwo, lowOne, lowTwo,
          promptOne, promptTwo]
  · fin_cases i <;>
      norm_num [physicalPermute,state,coord,Symmetric.preparation,Symmetric.preparedState,
        initialActivity, separationPermutation, Equiv.swap_apply_def, event, original,
          replacement, acknowledgement]
  · fin_cases i <;>
      norm_num [physicalPermute,state,coord,Symmetric.preparation,Symmetric.preparedState,
        initialValue,separationPermutation,Equiv.swap_apply_def,event,original,replacement]
  · fin_cases i <;>
      norm_num [physicalPermute,state,coord,Symmetric.preparation,Symmetric.preparedState,
        initialTrace,separationPermutation,Equiv.swap_apply_def,event,original,replacement,cue]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (swap : Bool) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG swap
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω

theorem separation_world_transport
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (h k : ClockHistories 15)
    (hk : ∀ c, historyPermuted (separationPermutation swap) (h c).val (k c).val)
    (t : ℝ) (i : Contents) :
    ((S).toFinite horizon).world.input (k false).val t i=
      ((R).toFinite horizon).world.input (h false).val t (separationPermutation swap i) := by
  change (if (Q).own.data.toPhysicalNoiseData.Good ω then
    (fun j ↦ inputRead Use.original false false (max t 0) (actionPast (max t 0) (k false).val)
      (separationPermutation swap j)) else 0) i=
    (if (P).own.data.toPhysicalNoiseData.Good ω then
    inputRead Use.original false false (max t 0) (actionPast (max t 0) (h false).val)
      else 0) (separationPermutation swap i)
  simp only [hP,hQ,ite_true,inputRead,historyPermuted_count _ _ _ (hk false)]

theorem separation_reward_transport
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (h k : ClockHistories 15)
    (hk : ∀ c, historyPermuted (separationPermutation swap) (h c).val (k c).val)
    (t : ℝ) :
    (mind s).drift.reward (((S).toFinite horizon).world.input (k false).val t)=
      (mind s).drift.reward (((R).toFinite horizon).world.input (h false).val t) := by
  have hu := separation_world_transport s hs G hG swap ω hP hQ h k hk t primary
  rw [separation_primary] at hu
  rw [instance_reward_primary,instance_reward_primary]
  apply congrArg (mind s).delivery
  funext i
  have hi : i.val=primary := by
    simpa only [mind,RationalMind.toInstance,data,Finset.mem_singleton] using i.property
  simpa only [hi] using hu

end
end MindFormal.RetellingSeparation
