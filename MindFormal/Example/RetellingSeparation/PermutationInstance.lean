import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.JointEvent
import MindFormal.Run.RetellingSeparation.GroundPermutation
import MindFormal.Run.RetellingSeparation.CoupledPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def separationPermutation (sourceSwap : Bool) : Contents ≃ Contents :=
  if sourceSwap then Equiv.swap cue source else Equiv.swap original replacement

def sourcePermutation (e : Contents ≃ Contents) : Sources ≃ Sources :=
  Equiv.sumCongr (Equiv.prodCongr e e) (Equiv.sumCongr e e)

theorem separation_primary (sourceSwap : Bool) : separationPermutation sourceSwap primary=primary
  := by
  cases sourceSwap <;> norm_num
    [separationPermutation,cue,source,original,replacement,primary,Equiv.swap_apply_def]

theorem separation_outputs (sourceSwap : Bool) (i : Contents) (s : ℝ) :
    (mind s).reads.outputs (separationPermutation sourceSwap i)=(mind s).reads.outputs i := by
  cases sourceSwap <;> fin_cases i <;>
    norm_num [separationPermutation,mind,RationalMind.toInstance,data,Equiv.swap_apply_def,
      cue,source,original,replacement,acknowledgement,highOne,lowOne,highTwo,lowTwo]

variable {Ω : Type*} [MeasurableSpace Ω]

def permutedSeparationWorld (s : ℝ) (G : EquationGround Ω Sources) (sourceSwap : Bool) :
    ConstructedWorld (mind s) G where
  world := fun t h _ i ↦ inputRead Use.original false false t h (separationPermutation sourceSwap i)
  causal := {
    joint := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (separationPermutation sourceSwap i)).comp
        (world s G Use.original false false).causal.joint
    history_progressive := by
      intro H
      exact (show Measurable (fun f : Contents → ℝ ↦
          fun i ↦ f (separationPermutation sourceSwap i)) from
          Measurable.of_eval fun i ↦ measurable_pi_apply (separationPermutation sourceSwap i)).comp
        ((world s G Use.original false false).causal.history_progressive H)
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨60,by norm_num,fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 60)).mpr
        intro i
        exact (norm_le_pi_norm (inputRead Use.original false false t (actionPast t h))
          (separationPermutation sourceSwap i)).trans
          (inputRead_bound Use.original false false t (actionPast t h))⟩ }
  nonnegative := by
    intro _ h _ t _ i
    change 0 ≤ inputRead Use.original false false t (actionPast t h) (separationPermutation
      sourceSwap i)
    exact inputRead_nonnegative Use.original false false t (actionPast t h) (separationPermutation
      sourceSwap i)
  off_sensed := by
    intro _ h _ t _ i hi
    apply inputRead_supported Use.original false false t (actionPast t h)
    have hi' : 11 ≤ i.val := by
      simpa only [mind,RationalMind.toInstance,data,Finset.mem_filter,Finset.mem_univ,
        true_and,not_lt] using hi
    cases sourceSwap <;> fin_cases i <;>
      simp_all [mind,RationalMind.toInstance,data,separationPermutation,Equiv.swap_apply_def,
        cue,source,original,replacement]

def permutedSeparationExperiment (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (sourceSwap : Bool) :
    StateExperiment Ω 15 1 Unit Unit Sources :=
  let e := separationPermutation sourceSwap
  let G' := permutedGround G (sourcePermutation e)
  let hG' := permutedGround_completed G hG (sourcePermutation e)
  { experiment s hs G' hG' Use.original false false (physicalPermute e Symmetric.preparation) with
    world := permutedSeparationWorld s G' sourceSwap }

theorem permuted_own_innovations (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (sourceSwap : Bool) :
    ∀ᵐ ω ∂G.μ,∀ t ≤ horizon,∀ c,
      (permutedSeparationExperiment s hs G hG sourceSwap).ownPath t ω c=
        originalInnovation (permutedGround G (sourcePermutation (separationPermutation
          sourceSwap))) s t ω c := by
  filter_upwards [(permutedSeparationExperiment s hs G hG sourceSwap).ownPath_constant
    (mind_constant s)] with ω hω t ht c
  rw [hω t ht]
  rcases c with c | (c | (c | c)) <;>
    simp [originalInnovation,loadedSum,mind_constant,loading,permutedSeparationExperiment,
      experiment,apply_ite,ite_mul]

theorem innovation_permutation (G : EquationGround Ω Sources) (e : Contents ≃ Contents)
    (s : ℝ) (t : ℝ≥0) (ω : Ω) :
    originalInnovation (permutedGround G (sourcePermutation e)) s t ω=
      state e (originalInnovation G s t ω) := by
  funext c
  rcases c with c | (c | (⟨i,b,a⟩ | c)) <;> rfl
end
end MindFormal.RetellingSeparation
