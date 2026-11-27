import MindFormal.Example.RetellingSeparation.PermutationCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (swap : Bool) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG swap
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω
theorem separation_finite_events
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (c : Bool) (m : ℕ) :
    ((((S).toFinite horizon).observe ((S).toFinite horizon).coupledPath c).search m).event=
      permuteEvent (separationPermutation swap)
        ((((R).toFinite horizon).observe ((R).toFinite horizon).coupledPath c).search m).event := by
  have hp := separation_coupled_path s hs G hG swap ω hP hQ hb hW
  apply native_schedule_permute
    (((R).toFinite horizon).observe ((R).toFinite horizon).coupledPath c)
    (((S).toFinite horizon).observe ((S).toFinite horizon).coupledPath c)
    (separationPermutation swap) (congrFun (separation_finite_pause s hs G hG swap ω) c)
  · intro t i
    rw [hp]
    exact separation_guards s swap c
      (((R).toFinite horizon).coupledPath.IccExtend horizon.property t) i
  · intro t i
    rw [hp]
    exact separation_scores s swap c
      (((R).toFinite horizon).coupledPath.IccExtend horizon.property t) i
  · exact separation_finite_strict s hs G hG ω hP hb c

theorem separation_native_events
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (c : Bool) (m : ℕ) :
    (((S).native horizon c).search m).event=
      permuteEvent (separationPermutation swap) (((R).native horizon c).search m).event := by
  rw [physicalGlobal_native_event S horizon c m,physicalGlobal_native_event R horizon c m]
  exact separation_finite_events s hs G hG swap ω hP hQ hb hW c m

theorem separation_histories
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (c : Bool) :
    historyPermuted (separationPermutation swap)
      (((R).toFinite horizon).coupledHistory c).val
      (((S).toFinite horizon).coupledHistory c).val := by
  rw [(physical_coupled_solution ((R).toFinite horizon)).2 c,
    (physical_coupled_solution ((S).toFinite horizon)).2 c]
  exact native_history_permuted _ _ (separationPermutation swap)
    (separation_finite_events s hs G hG swap ω hP hQ hb hW c)

theorem separation_inputs
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Contents) :
    (S).input t i=(R).input t (separationPermutation swap i) := by
  rw [physicalGlobal_input_eq S horizon t ht,physicalGlobal_input_eq R horizon t ht]
  exact separation_world_transport s hs G hG swap ω hP hQ _ _
    (separation_histories s hs G hG swap ω hP hQ hb hW) t i

theorem separation_pulses
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Contents) :
    (S).pulse t i=(R).pulse t (separationPermutation swap i) := by
  rw [physicalGlobal_pulse_eq S horizon t ht i,
    physicalGlobal_pulse_eq R horizon t ht (separationPermutation swap i)]
  exact historyPermuted_pulse (separationPermutation swap) _ _
    (separation_histories s hs G hG swap ω hP hQ hb hW true) _ t i


theorem separation_gain
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) :
    actualGain S t=actualGain R t := by
  have hu := separation_inputs s hs G hG swap ω hP hQ hb hW t ht primary
  rw [separation_primary] at hu
  have hr : (mind s).drift.reward ((S).input t)=(mind s).drift.reward ((R).input t) := by
    rw [instance_reward_primary,instance_reward_primary]
    apply congrArg (mind s).delivery
    funext i
    have hi : i.val=primary := by
      simpa only [mind,RationalMind.toInstance,data,Finset.mem_singleton] using i.property
    simpa only [hi] using hu
  unfold actualGain
  change (mind s).drift.gain (fun a b ↦
    |assembledResidual (mind s).drift ((S).input t) ((S).state t) a b|)=
    (mind s).drift.gain (fun a b ↦
      |assembledResidual (mind s).drift ((R).input t) ((R).state t) a b|)
  rw [separation_state_path s hs G hG swap ω hP hQ hb hW t ht,
    transported_residual (separationPermutation swap) (mind s).drift _ _ hr]

theorem separation_receiver_loss
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Contents) :
    ProjectedHistory.loss S i t=ProjectedHistory.loss R (separationPermutation swap i) t := by
  change actualGain S t * (((1/2:ℚ):ℝ)*mindActivity ((S).state t) i)=
    actualGain R t * (((1/2:ℚ):ℝ)*mindActivity ((R).state t) (separationPermutation swap i))
  rw [separation_gain s hs G hG swap ω hP hQ hb hW t ht,
    separation_state_path s hs G hG swap ω hP hQ hb hW t ht,ContentPermutation.activity]

theorem separation_presence
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Contents) :
    (S).p t i=(R).p t (separationPermutation swap i) := by
  change (mind s).drift.presence (mindTrace ((S).state t) i)=
    (mind s).drift.presence (mindTrace ((R).state t) (separationPermutation swap i))
  rw [separation_state_path s hs G hG swap ω hP hQ hb hW t ht,ContentPermutation.trace]


theorem separation_event_observations
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) :
    (S).v t event 0 ()=(R).v t event 0 () ∧
      (S).x t event-(S).x t rival=(R).x t event-(R).x t rival := by
  have he : separationPermutation swap event=event := by
    cases swap <;> norm_num
      [separationPermutation,event,original,replacement,cue,source,Equiv.swap_apply_def]
  have hr : separationPermutation swap rival=rival := by
    cases swap <;> norm_num
      [separationPermutation,rival,original,replacement,cue,source,Equiv.swap_apply_def]
  have hp := separation_state_path s hs G hG swap ω hP hQ hb hW t ht
  constructor
  · change mindValue ((S).state t) event 0 ()=mindValue ((R).state t) event 0 ()
    rw [hp,ContentPermutation.value,he]
  · change mindActivity ((S).state t) event-mindActivity ((S).state t) rival=
      mindActivity ((R).state t) event-mindActivity ((R).state t) rival
    rw [hp,ContentPermutation.activity,ContentPermutation.activity,he,hr]
end
end MindFormal.RetellingSeparation
