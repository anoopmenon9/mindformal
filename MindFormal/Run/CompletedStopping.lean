import MindFormal.Run.CompletedKernel
import MindFormal.Run.ResidualHorizon
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "E" => W.group admission constant complete start
local notation "P" => W.program admission constant complete start

omit [Fintype A] [Nonempty A] in
/-- The actual segment's primitive data restrict to the same segment
on a shorter horizon, for every current state and every source path. -/
theorem program_residual_prefix (H t : ℝ≥0) (ht : t ≤ H) (x : (P H).State)
    (w : J ⊕ W.world.Private → C(ℝ≥0, ℝ)) :
    ((P H).residual (x,w)).prefix ⟨t, t.coe_nonneg, ht⟩ = (P t).residual (x,w) := rfl

/-- With the entering state fixed, the residual native records through
H are measurable in the original ground's information at H. The input
program sees stopped sources, and physical/event measurability is derived
from primitive solver data, including retained pulses and releases. -/
theorem fixedState_history_adapted (H : ℝ≥0) (x : (P H).State) :
    Measurable[G.filtration H]
      (fun ω ↦ ((P H).residual (x,W.world.sources ω)).history) := by
  let program := P H
  let D := fun ω ↦ program.residual (x,W.world.sources ω)
  let V : GroupEquationWorld I G :=
    { W.world with initial := fun _ ↦ x.2, initial_measurable := measurable_const }
  have hV := fun a ↦ V.progressive complete H a
  have hsrc (j : J) (t : ℝ≥0) (ht : t ≤ H) : Measurable[G.filtration H]
      (fun ω ↦ W.world.sources ω (.inl j) t) :=
    (W.world.sourceLaw.continuousSources_adapted complete (.inl j) t).mono
      (G.filtration.mono ht) le_rfl
  let : MeasurableSpace Ω := G.filtration H
  have hs (a : A) : Measurable
      (fun ω ↦ ((D ω).equations.member a).start.val) := by
    change Measurable (fun _ : Ω ↦ (x.1 a).1.val)
    exact measurable_const
  have hw (a : A) : Measurable
      (fun ω ↦ ((D ω).equations.member a).driver) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ fun j _ ↦
      ((hsrc j ⟨t, t.property.1⟩ t.property.2).sub (hsrc j 0 bot_le)).const_mul _
  have hu (a : A) : Measurable
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime (H : ℝ) ↦ (D p.1.1).input p.1.2 a p.2) := by
    let f := fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime (H : ℝ) ↦ ((p.1.1, fun b ↦ p.1.2 (b,false)),p.2)
    have hf : Measurable f :=
      (measurable_fst.fst.prodMk (Measurable.of_eval fun b ↦
        (measurable_pi_apply (b,false)).comp measurable_fst.snd)).prodMk measurable_snd
    convert (hV a).comp hf using 1
    funext p
    rw [ResidualGroupData.input, physical_group_input, max_eq_left p.2.property.1]
    rfl
  have hpulse (a : A) : Measurable (fun ω ↦ (D ω).pulseRemaining a) := by
    change Measurable (fun _ : Ω ↦ (x.1 a).2.1)
    exact measurable_const
  have hrelease (c : A × Bool) : Measurable (fun ω ↦ (D ω).releaseRemaining c) := by
    change Measurable (fun _ : Ω ↦ (x.1 c.1).2.2 c.2)
    exact measurable_const
  have hr := residual_group_response_measurable D H.coe_nonneg
    program.data program.regular (fun _ _ ↦ rfl) program.pause (fun _ _ ↦ rfl)
    hs hw hpulse hu
  exact (residual_group_constructed_measurable D hr
    (residual_group_prescribed_records_measurable D H.coe_nonneg
      program.pause program.pause_pos program.guard program.score
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hrelease hr)).1

/-- Before the deadline, completion has occurred exactly when the
shorter residual record contains the first native act. Horizon agreement
is proved from the reflected equation and residual uniqueness. -/
theorem firstCompletion_le_iff_short (H t : ℝ≥0) (ht : t < H)
    (x : (P H).State) (w : J ⊕ W.world.Private → C(ℝ≥0, ℝ)) (c : A × Bool) :
    (P H).firstCompletion c (x,w) ≤ t ↔
      ((((P t).residual (x,w)).history c).val.val 0).2 ≠ Sum.inr () := by
  let D := (P H).residual (x,w)
  let F := (P t).residual (x,w)
  have he := residual_group_horizon_records D ⟨t, t.coe_nonneg, ht.le⟩ c 0
  rw [W.program_residual_prefix admission constant complete start H t ht.le x w] at he
  change ((F.observe F.path c).search 0).event =
    censorNativeEvent (t : ℝ) ((D.observe D.path c).search 0).event at he
  have hD := (residual_group_full_solution D).2 c
  have hF := (residual_group_full_solution F).2 c
  change (if ((D.history c).val.val 0).2 = Sum.inr () then (H : ℝ).toNNReal
    else min (H : ℝ).toNNReal ((D.history c).val.val 0).1.toNNReal) ≤ t ↔ _
  rw [hD, hF]
  simp only [nativeActionHistory, he, Real.toNNReal_coe]
  cases ev : ((D.observe D.path c).search 0).event with
  | none => simp [censorNativeEvent, emptyActionSlot, not_le_of_gt ht]
  | some p =>
    simp only [censorNativeEvent, Sum.inl_ne_inr, ite_false]
    by_cases hp : p.1 ≤ (t : ℝ)
    · simp only [hp, ite_true, ne_eq, Sum.inl_ne_inr, not_false_eq_true, iff_true]
      exact (min_le_right _ _).trans (Real.toNNReal_le_iff_le_coe.mpr hp)
    · simp only [hp, ite_false, emptyActionSlot, ne_eq, not_true_eq_false, iff_false]
      exact not_le.mpr (lt_min ht (Real.lt_toNNReal_iff_coe_lt.mpr (lt_of_not_ge hp)))

/-- For every entering state, the first-act/deadline read on the
ground's own fresh sources is a stopping time of that same ground. -/
theorem fixedState_firstCompletion_stopping (H : ℝ≥0) (x : (P H).State) (c : A × Bool) :
    IsStoppingTime G.filtration
      (fun ω ↦ ((P H).firstCompletion c (x,W.world.sources ω) : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : H ≤ t
  · have he : {ω | ((P H).firstCompletion c (x,W.world.sources ω) : WithTop ℝ≥0) ≤ t} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, WithTop.coe_le_coe]
      exact ((P H).firstCompletion_le c _).trans (by simpa using ht)
    rw [he]
    exact MeasurableSet.univ
  · have hlt := lt_of_not_ge ht
    have hh := W.fixedState_history_adapted admission constant complete start t x
    have hm : Measurable[G.filtration t] (fun ω ↦
        ((((P t).residual (x,W.world.sources ω)).history c).val.val 0).2) :=
      ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp ((measurable_pi_apply c).comp hh)))).snd
    convert (measurableSet_eq_fun hm measurable_const).compl using 1
    · ext ω
      simpa only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_compl_iff] using
        W.firstCompletion_le_iff_short admission constant complete start H t hlt x
          (W.world.sources ω) c

/-- Every finite all-participant completion is a bounded stopping time
for a fixed entering state; no invariant law or state moment is needed. -/
theorem fixedState_completion_stopping (H : ℝ≥0) (participants : List A) (x : (P H).State) :
    IsStoppingTime G.filtration
      (fun ω ↦ ((P H).completionDuration participants (x,W.world.sources ω) : WithTop ℝ≥0)) := by
  induction participants with
  | nil => exact isStoppingTime_const _ 0
  | cons a rest ih =>
    simpa only [CurrentSegmentProgram.completionDuration, WithTop.coe_max] using
      (W.fixedState_firstCompletion_stopping admission constant complete start H x (a,false)).max ih

/-- Every state-selected menu completion is a bounded stopping time
with the entering state fixed. A selected idle length is constant, and a
selected native list uses the original fixed-list proof without copying it. -/
theorem fixedState_step_stopping (H : ℝ≥0)
    (menu : CompletionMenu (P H).State A (H : ℝ)) (x : (P H).State) :
    IsStoppingTime G.filtration (fun ω ↦
      ((P H).stepDuration menu (x,W.world.sources ω) : WithTop ℝ≥0)) := by
  dsimp only [CurrentSegmentProgram.stepDuration]
  cases menu.choice x with
  | none => exact isStoppingTime_const G.filtration (menu.idle x)
  | some k =>
    exact W.fixedState_completion_stopping admission constant complete start
      H menu.lists[k] x

end HomogeneousGroupWorld
end
end MindFormal
