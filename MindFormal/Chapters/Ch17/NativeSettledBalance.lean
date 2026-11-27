import MindFormal.Run.CompletedNativeBalance
import MindFormal.Run.SettledLedger
import MindFormal.Run.CompletedTraceBalance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
  (H : ℝ≥0)
  (participants : CompletionMenu (W.program admission constant complete start H).State A (H : ℝ))
  (π : Measure (W.program admission constant complete start H).State) [IsProbabilityMeasure π]
  (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
  (positive : DurationOccupation.mean ((π.prod
    (W.group admission constant complete start).freshLaw))
      ((W.program admission constant complete start H).stepDuration participants) ≠ 0)
local notation "E" => W.group admission constant complete start
local notation "P" => W.program admission constant complete start H
local notation "μ" => W.completedOccupation admission constant complete start H participants π
local notation "timeRead" => W.completedTimeRead admission constant complete start H participants π
local notation "push" => W.completedPush admission constant complete start H participants
local notation "pushRate" => W.completedPushRate admission constant complete start H participants π
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E
include invariant positive

/-- OM1.2 activity: ν times mean activity minus mean target is the mean
ordinary-floor push per unit time, which is nonnegative. The displayed
incoming, occupation and push moments are precisely the entry's holds. -/
theorem completed_activity_occupation_balance (a : A) (i : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindActivity (p.1.1 a).1.val i) (π.prod (E).freshLaw))
    (hx : Integrable (fun z ↦ mindActivity (z.1 a).1.val i) μ)
    (hT : Integrable (fun z ↦ W.currentTarget z a i) μ)
    (hp : Integrable (push a (.inr (.inl i))) (π.prod (E).freshLaw)) :
    (I a).activity.ν * ((∫ z, mindActivity (z.1 a).1.val i ∂μ) -
      ∫ z, W.currentTarget z a i ∂μ) = pushRate a (.inr (.inl i)) ∧
      0 ≤ pushRate a (.inr (.inl i)) := by
  have hf : Integrable (fun z ↦ W.currentDrift z a (.inr (.inl i))) μ :=
    (hT.sub hx).const_mul _
  have he := W.completed_drift_occupation_balance admission constant complete start H participants
    π invariant positive a (.inr (.inl i)) h0 hf hp
  simp_rw [W.currentDrift_activity] at he
  rw [integral_const_mul, integral_sub hT hx] at he
  exact ⟨by linarith, W.completedPushRate_nonnegative admission constant complete start
    H participants π a (.inr (.inl i))⟩

/-- OM1.2 activity in expected native time integrals, before normalization;
the right side is the actual mean regulator, with its sign retained. -/
theorem completed_activity_time_balance (a : A) (i : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindActivity (p.1.1 a).1.val i) (π.prod (E).freshLaw))
    (hx : Integrable (fun z ↦ mindActivity (z.1 a).1.val i) μ)
    (hT : Integrable (fun z ↦ W.currentTarget z a i) μ)
    (hp : Integrable (push a (.inr (.inl i))) (π.prod (E).freshLaw)) :
    (I a).activity.ν * (timeRead (fun z ↦ mindActivity (z.1 a).1.val i) -
      timeRead (fun z ↦ W.currentTarget z a i)) =
        (∫ p, push a (.inr (.inl i)) p ∂(π.prod (E).freshLaw)) ∧
      0 ≤ ∫ p, push a (.inr (.inl i)) p ∂(π.prod (E).freshLaw) := by
  have he := (W.completed_activity_occupation_balance admission constant complete start H
    participants π invariant positive a i h0 hx hT hp).1
  have hmean := W.completedMean_positive admission constant complete start H participants π positive
  refine ⟨?_, integral_nonneg (W.completedPush_nonnegative admission constant complete start
    H participants a (.inr (.inl i)))⟩
  rw [W.completedTimeRead_eq admission constant complete start H participants π positive _ hx,
    W.completedTimeRead_eq admission constant complete start H participants π positive _ hT]
  rw [← mul_sub, mul_left_comm, he, completedPushRate, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt hmean), one_mul]

/-- OM1.2 relation: both writers balance with the original surprise gain
inside each expectation. The diagonal, sender presence and full prediction
error remain; there is no factorization into separate means. -/
theorem completed_relation_occupation_balance (a : A) (i j : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindRelation (p.1.1 a).1.val i j) (π.prod (E).freshLaw))
    (hW : Integrable (fun z ↦ W.weightedRelation z a i j) μ)
    (hC : Integrable (fun z ↦ W.weightedPresence z a i j) μ)
    (hE : Integrable (fun z ↦ W.weightedPredictionError z a i j) μ) :
    (∫ z, W.weightedRelation z a i j ∂μ) =
      (∫ z, W.weightedPresence z a i j ∂μ) +
        (1 - (I a).β) / (I a).β * (∫ z, W.weightedPredictionError z a i j ∂μ) := by
  have hf : Integrable (fun z ↦ W.currentDrift z a (.inl (i,j))) μ := by
    simp_rw [W.currentDrift_relation]
    exact (hE.const_mul _).add ((hC.sub hW).const_mul _)
  have hp : Integrable (push a (.inl (i,j))) (π.prod (E).freshLaw) := by
    change Integrable (fun _ ↦ (0 : ℝ)) (π.prod (E).freshLaw)
    exact integrable_zero _ _ _
  have he := W.completed_drift_occupation_balance admission constant complete start H participants
    π invariant positive a (.inl (i,j)) h0 hf hp
  simp only [completedPushRate, completedPush, ResidualGroupData.push, mindFloor,
    Sum.elim_inl, Bool.false_eq_true, ite_false, integral_zero, mul_zero, add_zero] at he
  simp_rw [W.currentDrift_relation] at he
  have hadd := integral_add (hE.const_mul (1 - (I a).β)) ((hC.sub hW).const_mul (I a).β)
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_const_mul,
    integral_const_mul, integral_sub hC hW] at he
  have hb := ne_of_gt (admission a).binding_positive
  have hfraction : (∫ z, W.weightedRelation z a i j ∂μ) -
      (∫ z, W.weightedPresence z a i j ∂μ) =
      ((1 - (I a).β) * (∫ z, W.weightedPredictionError z a i j ∂μ)) / (I a).β :=
    (eq_div_iff hb).mpr (by nlinarith [he])
  calc
    _ = (∫ z, W.weightedPresence z a i j ∂μ) +
        ((1 - (I a).β) * (∫ z, W.weightedPredictionError z a i j ∂μ)) / (I a).β := by
      linarith [hfraction]
    _ = _ := by ring

/-- The same gain-weighted relation equality in expected time integrals
through native completion, with every original writer and moment retained. -/
theorem completed_relation_time_balance (a : A) (i j : Fin (N a))
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindRelation (p.1.1 a).1.val i j) (π.prod (E).freshLaw))
    (hW : Integrable (fun z ↦ W.weightedRelation z a i j) μ)
    (hC : Integrable (fun z ↦ W.weightedPresence z a i j) μ)
    (hE : Integrable (fun z ↦ W.weightedPredictionError z a i j) μ) :
    timeRead (fun z ↦ W.weightedRelation z a i j) =
      timeRead (fun z ↦ W.weightedPresence z a i j) +
        (1 - (I a).β) / (I a).β * timeRead (fun z ↦ W.weightedPredictionError z a i j) := by
  rw [W.completedTimeRead_eq admission constant complete start H participants π positive _ hW,
    W.completedTimeRead_eq admission constant complete start H participants π positive _ hC,
    W.completedTimeRead_eq admission constant complete start H participants π positive _ hE,
    W.completed_relation_occupation_balance admission constant complete start H participants π
      invariant positive a i j h0 hW hC hE]
  ring

/-- OM1.2 value: every kind and horizon has its own zero occupation mean
of the presence-weighted transformed complete residual, with η retained. -/
theorem completed_value_occupation_balance (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a)
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindValue (p.1.1 a).1.val i b t) (π.prod (E).freshLaw))
    (hf : Integrable (fun z ↦ W.currentValueWriter z a i b t) μ) :
    (∫ z, W.currentValueWriter z a i b t ∂μ) = 0 := by
  have hp : Integrable (push a (.inr (.inr (.inl (i,b,t))))) (π.prod (E).freshLaw) := by
    change Integrable (fun _ ↦ (0 : ℝ)) (π.prod (E).freshLaw)
    exact integrable_zero _ _ _
  have he := W.completed_drift_occupation_balance admission constant complete start H participants
    π invariant positive a (.inr (.inr (.inl (i,b,t)))) h0 hf hp
  simpa only [completedPushRate, completedPush, ResidualGroupData.push, mindFloor,
    Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ite_false, integral_zero, mul_zero, add_zero,
    W.currentDrift_value] using he

/-- Each original value kind and horizon separately balances in expected
native time integrals as well as in the duration occupation. -/
theorem completed_value_time_balance (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a)
    (h0 : Integrable (fun p : (P).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindValue (p.1.1 a).1.val i b t) (π.prod (E).freshLaw))
    (hf : Integrable (fun z ↦ W.currentValueWriter z a i b t) μ) :
    timeRead (fun z ↦ W.currentValueWriter z a i b t) = 0 := by
  rw [W.completedTimeRead_eq admission constant complete start H participants π positive _ hf,
    W.completed_value_occupation_balance admission constant complete start H participants π
      invariant positive a i b t h0 hf, mul_zero]

end HomogeneousGroupWorld
end
end MindFormal
