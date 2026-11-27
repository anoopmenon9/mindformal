import MindFormal.Run.BrownianCurrentSegment
import MindFormal.Tools.DurationOccupation
set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

namespace CurrentSegmentProgram

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

/-- A concrete completion instrument: the first event of a declared native
clock, or the segment deadline if that clock defers. It reads the constructed
record, not a supplied event time. A zero-time event gives zero duration. -/
def firstCompletion (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) (p : P.State × Source) : ℝ≥0 :=
  if (((P.residual p).history c).val.val 0).2 = Sum.inr () then H.toNNReal
  else min H.toNNReal ((((P.residual p).history c).val.val 0).1.toNNReal)

/-- This native completion is measurable in entering state and own source. -/
theorem firstCompletion_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) : Measurable (P.firstCompletion c) := by
  have hm : Measurable (fun p : P.State × Source ↦ ((P.residual p).history c).val.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp P.constructed_measurable.1)))
  exact Measurable.ite (measurableSet_eq_fun hm.snd measurable_const) measurable_const
    (measurable_const.min hm.fst.real_toNNReal)

/-- Every realized completion is within its declared finite deadline. -/
theorem firstCompletion_le (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) (p : P.State × Source) : P.firstCompletion c p ≤ H.toNNReal := by
  unfold firstCompletion
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- An actual first native event, including an event exactly at the
deadline, is the completion time. The cap cannot alter a native event. -/
theorem firstCompletion_hit (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) (p : P.State × Source) {t : ℝ} {i : Fin (N c.1)}
    (hit : (((P.residual p).flow.schedule (P.residual p).history c).search 0).event =
      some (t, i)) : P.firstCompletion c p = t.toNNReal := by
  let S := (P.residual p).flow.schedule (P.residual p).history c
  have hh := (residual_group_solution (P.residual p)).2 c
  unfold firstCompletion
  rw [hh]
  simp only [nativeActionHistory, hit, Sum.inl_ne_inr, ↓reduceIte]
  exact min_eq_right (Real.toNNReal_le_toNNReal ((S.search 0).attained t i hit).2.1)

/-- If the first native search defers, completion is exactly the deadline. -/
theorem firstCompletion_deferred (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) (p : P.State × Source)
    (defer : (((P.residual p).flow.schedule (P.residual p).history c).search 0).event = none) :
    P.firstCompletion c p = H.toNNReal := by
  unfold firstCompletion
  rw [(residual_group_solution (P.residual p)).2 c]
  simp only [nativeActionHistory, defer, emptyActionSlot, ↓reduceIte]

/-- A clock whose entering release lies beyond the deadline cannot fire
within the segment, whatever the source path or physical observations.
Thus positive-duration completions are not a vacuous instrument condition. -/
theorem firstCompletion_of_pending (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (c : A × Bool) (p : P.State × Source)
    (pending : H < ((p.1.1 c.1).2.2 c.2 : ℝ)) :
    P.firstCompletion c p = H.toNNReal := by
  apply P.firstCompletion_deferred c p
  let D := P.residual p
  let S := D.flow.schedule D.history c
  apply (native_none_iff (S.search 0)).mpr
  intro t ht i
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ht.1
  have hv : (D.observed D.history).IccExtend P.horizon_nonneg t =
      D.observed D.history ⟨t, ht0, ht.2⟩ :=
    Set.IccExtend_val P.horizon_nonneg (D.observed D.history) ⟨t, ht0, ht.2⟩
  change min _ (((D.observed D.history).IccExtend P.horizon_nonneg t).2 -
    (D.releaseRemaining c : ℝ)) < 0
  rw [hv]
  apply lt_of_le_of_lt (min_le_right _ _) _
  change t - ((p.1.1 c.1).2.2 c.2 : ℝ) < 0
  linarith [ht.2]

end CurrentSegmentProgram

namespace BrownianMemorySegment

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
  (admission : ∀ a, InstanceAdmission (I a)) (constant : ∀ a, ConstantInstanceNoise (I a))
  (G : EquationGround Ω J) (complete : CompletedEquationGround G)
  (privateSource : ℝ≥0 → Ω → ℝ)
  (joint : BrownianFiltration G.μ G.filtration
    (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
  (memory : ℝ) (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "P" => program I admission constant G complete privateSource joint memory start
local notation "ν" => sourceLaw I admission constant G complete privateSource joint memory start
local notation "readAt" => stateAt I admission constant G complete privateSource joint memory start

/-- The complete state at the computed native first-event/deadline
completion, including world memory and both remaining clock durations. -/
def completionUpdate (H : ℝ≥0) (c : A × Bool)
    (p : (P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) : (P H).State :=
  readAt H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg ((P H).firstCompletion c p))

/-- The complete random-completion update is measurable. -/
theorem completionUpdate_measurable (H : ℝ≥0) (c : A × Bool) :
    Measurable (completionUpdate I admission constant G complete privateSource joint
      memory start H c) := by
  have ht : Measurable (fun p : (P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ)) ↦
      Set.projIcc 0 (H : ℝ) H.coe_nonneg ((P H).firstCompletion c p)) :=
    continuous_projIcc.measurable.comp
      (measurable_coe_nnreal_real.comp ((P H).firstCompletion_measurable c))
  apply Measurable.prodMk ((P H).mindsAt_measurable.comp (measurable_id.prodMk ht))
  exact measurable_fst.snd.add (continuous_eval.measurable.comp
    (((measurable_pi_apply (Sum.inr ())).comp measurable_snd).prodMk
      (measurable_subtype_coe.comp ht).real_toNNReal))

/-- A computed random-completion kernel on the exact current-coordinate
space. This is an actual native first-event/deadline read of the residual
segment, not yet the conditional transition of the original encounter chain. -/
def completionKernel (H : ℝ≥0) (c : A × Bool) : Kernel (P H).State (P H).State :=
  ((Kernel.id : Kernel (P H).State (P H).State).prod (Kernel.const (P H).State ν)).map
    (completionUpdate I admission constant G complete privateSource joint memory start H c)

/-- The computed native random-completion kernel is Markov. -/
theorem completionKernel_markov (H : ℝ≥0) (c : A × Bool) :
    IsMarkovKernel (completionKernel I admission constant G complete privateSource joint
      memory start H c) :=
  Kernel.IsMarkovKernel.map _ (completionUpdate_measurable I admission constant G complete
    privateSource joint memory start H c)

/-- Full-state occupation through the actual first native event or deadline,
weighted by duration and normalized by expected duration on the own source.
Its definition does not install an invariant entering distribution. -/
def completionOccupation (H : ℝ≥0) (c : A × Bool) (π : Measure (P H).State) :
    Measure (P H).State :=
  DurationOccupation.occupation (π.prod ν) ((P H).firstCompletion c)
    (fun p ↦ readAt H p.1 (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))

/-- For a probability entering law and positive mean completion duration,
the computed full-state random-duration occupation is a probability. Finite
mean is proved from the deadline; stationarity is not claimed. -/
theorem completionOccupation_probability (H : ℝ≥0) (c : A × Bool)
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (positive : DurationOccupation.mean (π.prod ν) ((P H).firstCompletion c) ≠ 0) :
    IsProbabilityMeasure (completionOccupation I admission constant G complete privateSource joint
      memory start H c π) := by
  apply DurationOccupation.occupation_probability _ ((P H).firstCompletion_measurable c)
    (stateAt_projected_measurable I admission constant G complete privateSource joint
      memory start H) positive
  apply DurationOccupation.mean_ne_top _ _ H
  intro p
  simpa only [Real.toNNReal_coe] using (P H).firstCompletion_le c p

/-- The full-state random-duration occupation integrates each nonnegative
measurable test by its expected native-completion time integral, divided by
mean duration. There is no stationarity or finite-test-moment premise. -/
theorem completionOccupation_lintegral (H : ℝ≥0) (c : A × Bool) (π : Measure (P H).State)
    (f : (P H).State → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂completionOccupation I admission constant G complete privateSource joint
      memory start H c π =
      (DurationOccupation.mean (π.prod ν) ((P H).firstCompletion c))⁻¹ *
        ∫⁻ p, ∫⁻ t in Ico 0 ((P H).firstCompletion c p : ℝ),
          f (readAt H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume ∂(π.prod ν) :=
  DurationOccupation.occupation_lintegral _ ((P H).firstCompletion_measurable c)
    (stateAt_projected_measurable I admission constant G complete privateSource joint
      memory start H) f hf

end BrownianMemorySegment
end
end MindFormal
