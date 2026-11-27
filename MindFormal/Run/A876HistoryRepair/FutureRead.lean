import MindFormal.Run.A876HistoryRepair.ClockLate
import MindFormal.Run.A876HistoryRepair.ClockGroup

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

abbrev ClockContinuation :=
  (ℝ≥0 → Unit → PhysicalState 2 2 Unit Unit) ×
    (ℝ≥0 → FiniteClocks.Histories (Unit × Bool) (fun _ ↦ 2)) ×
      (ℝ≥0 → Unit → Fin 2 → ℝ)

/-- A fresh post-cut action: slot one is the second action, and the
cutoff lies strictly between the two actual second-event times. -/
def clockRecordRead (h : FiniteActionHistory (Fin 2)) : ℝ :=
  if (h.val 1).2 = Sum.inl (0 : Fin 2) ∧ (h.val 1).1 < 109/24 then 1 else 0

theorem clockRecordRead_measurable : Measurable clockRecordRead := by
  have hs : Measurable (fun h : FiniteActionHistory (Fin 2) ↦ h.val 1) :=
    (measurable_pi_apply 1).comp measurable_subtype_coe
  exact Measurable.ite
    ((measurableSet_eq_fun hs.snd measurable_const).inter
      (measurableSet_lt hs.fst measurable_const)) measurable_const measurable_const

def clockFutureRead (y : ClockContinuation) : ℝ :=
  clockRecordRead ((y.2.1 4 ((),false)).val)

theorem clockFutureRead_measurable : Measurable clockFutureRead :=
  clockRecordRead_measurable.comp (measurable_subtype_coe.comp
    ((measurable_pi_apply ((),false)).comp
      ((measurable_pi_apply (4:ℝ≥0)).comp measurable_snd.fst)))

theorem clockFutureRead_bounds (y : ClockContinuation) :
    0 ≤ clockFutureRead y ∧ clockFutureRead y ≤ 1 := by
  unfold clockFutureRead clockRecordRead
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The specified measurable future record equals the preparation bit on
the original constructed experiment. Both actual histories are identified
with the restart construction; their second events are proved from III/IV/V. -/
theorem clock_actual_future_read (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ,
      clockFutureRead ((clockGroup G hG bit hm).actualContinuation (fun _ ↦ 1) ω) =
        if bit ω then 1 else 0 := by
  filter_upwards [clock_group_identification G hG bit hm,
    clock_native_second_events G hG bit hm] with ω hh he
  have hhist := congrArg (fun h : ClockHistories 2 ↦ (h false).val) (hh 5).1
  change ((((clockGroup G hG bit hm).data.globalData ω).toFinite 5).history
      ((),false)).val = _ at hhist
  change clockRecordRead
    ((((clockGroup G hG bit hm).data.globalData ω).toFinite (1+4)).history
      ((),false)).val = _
  rw [show (1:ℝ≥0)+4 = 5 by norm_num]
  rw [hhist,clock_history_native]
  unfold clockRecordRead nativeActionHistory
  dsimp only
  have hsecond : (((clockRun G hG bit hm ω).native ((5:ℝ≥0):ℝ) false).search 1).event =
      some (clockFirst (bit ω)+4,0) := by simpa using (he false).1
  simp only [hsecond]
  cases bit ω <;> norm_num [clockFirst]

/-- Same admitted mind, sources and causal program, with a declared
initial world preparation. The computed transition kernel is common to all
preparations; initial memory enters its actual retained-state argument. -/
theorem clock_kernel_same_program (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (a b : Ω → Bool)
    (ha : Measurable[G.filtration 0] a) (hb : Measurable[G.filtration 0] b) :
    (clockGroup G hG a ha).continuationKernel =
      (clockGroup G hG b hb).continuationKernel := rfl

/-- Conditional future probabilities are computed on the actual stopped
histories. No conditional-law inequality or chosen successful history is a
premise: the measurable future event has probability zero or one by III/IV/V. -/
theorem clock_conditional_read (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (b : Bool) :
    ∀ᵐ ω ∂G.μ,
      (∫ y, clockFutureRead y ∂(clockGroup G hG (fun _ ↦ b) measurable_const).continuationKernel
        ((clockGroup G hG (fun _ ↦ b) measurable_const).sourceState (fun _ ↦ 1) ω)) =
          if b then 1 else 0 := by
  have := G.probability
  let E := clockGroup G hG (fun _ ↦ b) measurable_const
  have he : (fun ω ↦ clockFutureRead (E.actualContinuation (fun _ ↦ 1) ω)) =ᵐ[G.μ]
      (fun _ ↦ if b then (1:ℝ) else 0) :=
    clock_actual_future_read G hG (fun _ ↦ b) measurable_const
  have hi : Integrable (fun ω ↦ clockFutureRead (E.actualContinuation (fun _ ↦ 1) ω)) G.μ :=
    (integrable_const (if b then (1:ℝ) else 0)).congr he.symm
  have hr := (admittedGroup_restart_kernel E (isStoppingTime_const G.filtration 1)
    clockFutureRead clockFutureRead_measurable hi).2
  have hc := condExp_congr_ae (m := (isStoppingTime_const G.filtration (1:ℝ≥0)).measurableSpace) he
  rw [condExp_const (isStoppingTime_const G.filtration (1:ℝ≥0)).measurableSpace_le] at hc
  exact hr.symm.trans hc

theorem clock_group_full_match (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (a b : Ω → Bool)
    (ha : Measurable[G.filtration 0] a) (hb : Measurable[G.filtration 0] b) :
    ∀ᵐ ω ∂G.μ,
      ((clockGroup G hG a ha).data.globalData ω).path () 1 =
        ((clockGroup G hG b hb).data.globalData ω).path () 1 := by
  filter_upwards [clock_group_path G hG a ha,clock_group_path G hG b hb,
    clock_native_full_match G hG a b ha hb] with ω hA hB hm
  rw [hA 1,hB 1]
  apply Subtype.ext
  change ((clockRun G hG a ha ω).path 1).val = ((clockRun G hG b hb ω).path 1).val
  simpa only [PhysicalGlobalData.state,PhysicalGlobalData.realPath,ContinuousMap.coe_mk,
    Real.toNNReal_one] using hm

/-- No kernel through the full physical-state projection works on this
declared preparation family, even almost surely on each realized experiment.
The common complete-history kernel remains valid by the restart theorem. -/
theorem clock_kernel_nonfactor (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ¬ ∃ K : Kernel (PhysicalState 2 2 Unit Unit) ClockContinuation,
      ∀ b : Bool, ∀ᵐ ω ∂G.μ,
        (clockGroup G hG (fun _ ↦ b) measurable_const).continuationKernel
          ((clockGroup G hG (fun _ ↦ b) measurable_const).sourceState (fun _ ↦ 1) ω) =
        K (((clockGroup G hG (fun _ ↦ b) measurable_const).data.globalData ω).path () 1) := by
  have := G.probability
  rintro ⟨K,hK⟩
  have hh := clock_group_full_match G hG (fun _ ↦ false) (fun _ ↦ true)
    measurable_const measurable_const
  have hc : ∀ᵐ ω ∂G.μ, False := by
    filter_upwards [hh,hK false,hK true,clock_conditional_read G hG false,
      clock_conditional_read G hG true] with ω hm hf ht h0 h1
    rw [hf] at h0
    rw [ht,← hm] at h1
    norm_num at h0 h1
    linarith
  simpa using (ae_iff.mp hc)

end
end MindFormal.A876HistoryRepair
