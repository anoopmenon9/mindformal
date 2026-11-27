import MindFormal.Example.A695GamesRoles.PartnerCalendar
import MindFormal.Tools.A695GamesRoles.CalendarMeasure
import MindFormal.Example.A695GamesRoles.PolicyRivals

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory RetainedCalendar
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem free_training_disjoint {epsilon : ℝ} (he : epsilon ∈ Ioc (0:ℝ) (1/2))
    (j k : ℕ) : Disjoint (freeReceipt epsilon epsilon k) (trainingReceipt epsilon j) := by
  apply Set.disjoint_left.mpr
  intro t hk hj
  change freeTime epsilon k+2*epsilon < t ∧ t ≤ freeTime epsilon k+2*epsilon+1 at hk
  change freeTime epsilon j+6 < t ∧ t ≤ freeTime epsilon j+6+duration epsilon at hj
  by_cases hkj : k ≤ j
  · linarith [freeTime_mono he.1 hkj,he.2,hk.2,hj.1]
  · have hh := training_end_before he.1 (by omega : j < k)
    linarith [hk.1,hj.2,he.1]

/-- The exact calendar reward on a training interval contains its actual
two own-action receipts and every other receipt contributes zero. -/
theorem receipts_on_training {epsilon : ℝ} (he : epsilon ∈ Ioc (0:ℝ) (1/2))
    (h : RawHist) (j : Fin 3) {t : ℝ} (ht : t∈trainingReceipt epsilon j.val) (c : Fin 3) :
    receipts epsilon t h c=pairPay h j.val c := by
  have hfree : ∀ k : Fin 4,gate (freeReceipt epsilon epsilon k.val) t=0 := by
    intro k
    have hn : t ∉ freeReceipt epsilon epsilon k.val := fun hk ↦
      Set.disjoint_left.mp (free_training_disjoint he j.val k.val) hk ht
    simp [gate,hn]
  simp only [receipts,hfree,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single j]
  · simp [gate,ht]
  · intro k _ hkj
    have hn : t ∉ trainingReceipt epsilon k.val := fun hk ↦
      Set.disjoint_left.mp (training_disjoint he.1 (Fin.val_ne_of_ne hkj)) hk ht
    simp [gate,hn]
  · simp

theorem past_slot {C : Type*} (h : FiniteActionHistory C) {k : ℕ} {t s : ℝ} {i : C}
    (hr : h.val k=(s,Sum.inl i)) (ht : s < t) :
    (actionPast t h).val k=(s,Sum.inl i) := by simp [actionPast,hr,ht]

/-- Actual labels are read strictly after both own-action exposures.
The training primary component and the complete focal net component are
both evaluated, so equal training returns cannot hide an omitted cost. -/
theorem actual_pair_receipts {epsilon : ℝ} (he : epsilon ∈ Ioc (0:ℝ) (1/2))
    (arm : Bool) (h : RawHist) (j : Fin 3) {f y r t : ℝ}
    (hf : (h 0).val j.val=(f,Sum.inl (policyLabel arm)))
    (hy : (h 1).val (3*j.val+1)=(y,Sum.inl 0))
    (hr : (h 1).val (3*j.val+2)=(r,Sum.inl 1))
    (hft : f ≤ freeTime epsilon j.val+1)
    (hyt : y ≤ freeTime epsilon j.val+2+epsilon/2)
    (hrt : r ≤ freeTime epsilon j.val+4+epsilon/2)
    (ht : t∈trainingReceipt epsilon j.val) :
    receipts epsilon t (fun a ↦ actionPast t (h a)) 2=RetainedEligibility.trainingReward arm ∧
      receipts epsilon t (fun a ↦ actionPast t (h a)) 0-
        receipts epsilon t (fun a ↦ actionPast t (h a)) 1=1 := by
  have htl : freeTime epsilon j.val+6 < t := ht.1
  have hfp := past_slot (h 0) hf (by linarith)
  have hyp := past_slot (h 1) hy (by linarith [he.2])
  have hrp := past_slot (h 1) hr (by linarith [he.2])
  rw [receipts_on_training he _ j ht 2,receipts_on_training he _ j ht 0,
    receipts_on_training he _ j ht 1]
  simp only [pairPay,hfp,hyp,hrp]
  cases arm <;> norm_num [policyLabel,table,label,Feedback.payoff,RetainedEligibility.trainingReward]

end
end MindFormal.A695GamesRoles.Learner
