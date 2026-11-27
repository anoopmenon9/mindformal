/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftJoin

/-! The translated causal rule retains the actual strict preparatory
record and the original external randomness, jointly in proposed histories. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

def joinedAt (s : ℝ≥0) (h : ActionHistories A N) (ω : Ω) : ActionHistories A N :=
  fun a ↦ ⟨joinHistory s (actionPast s (r.records s ω a false).val) (h a).val,
    joinHistory_strict_valid s s.coe_nonneg _ _
      (actionPast_chronological (r.records s ω a false).property s) (h a).property
      (fun k i hi ↦ by
        rw [strictPast_occupied s _ hi]
        exact ((strictPast_slot s _ k i).mp hi).1)
      (fun k i hi ↦ (h a).property.1 k i hi)⟩

theorem joinedAt_measurable (s H : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (ActionHistories A N)).prod (ℱ (s + H))]
      (fun p : ActionHistories A N × Ω ↦ joinedAt r s p.1 p.2) := by
  let prepRec := r.records s
  have hr : Measurable[ℱ (s + H)] prepRec :=
    (r.measurable_records s).mono (ℱ.mono le_self_add) le_rfl
  let : MeasurableSpace Ω := ℱ (s + H)
  apply Measurable.of_eval
  intro a
  apply Measurable.subtype_mk
  have hp : Measurable (fun p : ActionHistories A N × Ω ↦
      actionPast s (prepRec p.2 a false).val) :=
    actionPast_measurable.comp (measurable_const.prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply a).comp (hr.comp measurable_snd)))))
  exact joinHistory_measurable.comp ((measurable_const.prodMk hp).prodMk
    (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_fst)))

def receiptsTransport {ℱ' : Filtration ℝ≥0 mΩ} (he : ℱ = ℱ')
    (W : r.CausalReceipts) : (observedTransport he r).CausalReceipts := by
  cases he
  exact W

def cutDetReceipts (W : r.CausalReceipts) (s : ℝ≥0) :
    (cutObserved r (isStoppingTime_const ℱ s)).CausalReceipts where
  emit := cutEmit r W (fun _ ↦ s)
  progressive := by
    intro H
    rw [elapsed_cut_filtration]
    let joined := joinedAt r s
    have hjoined := joinedAt_measurable r s H
    have hprog := W.progressive (s + H)
    let : MeasurableSpace Ω := ℱ (s + H)
    have ht : Measurable (fun p : Iic H × (ActionHistories A N × Ω) ↦
        (⟨s + p.1, show s + p.1 ≤ s + H from add_le_add le_rfl p.1.property⟩ : Iic (s + H))) :=
      (measurable_const.add (measurable_subtype_coe.comp measurable_fst)).subtype_mk
    have hj : Measurable (fun p : Iic H × (ActionHistories A N × Ω) ↦
        joined p.2.1 p.2.2) := hjoined.comp measurable_snd
    have hm := hprog.comp (ht.prodMk (hj.prodMk measurable_snd.snd))
    convert hm using 1 <;> try rfl
    funext p
    unfold cutEmit
    congr 1
    funext a
    exact joinHistory_past s p.1 _ _
  actual := cut_world_actual r W (isStoppingTime_const ℱ s)

def elapsedReceipts (W : r.CausalReceipts) (s : ℝ≥0) :
    (elapsedObserved r s).CausalReceipts :=
  receiptsTransport _ (elapsed_cut_filtration s) (cutDetReceipts r W s)

end
end MindFormal.A716RecallConsumers
