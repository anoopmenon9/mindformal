import MindFormal.Example.ExaminationEndings.PrimitiveMind
import MindFormal.Example.ExaminationEndings.SmoothDelivery
import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

/-! Same-start candidate pair for 04.34.4/.6. Every actual V act on the horizon
causes a small positive delivery return. Native V records and exact
elementwise actual delivery equality are derived, not supplied. The
separated IV endings and a joint positive-mass enclosure remain open. -/
namespace MindFormal.ExaminationEndings
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

def offeredDelivery (early : Bool) (t : ℝ) : ℝ :=
  if early then earlyDelivery t else lateDelivery t

theorem offeredDelivery_continuous (early : Bool) : Continuous (offeredDelivery early) := by
  cases early
  · exact smooth_deliveries.2.continuous
  · exact smooth_deliveries.1.continuous

theorem offeredDelivery_bounds (early : Bool) (t : ℝ) :
    offeredDelivery early t ∈ Icc (1/10:ℝ) (1/2) := by
  cases early
  · exact (delivery_bounds t).2
  · exact (delivery_bounds t).1

/-- Four bounded return channels cover all acts on the comparison horizon.
Every occupied slot contributes positively; strict-past evaluation excludes
an act from its own simultaneous input. -/
def endingFeedback (h : FiniteActionHistory (Fin 1)) : ℝ :=
  ∑ k : Fin 4, if (h.val k.val).2 = Sum.inr () then 0 else 1/400000000

def endingReturn (t : ℝ) : ℝ :=
  ∑ k : Fin 4, if (k.val:ℝ) < t then 1/400000000 else 0

theorem endingFeedback_bounds (h : FiniteActionHistory (Fin 1)) :
    endingFeedback h ∈ Icc (0:ℝ) (1/100000000) := by
  constructor
  · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  · calc
      _ ≤ ∑ _k : Fin 4, (1/400000000:ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
      _ = _ := by norm_num

def endingReceived (early : Bool) (p : ℝ × FiniteActionHistory (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ offeredDelivery early p.1+endingFeedback p.2

theorem endingReceived_measurable (early : Bool) : Measurable (endingReceived early) := by
  apply Measurable.of_eval
  intro i
  apply ((offeredDelivery_continuous early).measurable.comp measurable_fst).add
  apply Finset.measurable_sum
  intro k _
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 1) ↦ (p.2.val k.val).2) :=
    (((measurable_pi_apply k.val).comp measurable_subtype_coe).comp measurable_snd).snd
  exact Measurable.ite (hl (measurableSet_singleton _)) measurable_const measurable_const

theorem endingReceived_bounds (early : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 1)) (i : Fin 1) :
    endingReceived early (t,h) i ∈ Icc (1/10:ℝ) (1/2+1/100000000) := by
  have hb := offeredDelivery_bounds early t
  have hf := endingFeedback_bounds h
  change _+endingFeedback h ∈ _
  constructor <;> linarith [hb.1,hb.2,hf.1,hf.2]

theorem endingReturn_integrable : IntervalIntegrable endingReturn volume 0 3 := by
  have hk (k : Fin 4) : IntervalIntegrable
      (fun t : ℝ ↦ if (k.val:ℝ)<t then (1/400000000:ℝ) else 0) volume 0 3 := by
    have hi : IntervalIntegrable (fun _ : ℝ ↦ (1/400000000:ℝ)) volume 0 3 :=
      intervalIntegrable_const
    exact ⟨hi.1.indicator measurableSet_Ioi, hi.2.indicator measurableSet_Ioi⟩
  have hsum := (hk 0).add ((hk 1).add ((hk 2).add (hk 3)))
  have he : endingReturn = fun t : ℝ ↦
      (if 0<t then (1/400000000:ℝ) else 0)+
      ((if 1<t then (1/400000000:ℝ) else 0)+
      ((if 2<t then (1/400000000:ℝ) else 0)+
        (if 3<t then (1/400000000:ℝ) else 0))) := by
    funext t
    norm_num [endingReturn,Fin.sum_univ_succ]
  rw [he]
  simpa using hsum

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
  {a m noise : ℝ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < noise)
  {Ω : Type*} [MeasurableSpace Ω]

def endingWorld (G : EquationGround Ω Unit) (early : Bool) :
    ConstructedWorld (endingMind hν hlam a m noise) G where
  world := fun t h _ ↦ endingReceived early (t,h)
  causal := {
    joint := (endingReceived_measurable early).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (endingReceived_measurable early).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1, by norm_num, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr fun i ↦ by
          change ‖endingReceived early (t,actionPast t h) i‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (by
            have hb := (endingReceived_bounds early t (actionPast t h) i).1
            linarith)]
          have hb := (endingReceived_bounds early t (actionPast t h) i).2
          linarith⟩ }
  nonnegative := fun _ h _ t _ i ↦ by
    change 0 ≤ endingReceived early (t,actionPast t h) i
    have hb := (endingReceived_bounds early t (actionPast t h) i).1
    linarith
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def endingExperiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (early : Bool) : StateExperiment Ω 1 2 Unit Unit Unit where
  mind := endingMind hν hlam a m noise
  admission := endingMind_admission hν hlam ha hm hn
  ground := G
  completed := hG
  world := endingWorld hν hlam G early
  start := ⟨fun _ ↦ endingStart, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 3
  radius := 20
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1/100000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ noise
  bound_pos := fun _ ↦ hn
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [endingMind, endingData, RationalMind.toInstance, sq_nonneg]

theorem ending_pair_same_mind_start (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) :
    let E₁ := endingExperiment hν hlam ha hm hn G hG true
    let E₂ := endingExperiment hν hlam ha hm hn G hG false
    E₁.mind = E₂.mind ∧ E₁.ground = E₂.ground ∧
      ∀ ω, E₁.start.state ω = E₂.start.state ω := by
  exact ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Every V event occurs at its native release. Qualification is
proved on the whole physical state domain, so no earlier act is hidden. -/
theorem ending_output_schedule (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (early : Bool) (ω : Ω) (H : ℝ≥0) :
    ∀ k : ℕ, (k:ℝ) ≤ H →
      (((endingExperiment hν hlam ha hm hn G hG early).supportHistory ω).native H false
        |>.search k).event = some ((k:ℝ),0) := by
  let E := endingExperiment hν hlam ha hm hn G hG early
  let S := (E.supportHistory ω).native H false
  have hs := native_schedule_held S 0 (fun k _ _ ↦ ⟨
    endingMind_output_qualifies hν hlam ha m noise ((E.supportHistory ω).realPath _),
    fun j hj ↦ False.elim (hj (Subsingleton.elim j 0))⟩)
  have hp : (E.supportHistory ω).pause false = (1:ℝ) := by
    change ((endingData ν lam).pause false:ℝ) = 1
    norm_num [endingData]
  simpa only [hp, mul_one] using hs

theorem ending_initial_output (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (early : Bool) (ω : Ω) (H : ℝ≥0) :
    (endingExperiment hν hlam ha hm hn G hG early).supportRecord H false 0 ω =
      (0,Sum.inl 0) := by
  apply (StateExperiment.support_record_event_iff _ H false 0 ω 0 0).mpr
  simpa using ending_output_schedule hν hlam ha hm hn G hG early ω H 0
    (by simp)

/-- The complete action consequence is uniformly bounded on every
strict past. This comparison does not assume either realized act record. -/
theorem ending_input_error (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (early : Bool) (ω : Ω)
    (hω : (endingExperiment hν hlam ha hm hn G hG early).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    |((endingExperiment hν hlam ha hm hn G hG early).supportHistory ω).input t 0-
      offeredDelivery early t| ≤ 1/100000000 := by
  let E := endingExperiment hν hlam ha hm hn G hG early
  let H : ℝ≥0 := ⟨t,ht⟩
  have hi := constructed_input_formula E.own.data.toPhysicalNoiseData H ω
  rw [ite_eq_left hω] at hi
  change (E.supportHistory ω).input t = strictPastInput E.world.world t
    (((E.supportHistory ω).toFinite H).coupledHistory false).val ω at hi
  rw [hi]
  change |offeredDelivery early t+
    endingFeedback (actionPast t (((E.supportHistory ω).toFinite H).coupledHistory false).val)-
      offeredDelivery early t| ≤ _
  rw [add_sub_cancel_left, abs_of_nonneg (endingFeedback_bounds _).1]
  exact (endingFeedback_bounds _).2

/-- Each actual occupied strict-past slot contributes its bounded return.
The native schedule supplies all slots; no external act calendar is assumed. -/
theorem ending_actual_delivery (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (early : Bool) (ω : Ω)
    (hω : (endingExperiment hν hlam ha hm hn G hG early).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) (b : Fin 2) :
    let E := endingExperiment hν hlam ha hm hn G hG early
    (E.supportHistory ω).data.reward ((E.supportHistory ω).input t) b =
      offeredDelivery early t+endingReturn t := by
  let E := endingExperiment hν hlam ha hm hn G hG early
  let Gω := E.supportHistory ω
  let H : ℝ≥0 := ⟨t,ht⟩
  have hi := constructed_input_formula E.own.data.toPhysicalNoiseData H ω
  rw [ite_eq_left hω] at hi
  change Gω.input t = strictPastInput E.world.world t
    ((Gω.toFinite H).coupledHistory false).val ω at hi
  have hp : Gω.pause false = 1 := by
    change ((endingData ν lam).pause false:ℝ)=1
    norm_num [endingData]
  have hslot (k : ℕ) :
      ((actionPast t ((Gω.toFinite H).coupledHistory false).val).val k).2 =
        if (k:ℝ)<t then Sum.inl 0 else Sum.inr () := by
    by_cases hk : (k:ℝ)<t
    · have he := (E.support_record_event_iff H false k ω k 0).mpr
        (ending_output_schedule hν hlam ha hm hn G hG early ω H k hk.le)
      change ((Gω.toFinite H).coupledHistory false).val.val k = ((k:ℝ),Sum.inl 0) at he
      simp [actionPast,he,hk]
    · have heq := E.support_record_eq H false k ω
      change ((Gω.toFinite H).coupledHistory false).val.val k =
        (((Gω.native H false).search k).event.elim (emptyActionSlot (Fin 1))
          (fun p ↦ (p.1,Sum.inl p.2))) at heq
      cases he : ((Gω.native H false).search k).event with
      | none =>
        rw [he] at heq
        simp [actionPast,heq,emptyActionSlot,hk]
      | some p =>
        have hlo := native_event_time_lower (Gω.native H false) k p.1 p.2 he
        rw [hp,mul_one] at hlo
        have hnot : ¬ p.1<t := by push Not at hk; linarith
        rw [he] at heq
        simp [actionPast,heq,hnot,emptyActionSlot,hk]
  change (endingMind hν hlam a m noise).drift.reward (Gω.input t) b = _
  have hrw : (endingMind hν hlam a m noise).drift.reward (Gω.input t) b = Gω.input t 0 := by
    simp [EquationInstance.drift,endingMind,endingData,RationalMind.toInstance]
  rw [hrw,hi]
  change offeredDelivery early t+endingFeedback
    (actionPast t ((Gω.toFinite H).coupledHistory false).val) = _
  congr 1
  unfold endingFeedback endingReturn
  apply Finset.sum_congr rfl
  intro k _
  rw [hslot]
  split_ifs <;> simp_all

/-- Exact equality of every realized delivery integral, after live
native-action feedback, on any draw in both existing construction events.
This theorem supplies no IV ending or positive joint-event price. -/
theorem ending_actual_equal_delivery (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (ω : Ω)
    (h₁ : (endingExperiment hν hlam ha hm hn G hG true).own.data.toPhysicalNoiseData.Good ω)
    (h₂ : (endingExperiment hν hlam ha hm hn G hG false).own.data.toPhysicalNoiseData.Good ω)
    (b : Fin 2) :
    let G₁ := (endingExperiment hν hlam ha hm hn G hG true).supportHistory ω
    let G₂ := (endingExperiment hν hlam ha hm hn G hG false).supportHistory ω
    (∫ t in (0:ℝ)..3, G₁.data.reward (G₁.input t) b) =
      ∫ t in (0:ℝ)..3, G₂.data.reward (G₂.input t) b := by
  dsimp only
  have he (early : Bool)
      (hω : (endingExperiment hν hlam ha hm hn G hG early).own.data.toPhysicalNoiseData.Good ω) :
      (∫ t in (0:ℝ)..3,
        ((endingExperiment hν hlam ha hm hn G hG early).supportHistory ω).data.reward
          (((endingExperiment hν hlam ha hm hn G hG early).supportHistory ω).input t) b) =
        ∫ t in (0:ℝ)..3, offeredDelivery early t+endingReturn t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    exact ending_actual_delivery hν hlam ha hm hn G hG early ω hω ht.1.le b
  rw [he true h₁, he false h₂]
  exact smooth_delivery_equal_area_with_common_return endingReturn endingReturn_integrable

end
end MindFormal.ExaminationEndings
