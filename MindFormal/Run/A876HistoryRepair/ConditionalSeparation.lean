import MindFormal.Run.A876HistoryRepair.FutureRead
import MindFormal.Run.A876HistoryRepair.PastPreparation
import MindFormal.Tools.A876HistoryRepair.IndependentBit

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def clockBitValue (b : Bool) : ℝ := if b then 1 else 0

theorem clockBitValue_measurable : Measurable clockBitValue :=
  Measurable.ite (measurableSet_singleton true) measurable_const measurable_const

def clockBitDecode (x : ℝ) : Bool := if x = 1 then true else false

theorem clockBitDecode_measurable : Measurable clockBitDecode :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The native future read has its actual conditional probability equal
to the initial bit, known in the conditioning information. -/
theorem clock_conditional_bit (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ,
      (∫ y, clockFutureRead y ∂(clockGroup G hG bit hm).continuationKernel
        ((clockGroup G hG bit hm).sourceState (fun _ ↦ 1) ω)) = clockBitValue (bit ω) := by
  have := G.probability
  let E := clockGroup G hG bit hm
  have he : (fun ω ↦ clockFutureRead (E.actualContinuation (fun _ ↦ 1) ω)) =ᵐ[G.μ]
      (fun ω ↦ clockBitValue (bit ω)) := clock_actual_future_read G hG bit hm
  have hb := clockBitValue_measurable.comp hm
  have hba := hb.mono (G.filtration.le 0) le_rfl
  have hbi : Integrable (fun ω ↦ clockBitValue (bit ω)) G.μ := by
    apply (integrable_const (1:ℝ)).mono' hba.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    change ‖clockBitValue (bit ω)‖ ≤ 1
    cases bit ω <;> norm_num [clockBitValue]
  have hi := hbi.congr he.symm
  have hr := (admittedGroup_restart_kernel E (isStoppingTime_const G.filtration 1)
    clockFutureRead clockFutureRead_measurable hi).2
  have hb1 : Measurable[(isStoppingTime_const G.filtration (1:ℝ≥0)).measurableSpace]
      (fun ω ↦ clockBitValue (bit ω)) := by
    rw [IsStoppingTime.measurableSpace_const]
    exact hb.mono (G.filtration.mono (show (0:ℝ≥0) ≤ 1 by norm_num)) le_rfl
  have hc := condExp_congr_ae
    (m := (isStoppingTime_const G.filtration (1:ℝ≥0)).measurableSpace) he
  rw [condExp_of_stronglyMeasurable
    (isStoppingTime_const G.filtration (1:ℝ≥0)).measurableSpace_le
      hb1.stronglyMeasurable hbi] at hc
  exact hr.symm.trans hc

abbrev ClockSources := Fin 3 ⊕ Empty → C(ℝ≥0,ℝ)

def clockBaselineState (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (w : ClockSources) : PhysicalState 2 2 Unit Unit :=
  ((clockGroup G hG (fun _ ↦ false) measurable_const).replayData
    (fun _ ↦ ⟨clockStartValue,clockStart_physical⟩,false,w)).path () 1

theorem clockBaselineState_measurable (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) : Measurable (clockBaselineState G hG) :=
  (ContinuousMap.measurable_eval (1:ℝ≥0)).comp
    ((admittedGroup_replay_path_measurable
      (clockGroup G hG (fun _ ↦ false) measurable_const) ()).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- The common physical state at the cut is a measurable function of the
fresh source paths alone. No independence or state factor is postulated. -/
theorem clock_actual_state_sources (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    (fun ω ↦ ((clockGroup G hG bit hm).data.globalData ω).path () 1) =ᵐ[G.μ]
      (fun ω ↦ clockBaselineState G hG
        ((clockGroup G hG (fun _ ↦ false) measurable_const).world.sources ω)) := by
  filter_upwards [clock_group_full_match G hG bit (fun _ ↦ false) hm measurable_const,
    admittedGroup_replay_data (clockGroup G hG (fun _ ↦ false) measurable_const)]
    with ω hs hr
  exact hs.trans (congrArg (fun D ↦ D.path () 1) hr).symm

/-- Brownian innovation independence is applied at the actual initial
information of this experiment, which may already contain its preparation. -/
theorem clock_sources_bit_independent (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    IndepFun ((clockGroup G hG (fun _ ↦ false) measurable_const).world.sources) bit G.μ := by
  have := G.probability
  have hi := (clock_sourceLaw G).continuousFuture_indep
    (isStoppingTime_const G.filtration (0:ℝ≥0))
  have he : BrownianFiltration.continuousFuture
      (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) (fun _ ↦ 0) =
        (clockGroup G hG (fun _ ↦ false) measurable_const).world.sources := by
    funext ω j
    ext t
    change BrownianFiltration.continuousSources
      (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) ω j (0+t) -
      BrownianFiltration.continuousSources
        (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) ω j 0 = _
    rw [zero_add,BrownianFiltration.continuousSources_zero,sub_zero]
    rfl
  have hi' : Indep
      (MeasurableSpace.comap
        ((clockGroup G hG (fun _ ↦ false) measurable_const).world.sources) inferInstance)
      (G.filtration 0) G.μ := by
    convert hi using 1
    · exact congrArg (fun f : Ω → ClockSources ↦ MeasurableSpace.comap f inferInstance) he.symm
    · exact (IsStoppingTime.measurableSpace_const G.filtration (0:ℝ≥0)).symm
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right hi' hm.comap_le)

/-- A single experiment with two positive-probability preparations has
no measurable physical-state continuation kernel. This uses its actual
conditional future event and Brownian independence, not null histories or
two arbitrarily supplied distributions. -/
theorem clock_actual_kernel_nonfactor (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit)
    (hp : G.μ {ω | bit ω = true} ≠ 0 ∧ G.μ {ω | bit ω = false} ≠ 0) :
    ¬ ∃ K : Kernel (PhysicalState 2 2 Unit Unit) ClockContinuation,
      ∀ᵐ ω ∂G.μ,
        (clockGroup G hG bit hm).continuationKernel
          ((clockGroup G hG bit hm).sourceState (fun _ ↦ 1) ω) =
        K (((clockGroup G hG bit hm).data.globalData ω).path () 1) := by
  have := G.probability
  rintro ⟨K,hK⟩
  let recover : ClockSources → Bool := fun w ↦
    clockBitDecode (∫ y, clockFutureRead y ∂K (clockBaselineState G hG w))
  have hr : Measurable recover := clockBitDecode_measurable.comp
    ((clockFutureRead_measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable.comp
      (clockBaselineState_measurable G hG))
  apply independent_bit_not_recoverable G.μ _ bit
    (hm.mono (G.filtration.le 0) le_rfl) (clock_sources_bit_independent G hG bit hm) hp
  refine ⟨recover,hr,?_⟩
  filter_upwards [hK,clock_conditional_bit G hG bit hm,
    clock_actual_state_sources G hG bit hm] with ω hk hc hs
  rw [hk,hs] at hc
  change bit ω = clockBitDecode (∫ y, clockFutureRead y ∂K _)
  rw [hc]
  cases bit ω <;> norm_num [clockBitDecode,clockBitValue]

/-- A nondegenerate preparation is constructed from one original source's
past. All future drivers remain the same three Brownian increments, and the
positive-probability nonfactorization is therefore a native possibility. -/
theorem clock_realized_nonfactor (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    let H := clockAfterOne G
    let hH := clockAfterOne_complete G hG
    let bit := clockPastBit G
    let hm := clockPastBit_measurable G
    ¬ ∃ K : Kernel (PhysicalState 2 2 Unit Unit) ClockContinuation,
      ∀ᵐ ω ∂G.μ,
        (clockGroup H hH bit hm).continuationKernel
          ((clockGroup H hH bit hm).sourceState (fun _ ↦ 1) ω) =
        K (((clockGroup H hH bit hm).data.globalData ω).path () 1) :=
  clock_actual_kernel_nonfactor (clockAfterOne G) (clockAfterOne_complete G hG)
    (clockPastBit G) (clockPastBit_measurable G) (clockPastBit_nontrivial G)

end
end MindFormal.A876HistoryRepair
