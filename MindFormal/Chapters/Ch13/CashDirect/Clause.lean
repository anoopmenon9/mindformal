import MindFormal.Chapters.Ch13.CashDirect.Transfer
import MindFormal.Example.CashDirect.Binary
import MindFormal.Example.CashDirect.Code
import MindFormal.Example.CashDirect.Joint

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The carried run certificate is a conclusion, not experiment data.
It includes the whole amount interval, every query window and all strict-past
returns through the endpoint of the containing experiment. -/
structure CarriedRun (changed : Bool) (ω : Ω) : Prop where
  good : GoodRun G hG changed ω
  retained : ∀ m ∈ Icc meanAmount (queryAmount 1),
    |(mindValue (((experiment G hG changed).supportHistory ω).state (amountTime m)) 1 0 ()-
      mindValue (((experiment G hG changed).supportHistory ω).state (amountTime m)) 1 1 ())-
      localRead m| ≤ 1/500000000000
  targets : ∀ t ∈ Icc (0:ℝ) horizon, ∀ i,
    |((experiment G hG changed).supportHistory ω).target i t-
      normalizedTarget (1/5) (1/10) (presentation changed t) i| ≤ 1/10000000000
  scores : ∀ j : Fin 3, ∀ t ∈ Icc (queryStart j) (queryStart j+queryLength), ∀ i : Fin 2,
    |((experiment G hG changed).supportHistory ω).reads.scores false
      (((experiment G hG changed).supportHistory ω).realPath t) (command i)-
      (referenceActivity 100000000 (target (frame changed j) i) 0 (t-queryStart j)+
        3/10-needAt j i)| ≤ 1/100000
  records : ∀ j : Fin 3, ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
    (experiment G hG changed).supportRecord horizon false j.val ω =
      (t,Sum.inl (command (winnerAt changed j))) ∧
    command (winnerAt changed j) ∈ (experiment G hG changed).aware ω t (1/20) ∧
    1/20 ≤ ((experiment G hG changed).supportHistory ω).reads.scores true
      (((experiment G hG changed).supportHistory ω).realPath t) (command (winnerAt changed j))
  noFourth : (experiment G hG changed).supportRecord horizon false 3 ω=emptyActionSlot Content
  returns : ∀ t ∈ Icc (0:ℝ) horizon,
    ((experiment G hG changed).supportHistory ω).input t =
      feedbackInput (presentation changed) horizon small 0 1 2
        (t,actionPast t
          ((((experiment G hG changed).supportHistory ω).toFinite horizon).coupledHistory
            false).val)
  slots : ∀ j : Fin 3, ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
    (experiment G hG changed).supportRecord horizon false j.val ω =
      (t,Sum.inl (command (winnerAt changed j))) ∧
    ∀ s ∈ Ioc t (horizon:ℝ),
      ((actionPast s
        ((((experiment G hG changed).supportHistory ω).toFinite horizon).coupledHistory
          false).val).val
          j.val)=(t,Sum.inl (command (winnerAt changed j)))
  finalRoom : ∃ t ∈ Icc (queryStart 2) (queryStart 2+queryLength),
    (experiment G hG changed).supportRecord horizon false 2 ω=
      (t,Sum.inl (command (winner changed))) ∧ t+1/1000 < (horizon:ℝ)

theorem carried_run (changed : Bool) (ω : Ω) (hω : GoodRun G hG changed ω) :
    CarriedRun G hG changed ω where
  good := hω
  retained := fun _ hm ↦ retained_code G hG changed ω hω hm
  targets := fun _ ht ↦ run_target_error G hG changed ω hω ht
  scores := fun j _ ht ↦ query_score G hG changed ω hω j ht
  records := aware_records G hG changed ω hω
  noFourth := no_fourth_act G hG changed ω hω
  returns := fun _ ht ↦ returned_input G hG changed ω hω ht
  slots := returned_slot G hG changed ω hω
  finalRoom := final_return_room G hG changed ω hω

/-- The explicit finite witness for FF1.5. Literal D13 preparation and the
independently fixed duration/probability literacy are specified in Mind/Code;
there is no successful acquired row, reset, event mass or response law among
the premises. The primitive ground is any original completed Brownian ground. -/
structure WorkedCircuit : Prop where
  admission : InstanceAdmission mind
  positiveLoading : 0 < epsilon
  loading : ∀ z c j, mind.amplitude z c j=epsilon*(data.loading c j:ℝ)
  unequalRates : mind.η 0 ≠ mind.η 1
  probabilityCode : probabilityRead 0=0 ∧ probabilityRead 1=1 ∧
    probabilityRead (1/10)=11/50 ∧
    prospectRead=probabilityRead (1/10)*amountRead 1+
      (1-probabilityRead (1/10))*amountRead 0 ∧ meanAmount=(1/10:ℝ)*1+(9/10)*0
  prepared : mindValue start.val 0 0 ()=baseline+scale*prospectRead ∧
    mindValue start.val 1 0 ()=localRead (queryAmount 1) ∧
    (∀ i, mindValue start.val i 1 ()=0) ∧
    (∀ m≥0, referenceValue 1 0 (amountTime m)=localRead m)
  monotone : StrictMonoOn amountRead (Ici 0)
  localMonotone : StrictMonoOn localRead (Ici 0)
  completeContrast : ∀ m : ℝ,
    (baseline+scale*prospectRead)-localRead m=scale*(prospectRead-amountRead m)
  slope : ∀ m ∈ Icc (0:ℝ) 1, HasDerivAt amountRead (1/(1+m)^2) m ∧
    1/4 ≤ 1/(1+m)^2
  inverse : amountRead root=prospectRead ∧ meanAmount < root ∧
    prospectRead=(11/50)*amountRead 1
  reserve : (2*(1/100000)/scale)/(1/4)+(1/100:ℝ) < root-meanAmount
  requirements : ∀ i : Fin 2, needAt 2 i=need i
  pool : ∀ changed, MindFormal.pool (1/5) (fullSupport changed)=1
  calibratedTargets : ∀ changed i,
    normalizedTarget (1/5) (1/10) (fullSupport changed) (command i)=target changed i
  residual : (1/5:ℝ)+fullSupport true 2+fullSupport true 3=41/100
  times : ∀ ν : ℝ,
    passageTime ν (target true 1) 0 (need 1)=Real.log 2/ν ∧
    passageTime ν (target true 0) 0 (need 0)=Real.log 3/ν
  changedMargin : ∀ E : ℝ, E<1/65 → 0<3/500-(39/100)*E ∧
    (need 1+E)*target true 0<(need 0-E)*target true 1
  binaryDeadline : ∀ changed j, needAt j 0+1/100000 ≤
    referenceActivity 100000000 (target (frame changed j) 0) 0 queryLength
  enabled : ∀ i, mind.reads.outputs i=true ↔ i ∈ Set.range command
  sameMind : (experiment G hG false).mind=(experiment G hG true).mind
  sameStart : (experiment G hG false).start=(experiment G hG true).start
  priceMeasurable : Measurable (fun ω ↦ priceResult (word G hG true ω))
  intervalMeasurable : Measurable (fun ω ↦ intervalResult (word G hG true ω))
  fullHorizon : queryStart 2+queryLength+1/1000 < (horizon:ℝ)
  bill : (box G hG false).errorProbability < 1/100
  joint : ∃ good : Set Ω, MeasurableSet good ∧
    1-(box G hG false).errorProbability ≤ G.μ.real good ∧ 99/100 < G.μ.real good ∧
    ∀ ω ∈ good, (∀ changed, CarriedRun G hG changed ω) ∧
      decode (word G hG true ω)=some (1/8) ∧
      decodeInterval (word G hG true ω)=some (queryAmount 0,queryAmount 1) ∧
      |(1/8:ℝ)-root| ≤ (2*(1/100000)/scale)/(1/4)+1/100 ∧
      meanAmount < (1/8:ℝ) ∧
      word G hG false ω 2=Sum.inl (command 0) ∧
      word G hG true ω 2=Sum.inl (command 1)

theorem worked_circuit : WorkedCircuit G hG where
  admission := admitted
  positiveLoading := epsilon_pos
  loading := fun _ _ _ ↦ rfl
  unequalRates := rates_unequal
  probabilityCode := probability_code
  prepared := prepared_code
  monotone := amount_mono
  localMonotone := local_read_mono
  completeContrast := fun _ ↦ by unfold localRead; ring
  slope := fun _ hm ↦ ⟨amount_derivative hm.1,amount_slope hm⟩
  inverse := root_data
  reserve := strict_price_reserve
  requirements := mean_need
  pool := full_support_pool
  calibratedTargets := full_support_targets
  residual := full_support_residual
  times := exact_times
  changedMargin := fun _ hE ↦ changed_margin hE
  binaryDeadline := binary_deadline
  enabled := outputs_iff
  sameMind := rfl
  sameStart := rfl
  priceMeasurable := price_measurable G hG true
  intervalMeasurable := interval_measurable G hG true
  fullHorizon := complete_horizon
  bill := error_small G hG false
  joint := by
    obtain ⟨_,_,_,good,hm,hp,hpositive,hout⟩ := compatible_disagreement G hG
    refine ⟨good,hm,hp,hpositive,?_⟩
    intro ω hω
    have h := hout ω hω
    exact ⟨fun changed ↦ carried_run G hG changed ω (h.1 changed).1,h.2⟩

/-- FF1.5's strict equivalence explicitly excludes qualified releases,
ties and unreachable reference branches. The whole-race implication above
retains those native possibilities rather than dividing by a zero target. -/
def ReferenceRatioBranch : Prop :=
  ∀ ν TP TS bP bS : ℝ, 0<ν → 0<bP → 0<bS → bP<TP → bS<TS →
    (passageTime ν TP 0 bP<passageTime ν TS 0 bS ↔ TS/bS<TP/bP)

theorem reference_ratio_branch : ReferenceRatioBranch := by
  intro ν TP TS bP bS hν hbP hbS hP hS
  exact ratio_time_iff hν hbP hbS hP hS

end
end MindFormal.CashDirect
