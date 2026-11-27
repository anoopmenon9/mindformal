import MindFormal.Chapters.Ch16.MarketMenu
import MindFormal.Chapters.Ch16.MarketMarks
import MindFormal.Run.CompletedMarkRows
import MindFormal.Tools.ConditionalMassResponse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.NativeMarketLedger
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock MarketReplay
open scoped NNReal
attribute [local instance] Classical.propDecidable MarketReplay.firstSpace
attribute [local instance] MarketReplay.finiteOptionSpace MarketReplay.finiteOptionSingleton
attribute [local irreducible] MarketReplay.replay MarketReplay.replayFuel
  MarketReplay.budget nextIndex

variable {A Price : Type} {N : A → ℕ}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}
  (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
  (hd : 0 < deadline) (hm : 0 < minimum)
  (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
  (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
    stream.world.Memory × Bilateral.Ledger A × Plan A Price)
  (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)
  (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦ jump p.1 p.2.1 p.2.2))
  (initialLedger : Ω → Bilateral.Ledger A) (initialPhase : Ω → Phase A N Price)
  (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger)
  (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
  (initial_valid : ∀ ω, PhaseValid deadline minimum (initialPhase ω))
  (read : ValidMemory stream.world.Memory A N Price deadline minimum →
    (a : A) → Fin (N a) → ℝ)
  (read_measurable : Measurable read)
  (read_bound : ∀ a, ∃ U : ℝ, 0 ≤ U ∧ ∀ m, ‖read m a‖ ≤ U)
  (read_positive : ∀ m a, 0 ≤ read m a)
  (read_supported : ∀ m a i, i ∉ (I a).sensed → read m a i = 0)
  (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "W" => market stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported
local notation "P" => HomogeneousGroupWorld.program W admission constant complete start deadline
local notation "menu" => marketMenu deadline minimum hm
  (Prod.snd : CurrentSegmentProgram.State P →
    ValidMemory stream.world.Memory A N Price deadline minimum) measurable_snd

/-- Encounter-chain states are exactly fresh offers or fresh idle phases;
the mind coordinates remain the full native state. -/
def EncounterStates : Set (P).State := {s | IsEncounterMemory s.2}

omit [Nonempty A] in
/-- Fresh encounter-chain states form a measurable subset of the full state. -/
theorem encounterStates_measurable : MeasurableSet
    (EncounterStates stream deadline minimum hd hm price accept jump hj hjump
      initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
      read_measurable read_bound read_positive read_supported admission constant complete start) :=
  (isEncounterMemory_measurable deadline minimum).preimage measurable_snd

/-- The native menu's step duration is the market phase's exact end. -/
theorem step_end (p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)))
    (hf : IsEncounterMemory p.1.2) : (P).stepDuration menu p =
      phaseEnd deadline p.1.2.val.2.2
        (fun a ↦ (((P).residual p).history (a,false)).val) :=
  stepDuration_phaseEnd deadline minimum hm P p hf

/-- The constructed kernel's completed memory is the actual stream
advance, physical settlement and primitive jump on the record closed at
completion. In particular the completing act is included. -/
theorem completed_memory (p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)))
    (hf : IsEncounterMemory p.1.2) :
    ((W).completedUpdate admission constant complete start deadline menu p).2.val =
      nextMemory stream deadline price accept jump p.1.2.val p.2
        (fun a ↦ (((P).residual p).history (a,false)).val) := by
  have ht : (P).stepDuration menu p = phaseEnd deadline p.1.2.val.2.2
      (fun a ↦ ((P).residual p).history (a,false) |>.val) :=
    stepDuration_phaseEnd deadline minimum hm P p hf
  have hc a : (P).cutHistory p
      ((W).completionCut admission constant complete start deadline menu p) (a,false) =
      closedHistory (phaseEnd deadline p.1.2.val.2.2
        (fun b ↦ (((P).residual p).history (b,false)).val))
        (((P).residual p).history (a,false)).val := by
    simp only [CurrentSegmentProgram.cutHistory, HomogeneousGroupWorld.completionCut,
      Real.toNNReal_coe, censor_eq_closed, ht]
  change replay stream deadline minimum price accept jump p.1.2.val p.2
    ((P).stepDuration menu p)
    (fun a ↦ (P).cutHistory p
      ((W).completionCut admission constant complete start deadline menu p) (a,false)) = _
  simp_rw [hc]
  rw [ht]
  exact replay_at_phaseEnd stream deadline minimum hd hm price accept jump hj
    p.1.2.val p.1.2.property p.2 _ (fun a ↦ (((P).residual p).history (a,false)).property)

/-- Every completed menu step returns to the measurable fresh-state set.
This is derived for the constructed kernel, not assumed as a restart law. -/
theorem completed_fresh (p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)))
    (hf : IsEncounterMemory p.1.2) :
    IsEncounterMemory ((W).completedUpdate admission constant complete start deadline menu p).2
      := by
  unfold IsEncounterMemory
  rw [completed_memory stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start p hf]
  rfl


/-- The completed ledger is settlement followed by the primitive jump. -/
theorem completed_ledger (p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)))
    (hf : IsEncounterMemory p.1.2) :
    ((W).completedUpdate admission constant complete start deadline menu p).2.val.2.1 =
      (nextMemory stream deadline price accept jump p.1.2.val p.2
        (fun a ↦ ((P).residual p).history (a,false) |>.val)).2.1 :=
  congrArg (fun m : Memory stream.world.Memory A N Price ↦ m.2.1)
    (completed_memory stream deadline minimum hd hm price accept jump hj hjump
      initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
      read_measurable read_bound read_positive read_supported admission constant complete start
        p hf)

/-- The completed phase is exactly the fresh phase selected by the rule. -/
theorem completed_phase (p : (P).State × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)))
    (hf : IsEncounterMemory p.1.2) :
    ((W).completedUpdate admission constant complete start deadline menu p).2.val.2.2 =
      (nextMemory stream deadline price accept jump p.1.2.val p.2
        (fun a ↦ ((P).residual p).history (a,false) |>.val)).2.2 :=
  congrArg (fun m : Memory stream.world.Memory A N Price ↦ m.2.2)
    (completed_memory stream deadline minimum hd hm price accept jump hj hjump
      initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
      read_measurable read_bound read_positive read_supported admission constant complete start
        p hf)

/-- The fresh-state return holds on the minds' original own-noise run,
using the existing completed-update identification. -/
theorem actual_fresh (τ : Ω → ℝ≥0)
    (hf : ∀ᵐ ω ∂G.μ, IsEncounterMemory
      ((W).currentState admission constant complete start τ ω).2) :
    ∀ᵐ ω ∂G.μ, IsEncounterMemory
      ((W).currentState admission constant complete start
        ((W).completionTime admission constant complete start τ deadline menu) ω).2 := by
  filter_upwards [(W).completedUpdate_actual admission constant complete start τ deadline menu,
    hf] with ω he hx
  rw [he]
  exact completed_fresh stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start _ hx

/-- The paid-price mark is the existing bilateral read on an offered
phase. Idle steps remain in the chain with no mark. -/
def paidPriceMark (r : (P).Record × ℝ≥0) : Option Price :=
  match r.1.1.1.2.val.2.2.1 with
  | .inl offer =>
    ((W).bilateralRead admission constant complete start deadline price (fun _ ↦ offer)
      (fun s ↦ s.2.val.2.1) accept r).2
  | .inr _ => none

local notation "mark" => paidPriceMark stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start

omit [Nonempty A] in
/-- The bilateral read is exactly the concrete measurable paid mark. -/
theorem paidPriceMark_eq (r : (P).Record × ℝ≥0) :
    mark r = paidMark price accept r.1.1.1.2.val
      (fun a ↦ (r.1.2 (a,false)).val) := by
  cases hp : r.1.1.1.2.val.2.2.1 <;>
    simp [paidPriceMark, paidMark, HomogeneousGroupWorld.bilateralRead, hp]

omit [Nonempty A] in
/-- Paid-price marks are measurable reads of the complete native record. -/
theorem paidPriceMark_measurable : Measurable mark := by
  have hx : Measurable (fun r : (P).Record × ℝ≥0 ↦
      (r.1.1.1.2.val, fun a ↦ (r.1.2 (a,false)).val)) :=
    (measurable_subtype_coe.comp measurable_fst.fst.fst.snd).prodMk
      (Measurable.of_eval fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply (a,false)).comp measurable_fst.snd))
  convert (paidMark_measurable price accept).comp hx using 1
  funext r
  exact paidPriceMark_eq stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start r

local notation "markMeas" => paidPriceMark_measurable stream deadline minimum hd hm price
  accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid
  read read_measurable read_bound read_positive read_supported admission constant complete start

omit [Nonempty A] in
/-- Every idle completed step has the absent paid-price mark. -/
theorem paidPriceMark_idle (r : (P).Record × ℝ≥0) {idle : ℝ≥0}
    (hi : r.1.1.1.2.val.2.2.1 = .inr idle) : mark r = none := by
  simp [paidPriceMark, hi]

/-- The paid mark computed by the kernel is the same read of the actual
completed own-noise native record. -/
theorem paidPriceMark_actual (τ : Ω → ℝ≥0) :
    (fun ω ↦ mark ((W).actualCompletedRecord admission constant complete start
      τ deadline menu ω)) =ᵐ[G.μ] fun ω ↦
      mark ((W).completedRecord admission constant complete start deadline menu
        ((W).currentState admission constant complete start τ ω,
          BrownianFiltration.continuousFuture
            (Sum.elim G.brownian stream.world.privateSource) τ ω)) :=
  ((W).completedRecord_actual admission constant complete start τ deadline menu).fun_comp mark

end
end MindFormal.NativeMarketLedger
