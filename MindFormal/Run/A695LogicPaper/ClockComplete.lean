import MindFormal.Run.A695LogicPaper.ClockEquations
import MindFormal.Run.A695LogicPaper.ClockHSAdmission
import MindFormal.Run.A695LogicPaper.ClockNormal

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Construct the complete transported native experiment, retaining the
original ground and the complete causal world, all stopped equations and
their actual clock records. No new solution or world draw is assumed. -/
def complete (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (γ : ℝ≥0) (hγ : 0 < γ) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (PhysicalClock.brownian hB γ hγ) where
  observed := observed E.observed γ hγ
  admitted a := hsAdmission (E.admitted a) γ hγ
  equations := equations E.observed γ hγ E.equations
  normal := normal E.observed γ hγ E.normal
  receipts := receipts E.observed γ hγ E.receipts

theorem complete_floor (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (hf : A674GeneralNoise.FloorOnly E) (γ : ℝ≥0) (hγ : 0 < γ) :
    A674GeneralNoise.FloorOnly (complete E γ hγ) :=
  ⟨hf.activity,hf.upper,hf.links,hf.values⟩

/-- Pathwise identity of the complete finite-read state, every actual
input and focus pulse, both timed native records, entering releases and
still-active pulses. The read calendar is divided by the same rate. -/
theorem complete_observations
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (γ : ℝ≥0) (hγ : 0 < γ) (ω : Ω) :
    (∀ a H, (complete E γ hγ).observed.path a (H/γ) ω=E.observed.path a H ω) ∧
    (∀ H, (complete E γ hγ).observed.input (H/γ) ω=E.observed.input H ω ∧
      (complete E γ hγ).observed.rawMode (H/γ) ω=E.observed.rawMode H ω) ∧
    (∀ a c H, history (γ:ℝ)⁻¹ ((complete E γ hγ).observed.records (H/γ) ω a c).val=
      (E.observed.records H ω a c).val) ∧
    (∀ a c, γ*(complete E γ hγ).observed.release a ω c=E.observed.release a ω c) ∧
    (∀ a i, γ*(complete E γ hγ).observed.pulseRemaining a ω i=E.observed.pulseRemaining a ω i) := by
  refine ⟨fun a H ↦ ?_,fun H ↦ ?_,fun a c H ↦ ?_,fun a c ↦ ?_,fun a i ↦ ?_⟩
  · exact congrArg (fun t ↦ E.observed.path a t ω) (mul_div_cancel₀ H hγ.ne')
  · constructor
    · exact congrArg (fun t ↦ E.observed.input t ω) (mul_div_cancel₀ H hγ.ne')
    · change (observed E.observed γ hγ).rawMode (H/γ) ω=_
      rw [mode,mul_div_cancel₀ H hγ.ne']
  · change history (γ:ℝ)⁻¹ ((observed E.observed γ hγ).records (H/γ) ω a c).val=_
    rw [records,history_inverse _ (NNReal.coe_ne_zero.mpr hγ.ne'),mul_div_cancel₀ H hγ.ne']
  · exact mul_div_cancel₀ _ hγ.ne'
  · exact mul_div_cancel₀ _ hγ.ne'

abbrev ReadData (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  ((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) ×
    GroupInput A N × GroupInput A N × ((a : A) → Bool → FiniteActionHistory (Fin (N a)))

def readData (r : ObservedContinuation μ ℱ A N n V Λ J) (H : ℝ≥0) (ω : Ω) :
    ReadData A N n V Λ :=
  (fun a ↦ r.path a H ω,r.input H ω,r.rawMode H ω,fun a c ↦ (r.records H ω a c).val)

def unclockRead (r : ObservedContinuation μ ℱ A N n V Λ J)
    (γ : ℝ≥0) (H : ℝ≥0) (ω : Ω) : ReadData A N n V Λ :=
  (fun a ↦ r.path a (H/γ) ω,r.input (H/γ) ω,r.rawMode (H/γ) ω,
    fun a c ↦ history (γ:ℝ)⁻¹ (r.records (H/γ) ω a c).val)

/-- Arbitrary joint tests of any presentation family have identical laws
at matched physical reads. The test may also inspect the unchanged world
ground, so dependence between presentations and all pending information
are retained. In particular this includes every majority, forbidden mask
and rule probability, without any between-word independence premise. -/
theorem tested_law {W Z : Type*} [MeasurableSpace Z]
    (E : W → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (γ : ℝ≥0) (hγ : 0 < γ) (H : W → ℝ≥0)
    (test : (W → ReadData A N n V Λ) → Ω → Z) :
    Measure.map (fun ω ↦ test
      (fun w ↦ unclockRead (complete (E w) γ hγ).observed γ (H w) ω) ω) μ=
      Measure.map (fun ω ↦ test (fun w ↦ readData (E w).observed (H w) ω) ω) μ := by
  congr 1
  funext ω
  congr 1
  funext w
  obtain ⟨hp,hi,hr,-,-⟩ := complete_observations (E w) γ hγ ω
  apply Prod.ext
  · exact funext fun a ↦ hp a (H w)
  · apply Prod.ext
    · exact (hi (H w)).1
    · apply Prod.ext
      · exact (hi (H w)).2
      · exact funext fun a ↦ funext fun c ↦ hr a c (H w)

/-- The clock changes whenever its factor is not one. The positive
activity rate witnesses the change even when a rule profile is constant. -/
theorem changes_clock {N n : ℕ} {V Λ J : Type*} (I : EquationInstance N n V Λ J)
    (γ : ℝ≥0) (hγ : 0 < γ) (hne : γ ≠ 1) :
    (rescale I γ hγ).activity.ν ≠ I.activity.ν := by
  change (γ:ℝ)*I.activity.ν ≠ I.activity.ν
  intro he
  apply hne
  apply NNReal.coe_injective
  exact mul_right_cancel₀ I.activity.ν_pos.ne' (by simpa only [NNReal.coe_one,one_mul] using he)

end
end MindFormal.A695LogicPaper.ClockTransport
