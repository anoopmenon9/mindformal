import MindFormal.Chapters.Ch13.DescribedRace
import MindFormal.Equations.RationalMind
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*}

/-- The rational curves and weights of FR1.2's comparison region, in
population units one. The source's loss-multiplier pair keeps the separate
description contrast fixed. -/
def framingGainCorner (h : ℝ) : ℝ := h / (1 + h)
def framingLossCorner (h : ℝ) : ℝ := 2 * h / (1 + h)
def framingDescriptionCorner (f : Bool) (i : Fin 2) : ℝ :=
  if f = true ∧ i = 0 then 1 / 3 else 0

/-- Data for the source's pointwise reference pair, never an experiment or
a worked run. All four mechanisms have positive coefficients, and every
required innovation row remains nonzero. -/
def framingPairData : RationalMind 2 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 8
  β := 1 / 3
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1
  outputActivity := 1
  outputValue := fun _ _ ↦ 1
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1 / 10
  actionBar := 1 / 10
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 1
  schedule := []

theorem framingPairData_admissible : framingPairData.Admissible := by decide +kernel

def framingPairBank (r : ℝ) (f : Bool) : PhysicalState 2 1 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (i, _, _))) =>
      (1 / 100) * framingScore framingGainCorner (fun h ↦ r * framingLossCorner h)
        (11 / 27) (16 / 27) 1 framingDescriptionCorner f i
    | .inr (.inr (.inr _)) => 1,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

/-- The source's parametric loss-scaling pair instantiated at r=1,2 with
the same gain/loss curves, weights and fixed description contrast. Both
have loss aversion; only the second has both intended read orders. -/
def FramingLossCounterexample : Prop :=
  ∃ I : EquationInstance 2 1 Unit Unit Unit, InstanceAdmission I ∧
    ∃ bank : ℝ → Bool → PhysicalState 2 1 Unit Unit,
      (∀ r f i x, 0 ≤ x →
        physicalReadReal I.reads.output x (mindValue (bank r f).val i) =
          x + (1 / 100) * framingScore framingGainCorner (fun h ↦ r * framingLossCorner h)
            (11 / 27) (16 / 27) 1 framingDescriptionCorner f i) ∧
      (∀ h, 0 < h → framingGainCorner h < framingLossCorner h) ∧
      (∀ r f i, normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (fun _ ↦ 1) (fun _ ↦ 0) (bank r f).val) i = 11 / 40) ∧
      (∀ r ∈ ({1, 2} : Set ℝ), ∀ f i,
        0 < I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank r f).val i) ∧
        I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank r f).val i) < 11 / 40) ∧
      (∀ x, 0 ≤ x →
        physicalReadReal I.reads.output x (mindValue (bank 1 false).val 1) <
          physicalReadReal I.reads.output x (mindValue (bank 1 false).val 0) ∧
        physicalReadReal I.reads.output x (mindValue (bank 1 true).val 1) <
          physicalReadReal I.reads.output x (mindValue (bank 1 true).val 0) ∧
        physicalReadReal I.reads.output x (mindValue (bank 2 false).val 1) <
          physicalReadReal I.reads.output x (mindValue (bank 2 false).val 0) ∧
        physicalReadReal I.reads.output x (mindValue (bank 2 true).val 0) <
          physicalReadReal I.reads.output x (mindValue (bank 2 true).val 1))

theorem framing_loss_pair : FramingLossCounterexample := by
  let I := framingPairData.toInstance framingPairData_admissible 1
  have read (r : ℝ) (f : Bool) (i : Fin 2) (x : ℝ) (hx : 0 ≤ x) :
      physicalReadReal I.reads.output x (mindValue (framingPairBank r f).val i) =
        x + (1 / 100) * framingScore framingGainCorner (fun h ↦ r * framingLossCorner h)
          (11 / 27) (16 / 27) 1 framingDescriptionCorner f i := by
    simp [I, RationalMind.toInstance, framingPairData, physicalReadReal,
      RationalMind.readMap, linearRead_apply, framingPairBank, mindValue, max_eq_left hx]
  refine ⟨I, framingPairData.admission framingPairData_admissible one_pos,
    framingPairBank, read, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hd : 0 < 1 + h := by linarith
    dsimp [framingGainCorner, framingLossCorner]
    exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
  · intro r f i
    norm_num [I, RationalMind.toInstance, framingPairData, normalizedTarget, pool,
      assembledInputs, EquationInstance.drift, framingPairBank, mindTrace,
      mindRelation, mindActivity, rawInput, positivePartTransform,
      oneContentDriftData, Fin.sum_univ_succ]
  · intro r hr f i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> cases f <;> fin_cases i <;>
      rw [read _ _ _ _ (le_refl 0)] <;>
      norm_num [I, RationalMind.toInstance, framingPairData, framingScore,
        Prospect.framingScore, framingGainCorner, framingLossCorner, framingDescriptionCorner]
  · intro x hx
    simp only [read _ _ _ x hx]
    norm_num [framingScore, Prospect.framingScore, framingGainCorner, framingLossCorner,
      framingDescriptionCorner]
    constructor <;> linarith

/-- FR1.2 on the actual full local reads, with every description term.
The loss multiplier scales the curve contribution only; its separate
description term is kept and the zero-contrast control is derived. -/
theorem framing_reference (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : Bool → MindState (Fin N) n T Λ)
    (G L : ℝ → ℝ) (wg wl population offset χ : ℝ)
    (description : Bool → Fin 2 → ℝ) (hχ : 0 < χ)
    (h_reads : ∀ f i x, 0 ≤ x → physicalReadReal I.reads.output x (mindValue (bank f) (port i)) =
      x + offset + χ * framingScore G L wg wl population description f i) :
    (∀ x, 0 ≤ x →
      (physicalReadReal I.reads.output x (mindValue (bank false) (port 1)) <
        physicalReadReal I.reads.output x (mindValue (bank false) (port 0)) ↔
        0 < G (population / 3) - wg * G population + description false 0 - description false 1) ∧
      (physicalReadReal I.reads.output x (mindValue (bank true) (port 0)) <
        physicalReadReal I.reads.output x (mindValue (bank true) (port 1)) ↔
        0 < L (2 * population / 3) - wl * L population + description true 1 - description true 0)) ∧
    (∀ r, framingGap G (fun h ↦ r * L h) wg wl population description true =
      r * (L (2 * population / 3) - wl * L population) +
        description true 1 - description true 0) ∧
    (∀ r, 0 < r → description true 1 = description true 0 →
      (0 < framingGap G (fun h ↦ r * L h) wg wl population description true ↔
        0 < framingGap G L wg wl population description true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [h_reads false 1 x hx, h_reads false 0 x hx, h_reads true 0 x hx, h_reads true 1 x hx]
    simp only [framingScore, Prospect.framingScore, ite_true, Bool.false_eq_true,
      ite_false, Fin.isValue, one_ne_zero]
    constructor <;> constructor <;> intro h <;> nlinarith
  · intro r
    simp only [framingGap, ite_true]
    ring
  · intro r hr hd
    simp only [framingGap, ite_true]
    rw [hd]
    constructor <;> intro h <;> nlinarith

end
end MindFormal.DescribedChoice
