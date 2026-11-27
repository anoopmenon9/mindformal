import MindFormal.Run.A695LogicPaper.UnitEquations
import MindFormal.Run.A674GeneralNoise.Geometry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ b, Fintype (V b)] [∀ b, Fintype (Λ b)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (floor : A674GeneralNoise.FloorOnly E)

omit [Fintype J] in
include floor in
theorem lower_factor (a : ℝ) (b : A)
    (i : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b))
    {z : ℝ} (hz : (E.normal.range b).lower i = some z) :
    UnitTransport.factor a i = 1 := by
  rcases i with ⟨i, j⟩ | i | ⟨i, k, t⟩ | ⟨i, l⟩
  · rw [floor.links] at hz
    contradiction
  · rfl
  · rw [floor.values] at hz
    contradiction
  · rfl

omit [Fintype J] in
include floor in
theorem range_state (a : ℝ) (b : A) (s : MindState (Fin (N b)) (n b) (V b) (Λ b))
    (hs : (E.normal.range b).Contains s) :
    (E.normal.range b).Contains (UnitTransport.state a s) := by
  intro i
  constructor
  · intro z hz
    change z ≤ UnitTransport.factor a i*s i
    rw [lower_factor E floor a b i hz, one_mul]
    exact (hs i).1 z hz
  · intro z hz
    rw [floor.upper] at hz
    contradiction

def normal (a : ℝ) (ha : 0 < a) : (observed E.observed a ha).NormalPush where
  range := E.normal.range
  lower b t ω := UnitTransport.state a (E.normal.lower b t ω)
  upper b t ω := UnitTransport.state a (E.normal.upper b t ω)
  lower_adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (E.normal.lower_adapted b t)
  upper_adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (E.normal.upper_adapted b t)
  lower_continuous b ω := (UnitTransport.stateLinear a).continuous.comp
    (E.normal.lower_continuous b ω)
  upper_continuous b ω := (UnitTransport.stateLinear a).continuous.comp
    (E.normal.upper_continuous b ω)
  lower_monotone := by
    filter_upwards [E.normal.lower_monotone] with ω hm b i s t hst
    have hp : 0 ≤ UnitTransport.factor a i := by
      rcases i with ij | i | iba | il <;> simp [UnitTransport.factor, ha.le]
    exact mul_le_mul_of_nonneg_left (hm b i hst) hp
  upper_monotone := by
    filter_upwards [E.normal.upper_monotone] with ω hm b i s t hst
    have hp : 0 ≤ UnitTransport.factor a i := by
      rcases i with ij | i | iba | il <;> simp [UnitTransport.factor, ha.le]
    exact mul_le_mul_of_nonneg_left (hm b i hst) hp
  zero := by
    filter_upwards [E.normal.zero] with ω hz b
    constructor
    · rw [(hz b).1]
      exact (UnitTransport.stateLinear a).map_zero
    · rw [(hz b).2]
      exact (UnitTransport.stateLinear a).map_zero
  net := by
    filter_upwards [E.normal.net] with ω hn b t
    exact congrArg (UnitTransport.state a) (hn b t) |>.trans
      ((UnitTransport.stateLinear a).map_sub _ _)
  physical_range := by
    filter_upwards [E.normal.physical_range] with ω hr b t
    exact range_state E floor a b _ (hr b t)
  lower_absent := by
    filter_upwards [E.normal.lower_absent] with ω hl b i hi t
    change UnitTransport.factor a i*E.normal.lower b t ω i = 0
    rw [hl b i hi t, mul_zero]
  upper_absent := by
    filter_upwards [E.normal.upper_absent] with ω hu b i hi t
    change UnitTransport.factor a i*E.normal.upper b t ω i = 0
    rw [hu b i hi t, mul_zero]
  lower_support := by
    filter_upwards [E.normal.lower_support] with ω hl b i z hz s t hst hg
    have hf := lower_factor E floor a b i hz
    have hbound (v : ℝ≥0) (hv : v ∈ Icc s t) : z < E.observed.path b v ω i := by
      have hh := hg v hv
      change z < UnitTransport.factor a i*E.observed.path b v ω i at hh
      simpa only [hf, one_mul] using hh
    exact congrArg (fun x : ℝ ↦ UnitTransport.factor a i*x)
      (hl b i z hz s t hst hbound)
  upper_support := by
    filter_upwards [] with ω b i z hz
    rw [floor.upper] at hz
    contradiction
  trace_zero := by
    filter_upwards [E.normal.trace_zero] with ω hz b t i l
    change 1*E.observed.push b t ω (.inr (.inr (.inr (i, l)))) = 0
    rw [hz b t i l, mul_zero]

/-- A complete supplied native experiment has a transported experiment
on the very same original ground. No counterfactual world bound, global
moment, common cap or existential family restriction is introduced. -/
def complete (a : ℝ) (ha : 0 < a) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB where
  observed := observed E.observed a ha
  admitted b := admission (E.admitted b) a ha
  equations := equations E.observed E.admitted a ha E.equations
  normal := normal E floor a ha
  receipts := receipts E.observed a ha E.receipts

theorem complete_floor (a : ℝ) (ha : 0 < a) :
    A674GeneralNoise.FloorOnly (complete E floor a ha) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

/-- The computed complete experiment retains both timed records, every
strict-past world input and pulse, and the unchanged activity/trace bank. -/
theorem complete_observations (a : ℝ) (ha : 0 < a) (ω : Ω) :
    (∀ H b, (complete E floor a ha).observed.records H ω b = E.observed.records H ω b) ∧
    (∀ t, (complete E floor a ha).observed.input t ω = E.observed.input t ω ∧
      (complete E floor a ha).observed.rawMode t ω = E.observed.rawMode t ω) ∧
    ∀ b t, mindActivity ((complete E floor a ha).observed.path b t ω) =
      mindActivity (E.observed.path b t ω) ∧
      mindTrace ((complete E floor a ha).observed.path b t ω) =
        mindTrace (E.observed.path b t ω) := by
  refine ⟨fun H b ↦ records E.observed a ha H ω b,
    fun t ↦ ⟨rfl, mode E.observed a ha t ω⟩, fun b t ↦ ?_⟩
  exact ⟨funext (UnitTransport.activity_state a _), funext (UnitTransport.trace_state a _)⟩

end
end MindFormal.A695LogicPaper.Units
