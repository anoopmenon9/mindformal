import MindFormal.Run.A630NativeMargins.Selections

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed conditional local hypotheses, shared once by the RP12--16
consumers. There is no probability enclosure for the actual path, event
history, selected label or path-distance conclusion in this object. -/
structure CorridorBudget (H : ℝ≥0) where
  reference : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H
  floor : A674GeneralNoise.FloorOnly E
  stop : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime ℱ stop
  initial : ℝ
  allowance : ℝ
  driftL : ℝ
  mismatch : ℝ
  radius : ℝ
  inputFailure : ℝ
  initial_nonneg : 0 ≤ initial
  allowance_pos : 0 < allowance
  driftL_nonneg : 0 ≤ driftL
  mismatch_nonneg : 0 ≤ mismatch
  cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  inputEnclosure : Set Ω
  input_measurable : MeasurableSet inputEnclosure
  input_probability : 1 - inputFailure ≤ μ.real inputEnclosure
  budget : ∀ ω ∈ inputEnclosure,
    TransferBudget E reference stop ω initial allowance driftL mismatch radius cap
  clearance : 2 * (initial + allowance + mismatch) * Real.exp (2 * driftL * H) < radius
  scoreX : Bool → ℝ
  scoreV : Bool → ℝ
  scoreX_nonneg : ∀ c, 0 ≤ scoreX c
  scoreV_nonneg : ∀ c, 0 ≤ scoreV c
  score_sensitivity : ScoreSensitivity E reference inputEnclosure radius scoreX scoreV

variable {E} {H : ℝ≥0} (C : CorridorBudget E H)
namespace CorridorBudget

def error : ℝ := 2 * (C.initial + C.allowance + C.mismatch) * Real.exp (2 * C.driftL * H)
def failure : ℝ := min 1 (C.inputFailure + ∑ c, rowPrice C.allowance (C.cap c))
def scoreError (c : Bool) := C.scoreX c * C.error + C.scoreV c * C.error

omit [Finite J] in
theorem error_nonneg : 0 ≤ C.error :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg C.initial_nonneg C.allowance_pos.le) C.mismatch_nonneg)) (Real.exp_pos _).le

omit [Finite J] in
theorem scoreError_nonneg (c : Bool) : 0 ≤ C.scoreError c :=
  add_nonneg (mul_nonneg (C.scoreX_nonneg c) C.error_nonneg)
    (mul_nonneg (C.scoreV_nonneg c) C.error_nonneg)

theorem event_exists : ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.inputEnclosure ∧
    1 - C.failure ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a t, PhysicalMindState (E.observed.path a t ω)) ∧
      ViewClose (stateView E (groupPath E H ω)) (stateView E (C.reference.path ω))
        C.error C.error (C.scoreError false) (C.scoreError true) := by
  obtain ⟨g, hgm, hge, hmass, hb⟩ := complete_transfer E C.reference C.floor C.stop C.stopping
    C.initial_nonneg C.allowance_pos C.driftL_nonneg C.mismatch_nonneg C.cap C.cap_nonneg
    C.inputEnclosure C.input_measurable C.input_probability C.budget C.clearance
  obtain ⟨good, hgoodm, hgoodg, hs, hgoodmass⟩ := finite_certificate_event μ g hgm hmass
    (fun i : Empty ↦ Empty.elim i) (fun _ ↦ 0) (fun i ↦ Empty.elim i) E.observed.physical
  refine ⟨good, hgoodm, hgoodg.trans hge, ?_, ?_⟩
  · simp only [Finset.sum_const_zero, add_zero] at hgoodmass
    change 1 - min 1 C.failure ≤ μ.real good at hgoodmass
    rwa [min_eq_right (show C.failure ≤ 1 from min_le_left _ _)] at hgoodmass
  · intro ω hω
    exact ⟨(hs ω hω).1, state_view_close E C.reference C.score_sensitivity
      C.scoreX_nonneg C.scoreV_nonneg (hge (hgoodg hω)) C.error_nonneg (hb ω (hgoodg hω))⟩

def good : Set Ω := C.event_exists.choose
theorem good_measurable : MeasurableSet C.good := C.event_exists.choose_spec.1
theorem good_subset : C.good ⊆ C.inputEnclosure := C.event_exists.choose_spec.2.1
theorem good_mass : 1 - C.failure ≤ μ.real C.good := C.event_exists.choose_spec.2.2.1
theorem good_physical {ω : Ω} (hω : ω ∈ C.good) :
    ∀ a t, PhysicalMindState (E.observed.path a t ω) :=
  (C.event_exists.choose_spec.2.2.2 ω hω).1
theorem good_close {ω : Ω} (hω : ω ∈ C.good) :
    ViewClose (stateView E (groupPath E H ω)) (stateView E (C.reference.path ω))
      C.error C.error (C.scoreError false) (C.scoreError true) :=
  (C.event_exists.choose_spec.2.2.2 ω hω).2

end CorridorBudget
end
end MindFormal.A630NativeMargins
