import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Tools.CarrierReads
set_option linter.style.header false

/-! Literal views of a supplied complete continuation. No solver, new
probability space, time origin or source enumeration is introduced here. -/
namespace MindFormal.GivenCompleteHistory
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

variable (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

def state (a : A) (ω : Ω) (t : ℝ) := r.path a t.toNNReal ω
def activity (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  mindActivity (r.path a t ω) i
def likelihood (a : A) (χ : ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  activity r a t ω i / χ
def support (a : A) (t : ℝ≥0) (ω : Ω) : Fin (N a) → ℝ :=
  assembledInputs (r.member a).drift (r.input t ω a) (r.rawMode t ω a) (r.path a t ω)
def target (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  normalizedTarget (r.member a).activity.σ (r.member a).activity.g (support r a t ω) i

theorem state_at (a : A) (ω : Ω) (t : ℝ≥0) :
    state r a ω t = r.path a t ω := by simp [state]

theorem activity_continuous (a : A) (ω : Ω) (i : Fin (N a)) :
    Continuous (fun t ↦ activity r a t ω i) := by
  change Continuous (fun t ↦ r.path a t ω (.inr (.inl i)))
  exact (continuous_apply (.inr (.inl i))).comp (r.continuous a ω)

theorem activity_adapted (a : A) (i : Fin (N a)) :
    StronglyAdapted ℱ (fun t ω ↦ activity r a t ω i) := fun t ↦
  ((measurable_pi_apply _).comp (r.adapted a t).measurable).stronglyMeasurable

theorem likelihood_measurable (a : A) (χ : ℝ) (t : ℝ≥0) (i : Fin (N a)) :
    Measurable (fun ω ↦ likelihood r a χ t ω i) :=
  (((activity_adapted r a i t).mono (ℱ.le t)).measurable).div_const χ

/-- Both clocks, including inherited releases, are exactly the installed
records of this path, and retain their original finite-horizon restriction. -/
theorem clocks (a : A) (ω : Ω) {S T : ℝ≥0} (hST : S ≤ T) :
    r.records T ω a = carriedProcRecords (r.member a).reads (r.member a).pause
      (r.pause_positive a) (r.release a) (r.continuous a) T ω ∧
    r.records S ω a = cutClocks S (r.records T ω a) :=
  ⟨rfl, r.records_prefix hST ω a⟩

/-- Native attention is read from the same focus clock, including any
entering pulse, at every enclosing original horizon. -/
theorem focus_identity (a : A) (ω : Ω) {t H : ℝ≥0} (ht : t ≤ H) :
    r.rawMode t ω a =
      residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
        (r.records H ω a true).val t :=
  congrFun (r.rawMode_horizon ht ω) a

variable {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [IsProbabilityMeasure μ]

/-- A complete history includes its actual native equations, original rows,
normal push and causal receipt program. The view above alone asserts none
of those dynamical properties. -/
abbrev History := GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) hB

theorem receipt_identity (E : History (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) (hB := hB)) (t : ℝ≥0) (ω : Ω) :
    E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω :=
  E.receipts.actual t ω

theorem reflection_identity (E : History (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) (hB := hB)) :
    ∀ᵐ ω ∂μ, ∀ a t, E.observed.push a t ω =
      E.normal.lower a t ω - E.normal.upper a t ω := E.normal.net

end
end MindFormal.GivenCompleteHistory
