import MindFormal.Run.CountableContinuationRepair.SharpEvent
import MindFormal.Run.GivenCompleteHistory.Native
set_option linter.style.header false

/-! F1's common primitive contract on a supplied complete native history.
The finite Brownian family, causal receipts, both clocks, gain, vector values,
traces and both writers belong to that history. Only activity reflects, at zero.
The box is an artificial stopping region, never a cap on the mind's state.
Consumers supply initial/input envelopes and bounds on the complete II/III
coefficients for every binary focus mode. No successful path or winner is data.
The separate noise contract bounds the original stopped bracket, allowing
time-varying loadings without a pointwise constant-loading bound.
-/
namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Exactly J12's scalar relation, activity and value innovations. D4's
deterministic trace coordinates are not additional probabilistic trials. -/
abbrev Innovation (N n : ℕ) (V : Type*) :=
  (Fin N × Fin N) ⊕ (Fin N ⊕ (Fin N × Fin n × V))

def innovationCoordinate {N n : ℕ} {V Λ : Type*} :
    Innovation N n V → CoordinateIndex (Fin N) n V Λ
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr ibt) => .inr (.inr (.inl ibt))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- J12's absolute box and full, coordinate-specific writer bounds. The
strict inequalities include the entire entering bank. The activity constant
two is the installed sharper floor estimate and hence also accepts the
printed four-excursion margin. Input envelopes are on the actual causal stream;
the history retains the program that produces it from its strict past. -/
structure Parameters (a : A) (H : ℝ≥0) where
  floor : OrdinaryFloor E a
  (X Xr W v : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  v_pos : 0 < v
  trace_cap : X ≤ Xr
  FW : Fin (N a) → Fin (N a) → ℝ
  Fv : Fin (N a) → Fin (n a) → V a → ℝ
  FW_nonneg : ∀ i j, 0 ≤ FW i j
  Fv_nonneg : ∀ i b t, 0 ≤ Fv i b t
  allowance : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  stream : Set Ω
  measurable : MeasurableSet stream
  failure : ℝ
  mass : 1 - failure ≤ μ.real stream
  inputs : Set (Fin (N a) → ℝ)
  input : ∀ ω ∈ stream, ∀ t ≤ H, E.observed.input t ω a ∈ inputs
  trace_start : ∀ ω ∈ stream, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ Xr
  relation : ∀ s, InCorridorBox 0 X Xr W v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E.observed.member a).drift u q s (.inl (i, j))| ≤ FW i j
  value : ∀ s, InCorridorBox 0 X Xr W v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i b t,
      |assembledDrift (E.observed.member a).drift u q s
        (.inr (.inr (.inl (i, b, t))))| ≤ Fv i b t
  activity_close : ∀ ω ∈ stream, ∀ i,
    max (mindActivity (E.observed.path a 0 ω) i)
      (1 - (E.observed.member a).activity.g) +
      2 * allowance (.inr (.inl i)) < X
  relation_close : ∀ ω ∈ stream, ∀ i j,
    |mindRelation (E.observed.path a 0 ω) i j| + H * FW i j +
      allowance (.inl (i, j)) < W
  value_close : ∀ ω ∈ stream, ∀ i b t,
    |mindValue (E.observed.path a 0 ω) i b t| + H * Fv i b t +
      allowance (.inr (.inr (.inl (i, b, t)))) < v

variable {E} {a : A} {H : ℝ≥0}

namespace Parameters
variable (P : Parameters E a H)

def gauge (t : ℝ≥0) (ω : Ω) :=
  sharpGauge P.X P.W P.v 0 (E.observed.path a t ω)

theorem gauge_continuous (ω : Ω) : Continuous fun t ↦ P.gauge t ω := by
  have hcoord (c) := (continuous_apply c).comp (E.observed.continuous a ω)
  apply continuous_pi
  intro c
  rcases c with ij | (i | (ibt | il)) <;>
    dsimp only [gauge, sharpGauge] <;> fun_prop

theorem gauge_adapted : StronglyAdapted ℱ P.gauge := by
  intro t
  have ht := E.observed.adapted a t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro c
  rcases c with ij | (i | (ibt | il))
  · exact (((measurable_pi_apply _).comp ht.measurable).sub measurable_const).div_const _
  · exact ((measurable_pi_apply _).comp ht.measurable).div_const _
  · exact (((measurable_pi_apply _).comp ht.measurable).sub measurable_const).div_const _
  · exact measurable_const

def stop : Ω → WithTop ℝ≥0 := exitTime P.gauge 1

theorem stop_isStoppingTime : IsStoppingTime ℱ P.stop :=
  isStoppingTime_exitTime P.gauge_adapted P.gauge_continuous 1

/-- This is the finite source's original coordinate bracket at the artificial
first box exit. It is not the bracket of a replacement scalar Brownian motion. -/
def bracket (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ≥0∞ :=
  CompleteProjection.stoppedBracket E a (coordinateWeight c) H P.stop ω

end Parameters

/-- The stopped bracket cap is exactly the printed noise hypothesis. Zero
allowances and zero brackets are admitted independently; a zero allowance
with positive bracket pays the printed price two (hence a vacuous total
bound). Deterministic D4 trace rows incur no probability charge. -/
structure Noise (P : Parameters E a H) where
  cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  bounded : ∀ ω ∈ P.stream, ∀ c, P.bracket c ω ≤ ENNReal.ofReal (cap c)

def Noise.failure {P : Parameters E a H} (Q : Noise P) : ℝ :=
  min 1 (P.failure + ∑ k : Innovation (N a) (n a) (V a),
    rowPrice (P.allowance (innovationCoordinate k)) (Q.cap (innovationCoordinate k)))

end
end MindFormal.A595Finite
