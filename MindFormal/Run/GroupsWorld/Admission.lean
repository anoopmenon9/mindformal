import MindFormal.Equations.AdmittedMind
import MindFormal.Tools.GroupsWorld.HilbertLoading
set_option linter.style.header false

/-! Native admission with countable square-summable original loading rows.
The deterministic fields are the existing primitive admission conditions;
noise regularity uses the full Hilbert--Schmidt map on the physical domain. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]

/-- The native admission conditions independent of the source bank. -/
structure DeterministicAdmission (I : EquationInstance N n V Λ J) : Prop where
  value_dimension : 1 ≤ n
  horizon_positive : ∀ t, 0 < I.τ t
  horizon_distinct : Function.Injective I.τ
  rate_positive : ∀ l, 0 < I.rate l
  rate_distinct : Function.Injective I.rate
  learning_positive : ∀ b, 0 < I.η b
  binding_positive : 0 < I.β
  binding_lt_one : I.β < 1
  awareness_nonnegative : 0 ≤ I.reads.awarenessBar
  pause_positive : ∀ c, 0 < I.pause c
  primary_sensed : I.primary ⊆ I.sensed
  regular : PresenceIndependentRegularity I.drift
  drive_bounded_lipschitz : LipschitzOnBalls
    (fun z : ℝ × ℝ × (Fin n → V → ℝ) ↦ I.drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)}
  presence_differentiable : DifferentiableOn ℝ I.presence {r | 0 ≤ r}
  presence_derivative_lipschitz :
    LipschitzOnBalls (fderivWithin ℝ I.presence {r | 0 ≤ r}) {r | 0 ≤ r}
  transform_bounded_lipschitz : LipschitzOnBalls I.transform.ψ univ
  response_bounded_lipschitz : LipschitzOnBalls I.response univ
  attention_bounded_lipschitz : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K I.reads.attention {z | ‖z.val‖ ≤ R}
  output_bounded_lipschitz : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K I.reads.output {z | ‖z.val‖ ≤ R}
  transform_growth : PrimitiveGrowth I.transform.ψ univ
  residue_growth : PrimitiveGrowth I.residue {r | 0 ≤ r}
  presence_growth : PrimitiveGrowth I.presence {r | 0 ≤ r}
  delivery_lipschitz : LipschitzOnBalls I.delivery {u | 0 ≤ u}
  delivery_growth : PrimitiveGrowth I.delivery {u | 0 ≤ u}
  attention_lipschitz : LocallyLipschitz I.reads.attention
  output_lipschitz : LocallyLipschitz I.reads.output
  attention_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |I.reads.attention z| ≤ K*(1+‖z.val‖)
  output_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |I.reads.output z| ≤ K*(1+‖z.val‖)
  drive_nonnegative : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v, 0 ≤ I.drive u q v
  drive_input_monotone : ∀ q ∈ ({0,1} : Set ℝ), ∀ v, MonotoneOn (fun u ↦ I.drive u q v) (Ici 0)
  drive_attended : ∀ u, 0 ≤ u → ∀ v, I.drive u 0 v < I.drive u 1 v
  drive_magnitude_monotone : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
    (∀ b t, |v b t| ≤ |w b t|) → I.drive u q v ≤ I.drive u q w
  drive_magnitude_bounded : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v b t,
    ∃ K : ℝ, ∀ r : ℝ, |I.drive u q (Function.update v b (Function.update (v b) t r))| ≤ K
  drive_zero : ∀ v, I.drive 0 0 v = 0
  presence_nonnegative : ∀ r, 0 ≤ r → 0 ≤ I.presence r
  presence_monotone : MonotoneOn I.presence {r | 0 ≤ r}
  presence_zero : I.presence 0 = 0
  gain_positive : ∀ z, 0 ≤ z → 0 < I.gain z
  gain_monotone : MonotoneOn I.gain {z | 0 ≤ z}
  delivery_nonnegative : ∀ u, 0 ≤ u → 0 ≤ I.delivery u
  delivery_zero : I.delivery 0 = 0
  response_zero : I.response 0 = 0
  response_monotone : ∀ b j,
    (∀ v, Monotone (fun r : ℝ ↦ I.response (Function.update v j r) b)) ∨
    (∀ v, Antitone (fun r : ℝ ↦ I.response (Function.update v j r) b))
  attention_activity_monotone : ∀ v, Monotone (fun x : ℝ≥0 ↦
    I.reads.attention ⟨(x,v),x.coe_nonneg⟩)
  attention_value_monotone : ReadValueMonotone I.reads.attention
  output_activity_monotone : ∀ v, Monotone (fun x : ℝ≥0 ↦
    I.reads.output ⟨(x,v),x.coe_nonneg⟩)
  output_value_monotone : ReadValueMonotone I.reads.output

/-- The primitive amplitude against the same original sources, with its full
row geometry. `coordinate` identifies coefficient data only; it contains no
solution, record, kernel or native-run identity. -/
structure HSInstanceAdmission (I : EquationInstance N n V Λ J) extends
    DeterministicAdmission I where
  rows : InstanceArguments N n V Λ → HilbertLoading (CoordinateIndex (Fin N) n V Λ) J
  coordinate : ∀ z i j, rows z i j = I.amplitude z i j
  amplitude_lipschitz : LipschitzOnBalls rows instanceArgumentDomain
  amplitude_growth : PrimitiveGrowth rows instanceArgumentDomain
  activity_amplitude_bounded : ∃ K : ℝ, ∀ z ∈ instanceArgumentDomain, ∀ i,
    ‖rows z (.inr (.inl i))‖ ≤ K
  activity_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i,
    I.amplitude z (.inr (.inl i)) ≠ 0
  relation_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i j,
    I.amplitude z (.inl (i,j)) ≠ 0
  value_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i t,
    (fun b j ↦ I.amplitude z (.inr (.inr (.inl (i,b,t)))) j) ≠ 0
  trace_noise_zero : ∀ z i l j, I.amplitude z (.inr (.inr (.inr (i,l)))) j = 0

/-- The actual presence derivative supplies physical coefficient regularity;
there is no auxiliary gradient-identity premise. -/
theorem HSInstanceAdmission.physical_regular {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) : PhysicalCoefficientRegularity I.drift := by
  exact canonicalPresence_regular_of_primitives I.drift hI.regular
    hI.presence_derivative_lipschitz

theorem HSInstanceAdmission.trace_rows_zero {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) (z : InstanceArguments N n V Λ) (i : Fin N) (l : Λ) :
    hI.rows z (.inr (.inr (.inr (i,l)))) = 0 := by
  apply Subtype.ext
  funext j
  exact (hI.coordinate z _ j).trans (hI.trace_noise_zero z i l j)

end
end MindFormal.GroupsWorld
