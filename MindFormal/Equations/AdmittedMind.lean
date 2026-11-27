import MindFormal.Equations.AssembledDrift
import MindFormal.Equations.CanonicalPresence
import MindFormal.Equations.NativeReads
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.12, EQUATIONS D13/C3: all allowed amplitude arguments, with no time,
external history, reward label or future randomness argument. -/
abbrev InstanceArguments (N n : ℕ) (T Λ : Type*) :=
  MindState (Fin N) n T Λ × (Fin N → ℝ) × (Fin N → ℝ)

/-- 02.12, EQUATIONS D2/D4/D11 and I: the physical state, nonnegative
input and binary native attention domain of a general noise coefficient. -/
def instanceArgumentDomain {N n : ℕ} {T Λ : Type*} : Set (InstanceArguments N n T Λ) :=
  {z | PhysicalMindState z.1 ∧ 0 ≤ z.2.1 ∧ ∀ i, z.2.2 i ∈ ({0,1} : Set ℝ)}

/-- 02.12, EQUATIONS D13: an instance is one choice of finite contents
(Fin N in its chosen priority order), n, finite horizon/trace/source index
sets, every coefficient, thresholds, masks and the general amplitude function.
The index choices are parameters of this ONE object. Admission, probability
ground, world, start and reference certificates are separate. Numerical horizon
and trace values need not yet satisfy admission. Delivery has only primary
channel arguments. Amplitudes may depend on state, input and attention. -/
structure EquationInstance (N n : ℕ) (T Λ J : Type*) where
  activity : ActivityParameters
  transform : InputTransform
  β : ℝ
  η : Fin n → ℝ
  τ : T → ℝ
  rate : Λ → ℝ
  sensed : Finset (Fin N)
  primary : Finset (Fin N)
  drive : ℝ → ℝ → (Fin n → T → ℝ) → ℝ
  residue : (Λ → ℝ) → ℝ
  presence : (Λ → ℝ) → ℝ
  delivery : ({i // i ∈ primary} → ℝ) → Fin n → ℝ
  response : (Fin n → ℝ) → Fin n → ℝ
  gain : (T → Fin n → ℝ) → ℝ
  reads : PhysicalNativeReads N n T
  pause : Bool → ℝ
  amplitude : InstanceArguments N n T Λ → CoordinateIndex (Fin N) n T Λ → J → ℝ

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- 02.12, EQUATIONS §2/§3: the solver coefficients are computed from
one instance. Delivery literally restricts u to B; the presence derivative
is calculated from c rather than independently chosen or hypothesized. -/
def EquationInstance.drift (I : EquationInstance N n T Λ J) :
    MindDriftData (Fin N) n T Λ where
  activity := I.activity
  transform := I.transform
  β := I.β
  η := I.η
  τ := I.τ
  rate := I.rate
  drive := I.drive
  residue := I.residue
  presence := I.presence
  presenceDerivative := canonicalPresenceGradient I.presence
  reward := fun u ↦ I.delivery (fun i ↦ u i.val)
  response := I.response
  gain := I.gain

/-- 02.12, C1: global linear growth on the stated domain of a primitive.
This is not a growth requirement on the products in the assembled drift. -/
def PrimitiveGrowth {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (domain : Set E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ domain, ‖f z‖ ≤ K*(1+‖z‖)

/-- 02.12, §4/§5: a value coordinate may have either monotone direction;
the direction is fixed for that coordinate, uniformly in all other arguments. -/
def ReadValueMonotone (f : NativeReadState n T → ℝ) : Prop :=
  ∀ b t, (∀ x : ℝ≥0, ∀ v, Monotone (fun r : ℝ ↦
    f ⟨(x,Function.update v b (Function.update (v b) t r)),x.coe_nonneg⟩)) ∨
    (∀ x : ℝ≥0, ∀ v, Antitone (fun r : ℝ ↦
      f ⟨(x,Function.update v b (Function.update (v b) t r)),x.coe_nonneg⟩))

/-- 02.12, EQUATIONS admission at the primitive grain. C1 includes each
chosen primitive, physical-domain derivative regularity and general amplitudes;
C2 uses nonzero activity/relation ROWS and nonzero content/horizon value
MATRICES, not the stronger requirement of every value scalar being noisy.
These rows are coefficients against the independent standard source basis in
EquationGround. C3 is enforced by the function types. No world, run, start,
reference, scalar-passage law or behavioral conclusion is a field. -/
structure InstanceAdmission (I : EquationInstance N n T Λ J) : Prop where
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
    (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ I.drive z.1 z.2.1 z.2.2)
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
  amplitude_lipschitz : LipschitzOnBalls I.amplitude instanceArgumentDomain
  amplitude_growth : PrimitiveGrowth I.amplitude instanceArgumentDomain
  activity_amplitude_bounded : ∃ K : ℝ, ∀ z ∈ instanceArgumentDomain, ∀ i,
    ‖I.amplitude z (.inr (.inl i))‖ ≤ K
  activity_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i,
    I.amplitude z (.inr (.inl i)) ≠ 0
  relation_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i j,
    I.amplitude z (.inl (i,j)) ≠ 0
  value_noise_present : ∀ z ∈ instanceArgumentDomain, ∀ i t,
    (fun b j ↦ I.amplitude z (.inr (.inr (.inl (i,b,t)))) j) ≠ 0
  trace_noise_zero : ∀ z i l j, I.amplitude z (.inr (.inr (.inr (i,l)))) j = 0

/-- 02.12, constant-noise constructor restriction: the amplitude is the
same fixed matrix at every state/input/focus argument. This is NOT admission. -/
structure ConstantInstanceNoise (I : EquationInstance N n T Λ J) where
  matrix : CoordinateIndex (Fin N) n T Λ → J → ℝ
  constant : ∀ z, I.amplitude z = matrix

omit [Fintype T] [Fintype J] in
/-- 02.12, §3 primary-channel binding: the compiled reward reads exactly
the instance's declared primary restriction, for every real extension input.
No full-array reward or identification premise is separately supplied. -/
theorem instance_reward_primary (I : EquationInstance N n T Λ J) (u : Fin N → ℝ) :
    I.drift.reward u = I.delivery (fun i ↦ u i.val) := by
  rfl

end
end MindFormal
