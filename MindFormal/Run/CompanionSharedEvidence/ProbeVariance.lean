import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Tools.CompanionSharedEvidence.ProbeVariance

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter Asymptotics
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Public training records retain every sensed input and every slot of both
actual clocks, including deferrals; they contain no internal-state read. -/
def publicTrainingRecord (H : ℝ≥0) (ω : Ω) :=
  ((fun s : {s : ℝ≥0 // s ≤ H} ↦ E.observed.input s.val ω),
    fun a c j ↦ (E.observed.records H ω a c).val.val j)

/-- An ordinary positive refractory interval, shortened before a live pulse's
expiry. No race or writer has been disabled and no state is reset. -/
structure QuietTraining (H : ℝ≥0) where
  positive : 0 < H
  input : ℝ≥0 → GroupInput A N
  deterministic : ∀ s ≤ H, ∀ ω, E.observed.input s ω = input s
  refractory : ∀ a ω c, H < E.observed.release a ω c
  pulse : ∀ a ω i, E.observed.pulseRemaining a ω i = 0 ∨
    H < E.observed.pulseRemaining a ω i

omit [Fintype J] in
theorem public_training_constant {H : ℝ≥0} (quiet : QuietTraining E H)
    (t : ℝ≥0) (ht : t ≤ H) (ω₀ ω : Ω) :
    publicTrainingRecord E t ω = publicTrainingRecord E t ω₀ := by
  have empty (ω : Ω) (a : A) (c : Bool) (k : ℕ) :
      (E.observed.records t ω a c).val.val k = emptyActionSlot (Fin (N a)) := by
    apply E.observed.native_defers
    intro s hs
    have hrel : (t : ℝ) < E.observed.nativeRelease t ω a c k :=
      (show (t : ℝ) < (E.observed.release a ω c : ℝ) from
        lt_of_le_of_lt ht (quiet.refractory a ω c)).trans_le (le_max_right _ _)
    exact False.elim (not_lt_of_ge (hs.1.trans hs.2) hrel)
  apply Prod.ext
  · funext s
    exact (quiet.deterministic s.val (s.property.trans ht) ω).trans
      (quiet.deterministic s.val (s.property.trans ht) ω₀).symm
  · funext a c j
    change (E.observed.records t ω a c).val.val j =
      (E.observed.records t ω₀ a c).val.val j
    rw [empty ω, empty ω₀]

abbrev ProbeState := ℝ × ((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a))

/-- A specified actual continuation probe, not a freely chosen W decoder.
Its future run and whole finite success instrument include the world return,
both clocks and learning. f agrees on the actual training states with this
success probability; its local smoothness and generator domain stay premises.
The family is needed only at actual training states, not at inadmissible
counterfactual real vectors. -/
structure NativeProbe where
  run : ℝ → Ω → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  sameMember : ∀ t ω a, (run t ω).observed.member a = E.observed.member a
  enteringState : ∀ t ω a ξ, (run t ω).observed.path a 0 ξ =
    E.observed.path a t.toNNReal ω
  enteringRelease : ∀ t ω a c ξ, (run t ω).observed.release a ξ c =
    E.observed.release a ω c - t.toNNReal
  enteringPulse : ∀ t ω a i ξ, (run t ω).observed.pulseRemaining a ξ i =
    E.observed.pulseRemaining a ω i - t.toNNReal
  test : ∀ t ω, A630NativeMargins.FiniteInstrument (X := Bool) (I := Unit) (run t ω).observed
  f : ProbeState (A := A) (N := N) (n := n) (V := V) (Λ := Λ) → ℝ
  native : ∀ t ω, f (t, fun a ↦ E.observed.path a t.toNNReal ω) =
    (μ.map (test t ω).read).real {true}
  measurable : ∀ t, Measurable (fun ω ↦ f (t, fun a ↦ E.observed.path a t.toNNReal ω))

namespace NativeProbe
variable {E} (P : NativeProbe E)

def competence (t : ℝ) (ω : Ω) : ℝ := P.f (t, fun a ↦ E.observed.path a t.toNNReal ω)

omit [Fintype J] in
theorem competence_bounds (t : ℝ) (ω : Ω) : competence P t ω ∈ Icc (0 : ℝ) 1 := by
  rw [competence, P.native]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

omit [Fintype J] in
theorem competence_memLp (t : ℝ) : MemLp (competence P t) 2 μ :=
  memLp_of_bounded (ae_of_all _ (competence_bounds P t))
    (P.measurable t).aestronglyMeasurable 2

/-- The source directions are those of the actual original native amplitude
at the checkpoint, with zero calendar loading. -/
def sourceDirection (ω : Ω) (j : J) : ProbeState (A := A) (N := N) (n := n) (V := V) (Λ := Λ) :=
  (0, fun a c ↦ (E.observed.member a).amplitude
    (E.observed.path a 0 ω, E.observed.input 0 ω a, E.observed.rawMode 0 ω a) c j)

def checkpoint (ω : Ω) : ProbeState (A := A) (N := N) (n := n) (V := V) (Λ := Λ) :=
  (0, fun a ↦ E.observed.path a 0 ω)

def driftDirection (ω : Ω) : ProbeState (A := A) (N := N) (n := n) (V := V) (Λ := Λ) :=
  (1, fun a c ↦ writer E a ω 0 c)

def derivativeDirection (ω : Ω) (j : J) : ℝ :=
  fderiv ℝ P.f (checkpoint (E := E) ω) (sourceDirection (E := E) ω j)

def generatorDrift (ω : Ω) : ℝ :=
  fderiv ℝ P.f (checkpoint (E := E) ω) (driftDirection (E := E) ω)

def directionalHessian (ω : Ω) (j : J) : ℝ :=
  fderiv ℝ (fderiv ℝ P.f) (checkpoint (E := E) ω)
    (sourceDirection (E := E) ω j) (sourceDirection (E := E) ω j)

def generator (ω : Ω) : ℝ := diffusionGenerator (generatorDrift P ω) (directionalHessian P ω)

def squareGenerator (ω : Ω) : ℝ :=
  diffusionGenerator (2 * P.f (checkpoint (E := E) ω) * generatorDrift P ω)
    (fun j ↦ 2*(derivativeDirection P ω j)^2 +
      2*P.f (checkpoint (E := E) ω)*directionalHessian P ω j)

def gamma (ω : Ω) : ℝ := probeGamma (derivativeDirection P ω)

/-- Exactly the printed generator-domain moment assumptions, not the desired
variance formula. Localization/UI and boundary compatibility belong here. -/
structure GeneratorDomain (ω : Ω) : Prop where
  smooth : DifferentiableAt ℝ P.f (checkpoint (E := E) ω)
  twice : DifferentiableAt ℝ (fderiv ℝ P.f) (checkpoint (E := E) ω)
  mean : Tendsto (fun t ↦ ((∫ x, competence P t x ∂μ)-P.f (checkpoint (E := E) ω))/t)
    (𝓝[>] 0) (𝓝 (generator P ω))
  second : Tendsto (fun t ↦ ((∫ x, (competence P t x)^2 ∂μ)-
    (P.f (checkpoint (E := E) ω))^2)/t) (𝓝[>] 0) (𝓝 (squareGenerator P ω))

theorem generator_variance (ω : Ω) (domain : GeneratorDomain P ω) :
    (fun t ↦ variance (competence P t) μ-t*gamma P ω) =o[𝓝[>] 0] (fun t ↦ t) := by
  have h := moment_variance_littleO (fun t ↦ ∫ x, competence P t x ∂μ)
    (fun t ↦ ∫ x, (competence P t x)^2 ∂μ) _ _ _ domain.mean domain.second
  have he : squareGenerator P ω - 2*P.f (checkpoint (E := E) ω)*generator P ω = gamma P ω :=
    generator_square _ _ _ _
  rw [he] at h
  convert h using 2
  rw [variance_eq_sub (competence_memLp P _)]
  rfl

theorem generator_variance_limit (ω : Ω) (domain : GeneratorDomain P ω) :
    Tendsto (fun t ↦ variance (competence P t) μ/t) (𝓝[>] 0) (𝓝 (gamma P ω)) := by
  have h := moment_variance_limit (fun t ↦ ∫ x, competence P t x ∂μ)
    (fun t ↦ ∫ x, (competence P t x)^2 ∂μ) _ _ _ domain.mean domain.second
  have he : squareGenerator P ω - 2*P.f (checkpoint (E := E) ω)*generator P ω = gamma P ω :=
    generator_square _ _ _ _
  rw [he] at h
  convert h using 2
  rw [variance_eq_sub (competence_memLp P _)]
  rfl

/-- The exact optimization statement: all public predictors, an attaining
mean predictor, and its lower bound. The record contains both native clocks. -/
def PublicRisk (t : ℝ≥0) (ω₀ : Ω) : Prop :=
  let X := competence P t
  let R := publicTrainingRecord E t
  (∀ a : _ → ℝ, (∫ ω, (X ω-a (R ω))^2 ∂μ) =
    variance X μ + ((∫ ω, X ω ∂μ)-a (R ω₀))^2) ∧
  (∫ ω, (X ω-(∫ x, X x ∂μ))^2 ∂μ) = variance X μ ∧
  (∀ a : _ → ℝ, variance X μ ≤ ∫ ω, (X ω-a (R ω))^2 ∂μ)

theorem least_public_record {H : ℝ≥0} (quiet : QuietTraining E H)
    (ω₀ : Ω) (domain : GeneratorDomain P ω₀) :
    (∀ t : ℝ≥0, t ≤ H → PublicRisk P t ω₀) ∧
    (fun t ↦ variance (competence P t) μ-t*gamma P ω₀) =o[𝓝[>] 0] (fun t ↦ t) := by
  refine ⟨?_, generator_variance P ω₀ domain⟩
  intro t ht
  exact deterministic_record_risk μ (competence_memLp P t)
    (publicTrainingRecord E t) (publicTrainingRecord E t ω₀)
    (ae_of_all _ (public_training_constant E quiet t ht ω₀))

/-- A second independently driven copy has the same native probe law.
Independence is of these actual outcomes, not newly added observer noise. -/
theorem independent_competence
    {F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (Q : NativeProbe F) (ω₀ : Ω)
    (domain : GeneratorDomain P ω₀)
    (independent : ∀ t, IndepFun (competence P t) (competence Q t) μ)
    (same : ∀ t, IdentDistrib (competence P t) (competence Q t) μ μ) :
    (∀ t, (∫ ω, (competence P t ω-competence Q t ω)^2 ∂μ) =
      2*variance (competence P t) μ) ∧
    (fun t ↦ (∫ ω, (competence P t ω-competence Q t ω)^2 ∂μ)-
      2*t*gamma P ω₀) =o[𝓝[>] 0] (fun t ↦ t) := by
  have exactCopy (t : ℝ) := independent_copy_loss μ
    (competence_memLp P t) (competence_memLp Q t) (independent t) (same t)
  refine ⟨exactCopy, ?_⟩
  have h := (generator_variance P ω₀ domain).const_mul_left (2 : ℝ)
  convert h using 2
  rw [exactCopy]
  ring

/-- A declared private source block is confined to relation coordinates of
the original amplitude. This is a hypothesis about II's actual innovation. -/
def PrivateStructural (ω : Ω) (block : Finset J) : Prop :=
  ∀ j ∈ block, ∀ a c, (sourceDirection (E := E) ω j).2 a (.inr c) = 0

theorem private_native_sensitivity (ω₀ : Ω) (domain : GeneratorDomain P ω₀)
    (block : Finset J) (structural : PrivateStructural (E := E) ω₀ block)
    (j : J) (hj : j ∈ block) (sensitive : derivativeDirection P ω₀ j ≠ 0) :
    PrivateStructural (E := E) ω₀ block ∧
    (∑ k ∈ block, (derivativeDirection P ω₀ k)^2) ≤ gamma P ω₀ ∧
    0 < ∑ k ∈ block, (derivativeDirection P ω₀ k)^2 ∧
    0 < gamma P ω₀ ∧
    ∀ᶠ t in 𝓝[>] 0, 0 < variance (competence P t) μ := by
  obtain ⟨lower, positive, total⟩ := private_coefficient
    (derivativeDirection P ω₀) block j hj sensitive
  exact ⟨structural, lower, positive, total,
    positive_small_time total (generator_variance_limit P ω₀ domain)⟩

theorem private_copy_separation
    {F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (Q : NativeProbe F) (ω₀ : Ω)
    (domain : GeneratorDomain P ω₀) (positive : 0 < gamma P ω₀)
    (independent : ∀ t, IndepFun (competence P t) (competence Q t) μ)
    (same : ∀ t, IdentDistrib (competence P t) (competence Q t) μ μ) :
    ∀ᶠ t in 𝓝[>] 0, 0 < μ {ω | competence P t ω ≠ competence Q t ω} := by
  have hpos := positive_small_time positive (generator_variance_limit P ω₀ domain)
  filter_upwards [hpos] with t ht
  apply positive_square_difference μ
  rw [(independent_competence P Q ω₀ domain independent same).1 t]
  positivity

theorem competence_separation_margin
    {F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (Q : NativeProbe F) (ω₀ : Ω) (t m remainder : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (moment : 2*t*gamma P ω₀-remainder ≤
      ∫ ω, (competence P t ω-competence Q t ω)^2 ∂μ) :
    max 0 (2*t*gamma P ω₀-remainder-m^2)/(1-m^2) ≤
      μ.real {ω | m < |competence P t ω-competence Q t ω|} := by
  have hb (ω : Ω) : (competence P t ω-competence Q t ω)^2 ∈ Icc (0 : ℝ) 1 := by
    have hp := competence_bounds P t ω
    have hq := competence_bounds Q t ω
    refine ⟨sq_nonneg _, ?_⟩
    have lo : 0 ≤ 1-(competence P t ω-competence Q t ω) := by linarith [hp.2, hq.1]
    have hi : 0 ≤ 1+(competence P t ω-competence Q t ω) := by linarith [hp.1, hq.2]
    nlinarith [mul_nonneg lo hi]
  have h := bounded_tail_lower μ _ ((P.measurable t).sub (Q.measurable t) |>.pow_const 2)
    hb (sq_nonneg m) (by nlinarith) moment
  have he : {ω | m^2 < (competence P t ω-competence Q t ω)^2} =
      {ω | m < |competence P t ω-competence Q t ω|} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro hh
    · nlinarith [sq_abs (competence P t ω-competence Q t ω),
        abs_nonneg (competence P t ω-competence Q t ω)]
    · nlinarith [sq_abs (competence P t ω-competence Q t ω),
        abs_nonneg (competence P t ω-competence Q t ω)]
  change max 0 (2*t*gamma P ω₀-remainder-m^2)/(1-m^2) ≤
    μ.real {ω | m^2 < (competence P t ω-competence Q t ω)^2} at h
  rwa [he] at h

end NativeProbe
end
end MindFormal.CompanionSharedEvidence
