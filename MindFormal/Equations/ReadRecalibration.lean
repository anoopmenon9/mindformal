import MindFormal.Equations.UnitTransport
set_option linter.style.header false

/-! Arbitrary strictly increasing native read recalibrations. The entry's
hold is exactly regularity of the two composed reads; all other admission
clauses follow from the original instance. Positive affine recalibrations
satisfy that hold from the original admission. -/
namespace MindFormal
noncomputable section
open Set
open scoped NNReal
namespace ReadRecalibration
variable {N n : ℕ} {T Λ J : Type*} [Fintype T]

/-- Recalibrate each read and its threshold together, fixing the awareness
threshold and the output mask. Only composed-read continuity is needed here. -/
def recalibrate (I : EquationInstance N n T Λ J) (hO hY : ℝ → ℝ)
    (hOL : LocallyLipschitz (hO ∘ I.reads.output))
    (hYL : LocallyLipschitz (hY ∘ I.reads.attention)) : EquationInstance N n T Λ J :=
  { I with reads := {
      attention := ⟨hY ∘ I.reads.attention, hYL.continuous⟩
      output := ⟨hO ∘ I.reads.output, hOL.continuous⟩
      outputs := I.reads.outputs
      awarenessBar := I.reads.awarenessBar
      attentionBar := hY I.reads.attentionBar
      actionBar := hO I.reads.actionBar } }

omit [Fintype T] in
/-- Increasing scalar recalibration preserves every allowed value-read direction. -/
theorem read_monotone (h : ℝ → ℝ) (hh : StrictMono h)
    {f : NativeReadState n T → ℝ} (hf : ReadValueMonotone f) :
    ReadValueMonotone (h ∘ f) := by
  intro b t
  rcases hf b t with hm | hm
  · exact Or.inl (fun x v ↦ hh.monotone.comp (hm x v))
  · exact Or.inr (fun x v ↦ hh.monotone.comp_antitone (hm x v))

variable [Fintype Λ] [Fintype J]

/-- Admission of a general increasing recalibration follows from the
original admission and the entry's composed-read regularity hold. -/
theorem admitted {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (hO hY : ℝ → ℝ) (hOm : StrictMono hO) (hYm : StrictMono hY)
    (hOL : LocallyLipschitz (hO ∘ I.reads.output))
    (hYL : LocallyLipschitz (hY ∘ I.reads.attention))
    (hOB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (hO ∘ I.reads.output) {z | ‖z.val‖ ≤ R})
    (hYB : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (hY ∘ I.reads.attention) {z | ‖z.val‖ ≤ R})
    (hOG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hO (I.reads.output z)| ≤ K * (1 + ‖z.val‖))
    (hYG : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hY (I.reads.attention z)| ≤ K * (1 + ‖z.val‖)) :
    InstanceAdmission (recalibrate I hO hY hOL hYL) := by
  exact {
    value_dimension := A.value_dimension
    horizon_positive := A.horizon_positive
    horizon_distinct := A.horizon_distinct
    rate_positive := A.rate_positive
    rate_distinct := A.rate_distinct
    learning_positive := A.learning_positive
    binding_positive := A.binding_positive
    binding_lt_one := A.binding_lt_one
    awareness_nonnegative := A.awareness_nonnegative
    pause_positive := A.pause_positive
    primary_sensed := A.primary_sensed
    regular := A.regular
    drive_bounded_lipschitz := A.drive_bounded_lipschitz
    presence_differentiable := A.presence_differentiable
    presence_derivative_lipschitz := A.presence_derivative_lipschitz
    transform_bounded_lipschitz := A.transform_bounded_lipschitz
    response_bounded_lipschitz := A.response_bounded_lipschitz
    attention_bounded_lipschitz := hYB
    output_bounded_lipschitz := hOB
    transform_growth := A.transform_growth
    residue_growth := A.residue_growth
    presence_growth := A.presence_growth
    delivery_lipschitz := A.delivery_lipschitz
    delivery_growth := A.delivery_growth
    attention_lipschitz := hYL
    output_lipschitz := hOL
    attention_growth := hYG
    output_growth := hOG
    drive_nonnegative := A.drive_nonnegative
    drive_input_monotone := A.drive_input_monotone
    drive_attended := A.drive_attended
    drive_magnitude_monotone := A.drive_magnitude_monotone
    drive_magnitude_bounded := A.drive_magnitude_bounded
    drive_zero := A.drive_zero
    presence_nonnegative := A.presence_nonnegative
    presence_monotone := A.presence_monotone
    presence_zero := A.presence_zero
    gain_positive := A.gain_positive
    gain_monotone := A.gain_monotone
    delivery_nonnegative := A.delivery_nonnegative
    delivery_zero := A.delivery_zero
    response_zero := A.response_zero
    response_monotone := A.response_monotone
    attention_activity_monotone := fun v ↦ hYm.monotone.comp (A.attention_activity_monotone v)
    attention_value_monotone := read_monotone hY hYm A.attention_value_monotone
    output_activity_monotone := fun v ↦ hOm.monotone.comp (A.output_activity_monotone v)
    output_value_monotone := read_monotone hO hOm A.output_value_monotone
    amplitude_lipschitz := A.amplitude_lipschitz
    amplitude_growth := A.amplitude_growth
    activity_amplitude_bounded := A.activity_amplitude_bounded
    activity_noise_present := A.activity_noise_present
    relation_noise_present := A.relation_noise_present
    value_noise_present := A.value_noise_present
    trace_noise_zero := A.trace_noise_zero }

/-- The affine scalar map has the same Lipschitz constant as its linear part. -/
theorem affine_lipschitz (a b : ℝ) : LipschitzWith ‖a‖₊ (fun x : ℝ ↦ a * x + b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  have he : a * x + b - (a * y + b) = a * (x-y) := by ring
  rw [he, abs_mul]

/-- Affine postcomposition gives a local Lipschitz read. -/
theorem affine_local (a b : ℝ) {f : NativeReadState n T → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz ((fun x ↦ a*x+b) ∘ f) :=
  (affine_lipschitz a b).locallyLipschitz.comp hf

/-- Affine postcomposition preserves the read's bounded-set regularity. -/
theorem affine_balls (a b : ℝ) {f : NativeReadState n T → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K f {z | ‖z.val‖ ≤ R}) :
    ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K ((fun x ↦ a*x+b) ∘ f) {z | ‖z.val‖ ≤ R} := by
  intro R hR
  obtain ⟨K,hK⟩ := hf R hR
  exact ⟨‖a‖₊ * K, (affine_lipschitz a b).comp_lipschitzOnWith hK⟩

/-- An affine offset adds a finite constant to the original read-growth bound. -/
theorem affine_growth (a b : ℝ) {f : NativeReadState n T → ℝ}
    (hf : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f z| ≤ K * (1 + ‖z.val‖)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |a * f z + b| ≤ K * (1 + ‖z.val‖) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨|a| * K + |b|, by positivity, fun z ↦ ?_⟩
  calc
    _ ≤ |a| * |f z| + |b| := by simpa [abs_mul] using abs_add_le (a*f z) b
    _ ≤ |a| * (K * (1 + ‖z.val‖)) + |b| := by gcongr; exact hf z
    _ ≤ _ := by nlinarith [abs_nonneg b, norm_nonneg z.val]

/-- Positive affine recalibrations satisfy the entire composed-read hold;
there is no admission hypothesis for the recalibrated reads. -/
theorem affine_admitted {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (aO bO aY bY : ℝ) (hO : 0 < aO) (hY : 0 < aY) :
    InstanceAdmission (recalibrate I (fun x ↦ aO*x+bO) (fun x ↦ aY*x+bY)
      (affine_local aO bO A.output_lipschitz) (affine_local aY bY A.attention_lipschitz)) :=
  admitted A (fun x ↦ aO*x+bO) (fun x ↦ aY*x+bY)
    (fun x y h ↦ by change aO*x+bO < aO*y+bO; nlinarith)
    (fun x y h ↦ by change aY*x+bY < aY*y+bY; nlinarith)
    (affine_local aO bO A.output_lipschitz) (affine_local aY bY A.attention_lipschitz)
    (affine_balls aO bO A.output_bounded_lipschitz)
    (affine_balls aY bY A.attention_bounded_lipschitz)
    (affine_growth aO bO A.output_growth) (affine_growth aY bY A.attention_growth)

end ReadRecalibration
end
end MindFormal
