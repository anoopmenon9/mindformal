import MindFormal.Example.A617PaperConsumers.FormationRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! 02.1's shared worked completion as an admitted instance: contents `(A,B,C,P,N,Z)`, sensed
`{A,B,C,P,N}`, primary `{P,N}`, acting `{A,B,C}`, one pool; `ν = 100`, `σ = 1`, `g = .1`,
`β = .99`, `η⁺ = η⁻ = 10⁻⁶`, `α = .05`, `ι = .2`, `ω = .3`, both pauses `.2`; one trace and one
value horizon; `ψ = [·]₊`, `R(r) = .001r`, `c(r) = r`, constant gain `M = .01`, `κ = (u_P,u_N)`,
`k(z) = z`, `D(u,q,v) = u + .01q + {u/(1+u) + .01q}S_v/(100(1+S_v))`, `Y = x`,
`O = x + v⁺ - v⁻`; fifty-four independent innovations of one amplitude on every activity,
relation and value coordinate; the common native start `x = r = v = 0`,
`W_AB = W_BC = W_CA = -4`, `W_BA = W_CB = W_AC = -2`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := A617PaperConsumers.Formation.Coord

/-- 02.1's coefficients. -/
def base : RationalMind 6 2 Unit Unit Coord :=
  { A617PaperConsumers.Formation.base with η := fun _ ↦ 1 / 10 ^ 6, actionBar := 3 / 10 }

theorem base_admissible : base.Admissible := by
  refine {
    horizons_nodup := by simp [base, A617PaperConsumers.Formation.base]
    horizons_complete := fun t ↦ by cases t; simp [base, A617PaperConsumers.Formation.base]
    rates_nodup := by simp [base, A617PaperConsumers.Formation.base]
    rates_complete := fun t ↦ by cases t; simp [base, A617PaperConsumers.Formation.base]
    ν_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    σ_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    g_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    g_lt_one := by norm_num [base, A617PaperConsumers.Formation.base]
    β_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    β_lt_one := by norm_num [base, A617PaperConsumers.Formation.base]
    value_dimension := by norm_num
    η_pos := fun b ↦ by norm_num [base]
    τ_pos := fun _ ↦ by norm_num [base, A617PaperConsumers.Formation.base]
    τ_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_pos := fun _ ↦ by norm_num [base, A617PaperConsumers.Formation.base]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [base, A617PaperConsumers.Formation.base]
    driveFocus_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    presence_nonneg := fun _ ↦ by norm_num [base, A617PaperConsumers.Formation.base]
    delivery_nonneg := fun b i ↦ by
      simp only [base, A617PaperConsumers.Formation.base]; split_ifs <;> norm_num
    gainFloor_pos := by norm_num [base, A617PaperConsumers.Formation.base]
    gainWeight_nonneg := fun _ _ ↦ by norm_num [base, A617PaperConsumers.Formation.base]
    gainCap_nonneg := by norm_num [base, A617PaperConsumers.Formation.base]
    primary_sensed := by decide
    attention_nonneg := by norm_num [base, A617PaperConsumers.Formation.base]
    output_nonneg := by norm_num [base, A617PaperConsumers.Formation.base]
    awareness_nonneg := by norm_num [base, A617PaperConsumers.Formation.base]
    pause_pos := fun c ↦ by cases c <;> norm_num [base, A617PaperConsumers.Formation.base]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by
      norm_num [base, A617PaperConsumers.Formation.base, A617PaperConsumers.Formation.loading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i, j), by
      norm_num [base, A617PaperConsumers.Formation.base, A617PaperConsumers.Formation.loading]⟩
    value_noise := fun i t ↦ ⟨0, .inr (.inr (.inl (i, 0, t))), by
      norm_num [base, A617PaperConsumers.Formation.base, A617PaperConsumers.Formation.loading]⟩
    trace_noise := fun _ _ _ ↦ rfl }

/-- The shared completion at innovation amplitude `s`: 02.1's drive and the constant gain `.01`. -/
def mind (s : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  {base.toInstance base_admissible s with
    drive := A617PaperConsumers.Formation.drive, gain := A617PaperConsumers.Formation.gain 0}

/-- 02.1's innovation amplitude. -/
def amplitude : ℝ := 5 / 10 ^ 8

theorem amplitude_pos : 0 < amplitude := by norm_num [amplitude]

theorem gain_eq (z : Unit → Fin 2 → ℝ) : A617PaperConsumers.Formation.gain 0 z = 1 / 100 := by
  simp [A617PaperConsumers.Formation.gain]

theorem regular {s : ℝ} (hs : 0 < s) : PresenceIndependentRegularity (mind s).drift := by
  let A := base.admission base_admissible hs
  refine {A.regular with
    drive := fun q _ ↦ A617PaperConsumers.Formation.drive_branch_regular q
    gain := A617PaperConsumers.Formation.gain_regular 0
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
    have h := A617PaperConsumers.Formation.drive_bounds hu hq v
    change |A617PaperConsumers.Formation.drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨1 / 100, by norm_num, fun z _ ↦ ?_⟩
    change |A617PaperConsumers.Formation.gain 0 z| ≤ _
    rw [gain_eq]; norm_num

/-- Admission of the shared completion: full signed relation and value space, activity reflected
at zero only, equal positive value rates and every original nontrace innovation. -/
theorem admitted {s : ℝ} (hs : 0 < s) : InstanceAdmission (mind s) := by
  let A := base.admission base_admissible hs
  refine {A with
    regular := regular hs
    drive_bounded_lipschitz := A617PaperConsumers.Formation.drive_regular
    drive_nonnegative := fun u hu q hq v ↦
      hu.trans (A617PaperConsumers.Formation.drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ A617PaperConsumers.Formation.drive_input_mono q v
    drive_attended := fun u _ v ↦ A617PaperConsumers.Formation.drive_attended u v
    drive_magnitude_monotone := fun u hu q hq v w h ↦
      A617PaperConsumers.Formation.drive_magnitude_mono hu hq h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by
      norm_num [mind, A617PaperConsumers.Formation.drive, Saturation.ratio]
    gain_positive := fun z _ ↦ by change 0 < A617PaperConsumers.Formation.gain 0 z
                                  rw [gain_eq]; norm_num
    gain_monotone := A617PaperConsumers.Formation.gain_mono le_rfl}
  intro u hu q hq v b t
  refine ⟨u + 201 / 10000, fun r ↦ ?_⟩
  have hall (w : A617PaperConsumers.Formation.Values) :
      |A617PaperConsumers.Formation.drive u q w| ≤ u + 201 / 10000 := by
    have h := A617PaperConsumers.Formation.drive_bounds hu hq w
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  exact hall _

theorem noise_positive {s : ℝ} (hs : 0 < s) (z : InstanceArguments 6 2 Unit Unit) :
    (∀ i, 0 < (mind s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind s).amplitude z (.inr (.inr (.inl (i, b, t))))
      (.inr (.inr (.inl (i, b, t))))) := by
  simpa [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base,
    A617PaperConsumers.Formation.loading] using
    (show (∀ _ : Fin 6, 0 < s) ∧ (∀ _ _ : Fin 6, 0 < s) ∧
      (∀ (_ : Fin 6) (_ : Fin 2) (_ : Unit), 0 < s) from
      ⟨fun _ ↦ hs, fun _ _ ↦ hs, fun _ _ _ ↦ hs⟩)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The shared completion's experiment in a constructed world, from the common native start. -/
def experimentWorld (s : ℝ) (hs : 0 < s)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (H : ℝ≥0)
    (W : ConstructedWorld (mind s) B) : StateExperiment Ω 6 2 Unit Unit Coord where
  mind := mind s
  admission := admitted hs
  ground := B
  completed := hB
  world := W
  start := ⟨fun _ ↦ A617PaperConsumers.Formation.start, measurable_const⟩
  start_sq := by let := B.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ s
  bound_pos := fun _ ↦ hs
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base,
        A617PaperConsumers.Formation.loading, sq_nonneg, apply_ite]

end
end MindFormal.A705SupportPrograms.Shared
