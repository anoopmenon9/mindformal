import MindFormal.Example.PageFamily
import MindFormal.Example.BaseInstance
set_option linter.style.header false

/-! The original scalar, flat-gain, value-independent TR/PAGE corners. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord (N : ℕ) := CoordinateIndex (Fin N) 1 Unit Unit
abbrev Values := Fin 1 → Unit → ℝ

/-- The named primitive holds of the old scalar corners. A source map permits
TR3's correlated preparation while the identity map gives the independent corners. -/
structure Parameters (N : ℕ) where
  activity : ActivityParameters
  β : ℝ
  focus : ℝ
  residue : ℝ
  gain : ℝ
  rate : ℝ
  saturated : Bool
  κ : (Fin N → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)
  awareness : ℝ
  attention : ℝ
  action : ℝ
  outputs : Fin N → Bool
  pause : Bool → ℝ
  noise : Coord N → ℝ
  source : Coord N → Coord N
  β_pos : 0 < β
  β_lt_one : β < 1
  focus_pos : 0 < focus
  gain_pos : 0 < gain
  rate_pos : 0 < rate
  awareness_nonneg : 0 ≤ awareness
  pause_pos : ∀ c, 0 < pause c
  noise_pos : ∀ c, 0 < noise c
  κ_nonnegative : ∀ u, 0 ≤ u → 0 ≤ κ u

variable {N : ℕ}

def matrix (P : Parameters N) (c j : Coord N) : ℝ := match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = P.source c then P.noise c else 0

def drive (a u q : ℝ) (_v : Values) : ℝ := u + a * q

def driveMap (a : ℝ) : (ℝ × ℝ × Values) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × Values) + a •
    ((ContinuousLinearMap.fst ℝ ℝ Values).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Values)))

def mind (P : Parameters N) : EquationInstance N 1 Unit Unit (Coord N) where
  activity := P.activity
  transform := positivePartTransform
  β := P.β
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.rate
  sensed := Finset.univ
  primary := Finset.univ
  drive := drive P.focus
  residue := fun r ↦ P.residue * r ()
  presence := PageFamily.presence P.saturated
  delivery := fun u ↦ P.κ (PageFamily.primaryInput u)
  response := id
  gain := fun _ ↦ P.gain
  reads := {
    attention := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
    output := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
    outputs := P.outputs
    awarenessBar := P.awareness
    attentionBar := P.attention
    actionBar := P.action }
  pause := P.pause
  amplitude := fun _ ↦ matrix P

/-- Primitive regularity includes the exact flat gain and scalar delivery. -/
theorem regular (P : Parameters N) : PresenceIndependentRegularity (mind P).drift := by
  let R : (Unit → ℝ) →L[ℝ] ℝ := P.residue • ContinuousLinearMap.proj ()
  refine {
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    drive := fun q _ ↦ admitted_lipschitz_on_balls
      (LipschitzWith.prod_fst.add (LipschitzWith.const (P.focus * q))) _
    residue := admitted_lipschitz_on_balls R.lipschitzWith _
    presence := fun _ _ ↦ ⟨1, (PageFamily.presence_lipschitz P.saturated).mono inter_subset_left⟩
    reward := admitted_lipschitz_on_balls P.κ.toContinuousLinearMap.lipschitzWith _
    response := LipschitzWith.id.locallyLipschitz
    gain := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    beta_nonnegative := P.β_pos.le
    beta_le_one := P.β_lt_one.le
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz P.κ.toContinuousLinearMap.lipschitzWith _
    response_growth := ⟨1, by norm_num, fun z ↦ by change ‖z‖ ≤ 1 * (1 + ‖z‖); simp⟩
    gain_bound := ⟨P.gain, P.gain_pos.le, fun _ _ ↦ (abs_of_pos P.gain_pos).le⟩ }
  refine ⟨1 + P.focus, by linarith [P.focus_pos], fun u hu q hq v ↦ ?_⟩
  change |u + P.focus * q| ≤ _
  rcases hq with rfl | hq
  · simp only [mul_zero, add_zero, abs_of_nonneg hu]
    nlinarith [norm_nonneg v, P.focus_pos]
  · have hq' : q = 1 := hq
    rw [hq', mul_one, abs_of_nonneg (by linarith [P.focus_pos])]
    nlinarith [norm_nonneg v, P.focus_pos]

/-- Full admission is derived for every old-corner primitive parameter,
including positive rows with permitted singular covariance. -/
theorem admission (P : Parameters N) : InstanceAdmission (mind P) := by
  let R : (Unit → ℝ) →L[ℝ] ℝ := P.residue • ContinuousLinearMap.proj ()
  let D := P.κ.toContinuousLinearMap.comp PageFamily.primaryInput
  have hread : LipschitzWith 1 (fun z : NativeReadState 1 Unit ↦ z.val.1) := by
    exact LipschitzWith.of_dist_le_mul fun x y ↦
      LipschitzWith.prod_fst.dist_le_mul x.val y.val
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 1 Unit,
      |z.val.1| ≤ K * (1 + ‖z.val‖) := by
    refine ⟨1, by norm_num, fun z ↦ ?_⟩
    have h := norm_fst_le z.val
    simpa only [Real.norm_eq_abs, one_mul] using h.trans (by linarith)
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [mind]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun _ ↦ by norm_num [mind]
    binding_positive := P.β_pos
    binding_lt_one := P.β_lt_one
    awareness_nonnegative := P.awareness_nonneg
    pause_positive := P.pause_pos
    primary_sensed := fun _ h ↦ h
    regular := regular P
    drive_bounded_lipschitz := admitted_lipschitz_on_balls (driveMap P.focus).lipschitzWith _
    presence_differentiable := fun r hr ↦
      (PageFamily.presence_deriv P.saturated r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := PageFamily.presence_derivative_regular P.saturated
    transform_bounded_lipschitz := admitted_lipschitz_on_balls oneContent_primitives_lipschitz.1 _
    response_bounded_lipschitz := admitted_lipschitz_on_balls LipschitzWith.id _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨1, hread.lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦ ⟨1, hread.lipschitzOnWith⟩
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    residue_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    presence_growth := PageFamily.presence_growth P.saturated
    delivery_lipschitz := admitted_lipschitz_on_balls D.lipschitzWith _
    delivery_growth := primitiveGrowth_of_lipschitz D.lipschitzWith _
    attention_lipschitz := hread.locallyLipschitz
    output_lipschitz := hread.locallyLipschitz
    attention_growth := hg
    output_growth := hg
    drive_nonnegative := ?_
    drive_input_monotone := fun _ _ _ _ _ _ _ h ↦ by
      dsimp [mind, drive]; linarith
    drive_attended := ?_
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ _ _ _ ↦ ⟨|u + P.focus * q|, fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ by simp [mind, drive]
    presence_nonnegative := (PageFamily.presence_order P.saturated).1
    presence_monotone := (PageFamily.presence_order P.saturated).2.1
    presence_zero := (PageFamily.presence_order P.saturated).2.2
    gain_positive := fun _ _ ↦ P.gain_pos
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    delivery_nonnegative := fun u hu ↦ P.κ_nonnegative _ (fun i ↦ hu ⟨i, Finset.mem_univ i⟩)
    delivery_zero := map_zero _
    response_zero := rfl
    response_monotone := ?_
    attention_activity_monotone := fun _ _ _ h ↦ h
    output_activity_monotone := fun _ _ _ h ↦ h
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    amplitude_lipschitz := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · intro u hu q hq _
    rcases hq with rfl | hq
    · simpa [mind, drive] using hu
    · change q = 1 at hq
      simp only [mind, drive, hq, mul_one]
      linarith [P.focus_pos]
  · intro u q v
    change u + P.focus * 0 < u + P.focus * 1
    nlinarith [P.focus_pos]
  · intro b j
    have h : b = j := Subsingleton.elim _ _
    subst b
    exact Or.inl (fun v a b hab ↦ by simpa [mind] using hab)
  · refine ⟨∑ c, P.noise c, fun z _ i ↦ ?_⟩
    have hp : 0 ≤ ∑ c, P.noise c := Finset.sum_nonneg (fun c _ ↦ (P.noise_pos c).le)
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro j
    change ‖if j = P.source (.inr (.inl i)) then P.noise (.inr (.inl i)) else 0‖ ≤ _
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (P.noise_pos _)]
      exact Finset.single_le_sum (fun c _ ↦ (P.noise_pos c).le) (Finset.mem_univ _)
    · simpa using hp
  · intro z _ i h
    have hh := congrFun h (P.source (.inr (.inl i)))
    exact (P.noise_pos _).ne' (by simpa [mind, matrix] using hh)
  · intro z _ i j h
    have hh := congrFun h (P.source (.inl (i,j)))
    exact (P.noise_pos _).ne' (by simpa [mind, matrix] using hh)
  · intro z _ i t h
    have hh := congrFun (congrFun h 0) (P.source (.inr (.inr (.inl (i,0,t)))))
    exact (P.noise_pos _).ne' (by simpa [mind, matrix] using hh)

def constantNoise (P : Parameters N) : ConstantInstanceNoise (mind P) :=
  ⟨matrix P, fun _ ↦ rfl⟩

end
end MindFormal.PageReductions.Flat
