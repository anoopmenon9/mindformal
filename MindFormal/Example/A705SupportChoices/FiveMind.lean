import MindFormal.Equations.RationalMind

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 §3/§5: the five minds of the prepared example, as admitted data. Each mind has
three contents: `0` the old act, `1` the new act (both output ports), `2` the primary port on
which the world returns the payoff of the mind's own act. Two value kinds with unequal
positive rates `221/5000` and `1/10`; one horizon and one trace rate; nonconstant bounded
surprise gain; a drive with strictly positive pulse and value coefficients,
`D(u,q,v) = u + q/10⁹ + u Σ v²/(1+v²)/10⁹`; the action read `O = x + v₀/100`; every link,
activity and value coordinate loads its own one of the 90 original sources (mind `k` sources
`18k … 18k+17`); traces none. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set RationalMind
open scoped NNReal BigOperators

/-- The own source of each noisy coordinate of one mind: links `0–8`, activities
`9–11`, values `12–17`; traces have none. -/
def fiveSource : CoordinateIndex (Fin 3) 2 Unit Unit → Option (Fin 18)
  | .inl (i, j) => some ⟨3 * i.val + j.val, by omega⟩
  | .inr (.inl i) => some ⟨9 + i.val, by omega⟩
  | .inr (.inr (.inl (i, b, _))) => some ⟨12 + 2 * i.val + b.val, by omega⟩
  | .inr (.inr (.inr _)) => none

/-- Mind `k`'s unit loading of its coordinates on the 90 sources. -/
def fiveLoading (k : Fin 5) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 90) : ℚ :=
  match fiveSource c with
  | some s => if j.val = s.val + 18 * k.val then 1 else 0
  | none => 0

/-- The learning rate of the compared value kind. -/
def eta0 : ℚ := 221 / 5000

/-- Mind `k`'s rational data (its drive is replaced below by the value-dependent drive). -/
def fiveData (k : Fin 5) : RationalMind 3 2 Unit Unit (Fin 90) where
  horizons := [()]
  rates := [()]
  ν := 10
  σ := 1
  g := 1 / 10
  β := 1 / 2
  η := fun b ↦ if b = 0 then eta0 else 1 / 10
  τ := fun _ ↦ 1
  rate := fun _ ↦ 20
  driveInput := 1
  driveFocus := 1 / 10 ^ 9
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i.val = 2 then (if b = 0 then 4000 else 1000) else 0
  response := fun b b' ↦ if b = b' then 1 else 0
  gainFloor := 1 / 10 ^ 12
  gainWeight := fun _ _ ↦ 1 / 10 ^ 12
  gainCap := 1
  sensed := Finset.univ
  primary := {2}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 / 100 else 0
  outputs := fun i ↦ decide (i.val < 2)
  awarenessBar := 1 / 100
  attentionBar := 1 / 20
  actionBar := 3 / 20
  pause := fun c ↦ if c then 1 / 2 else 105
  loading := fiveLoading k
  start := fun _ ↦ 0
  schedule := []

theorem fiveData_admissible (k : Fin 5) : (fiveData k).Admissible := by
  fin_cases k <;> decide +kernel

/-- The value-dependent drive: input, a strictly positive pulse coefficient and a strictly
positive bounded value-magnitude coefficient. -/
def fiveDrive (u q : ℝ) (v : Fin 2 → Unit → ℝ) : ℝ :=
  u + q / 10 ^ 9 + u * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) / 10 ^ 9

theorem sq_share_nonneg (r : ℝ) : 0 ≤ r ^ 2 / (1 + r ^ 2) := by positivity

theorem sq_share_lt_one (r : ℝ) : r ^ 2 / (1 + r ^ 2) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

theorem sq_share_mono {r s : ℝ} (h : |r| ≤ |s|) : r ^ 2 / (1 + r ^ 2) ≤ s ^ 2 / (1 + s ^ 2) := by
  have h2 : r ^ 2 ≤ s ^ 2 := sq_le_sq.mpr h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem share_sum_bounds (v : Fin 2 → Unit → ℝ) :
    0 ≤ ∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2) ∧ ∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2) ≤ 2 := by
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  have := sq_share_lt_one (v 0 ())
  have := sq_share_lt_one (v 1 ())
  have := sq_share_nonneg (v 0 ())
  have := sq_share_nonneg (v 1 ())
  constructor <;> linarith

theorem fiveDrive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Fin 2 → Unit → ℝ) :
    u ≤ fiveDrive u q v ∧ fiveDrive u q v ≤ u * (1 + 2 / 10 ^ 9) + 1 / 10 ^ 9 := by
  have hs := share_sum_bounds v
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  unfold fiveDrive
  constructor
  · have : 0 ≤ u * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) := mul_nonneg hu hs.1
    have : 0 ≤ q / 10 ^ 9 := by linarith [hq'.1]
    linarith [div_nonneg (mul_nonneg hu hs.1) (by norm_num : (0 : ℝ) ≤ 10 ^ 9)]
  · have h1 : u * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) ≤ u * 2 := mul_le_mul_of_nonneg_left hs.2 hu
    have : q / 10 ^ 9 ≤ 1 / 10 ^ 9 := by linarith [hq'.2]
    have : u * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) / 10 ^ 9 ≤ u * 2 / 10 ^ 9 := by linarith
    linarith

theorem fiveDrive_abs_le {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Fin 2 → Unit → ℝ) :
    |fiveDrive u q v| ≤ u * (1 + 2 / 10 ^ 9) + 1 / 10 ^ 9 := by
  have h := fiveDrive_bounds hu hq v
  exact abs_le.mpr ⟨by linarith [h.1, h.2], h.2⟩

theorem sq_share_contDiff : ContDiff ℝ 1 (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) :=
  ContDiff.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)

theorem share_sum_contDiff :
    ContDiff ℝ 1 (fun v : Fin 2 → Unit → ℝ ↦ ∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) := by
  refine ContDiff.sum fun b _ ↦ ContDiff.sum fun t _ ↦ ?_
  exact sq_share_contDiff.comp (by fun_prop)

theorem fiveDrive_contDiff :
    ContDiff ℝ 1 (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ fiveDrive z.1 z.2.1 z.2.2) := by
  unfold fiveDrive
  have h := share_sum_contDiff.comp (contDiff_snd.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ)
    (F := ℝ × (Fin 2 → Unit → ℝ))))
  exact ((contDiff_fst.add (contDiff_fst.comp contDiff_snd |>.div_const _)).add
    ((contDiff_fst.mul h).div_const _))

theorem fiveDrive_contDiff_q (q : ℝ) :
    ContDiff ℝ 1 (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ fiveDrive z.1 q z.2) := by
  unfold fiveDrive
  have h := share_sum_contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 2 → Unit → ℝ))
  exact ((contDiff_fst.add contDiff_const).add ((contDiff_fst.mul h).div_const _))

/-- Mind `k`'s admitted instance at original noise size `e`. -/
def fiveMind (k : Fin 5) (e : ℝ) : EquationInstance 3 2 Unit Unit (Fin 90) :=
  { (fiveData k).toInstance (fiveData_admissible k) e with drive := fiveDrive }

/-- C1 for the drift's primitives with the value-dependent drive. -/
theorem fiveMind_regular (k : Fin 5) (e : ℝ) : PresenceIndependentRegularity (fiveMind k e).drift := by
  have hr := (fiveData k).regular (fiveData_admissible k)
  exact {
    transform := hr.transform
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (fiveDrive_contDiff_q q).locallyLipschitz _
    residue := hr.residue
    presence := hr.presence
    reward := hr.reward
    response := hr.response
    gain := hr.gain
    beta_nonnegative := hr.beta_nonnegative
    beta_le_one := hr.beta_le_one
    drive_growth := ⟨2, by norm_num, fun u hu q hq v ↦ by
      have h := fiveDrive_bounds hu hq v
      change |fiveDrive u q v| ≤ 2 * (1 + u + ‖v‖)
      rw [abs_of_nonneg (hu.trans h.1)]
      nlinarith [norm_nonneg v]⟩
    reward_growth := hr.reward_growth
    response_growth := hr.response_growth
    gain_bound := hr.gain_bound }

/-- THE ADMISSION of each of the five minds at every positive noise size. -/
theorem fiveMind_admission (k : Fin 5) {e : ℝ} (he : 0 < e) : InstanceAdmission (fiveMind k e) := by
  have h := (fiveData k).admission (fiveData_admissible k) he
  exact {
    value_dimension := h.value_dimension
    horizon_positive := h.horizon_positive
    horizon_distinct := h.horizon_distinct
    rate_positive := h.rate_positive
    rate_distinct := h.rate_distinct
    learning_positive := h.learning_positive
    binding_positive := h.binding_positive
    binding_lt_one := h.binding_lt_one
    awareness_nonnegative := h.awareness_nonnegative
    pause_positive := h.pause_positive
    primary_sensed := h.primary_sensed
    regular := fiveMind_regular k e
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz fiveDrive_contDiff.locallyLipschitz _
    presence_differentiable := h.presence_differentiable
    presence_derivative_lipschitz := h.presence_derivative_lipschitz
    transform_bounded_lipschitz := h.transform_bounded_lipschitz
    response_bounded_lipschitz := h.response_bounded_lipschitz
    attention_bounded_lipschitz := h.attention_bounded_lipschitz
    output_bounded_lipschitz := h.output_bounded_lipschitz
    transform_growth := h.transform_growth
    residue_growth := h.residue_growth
    presence_growth := h.presence_growth
    delivery_lipschitz := h.delivery_lipschitz
    delivery_growth := h.delivery_growth
    attention_lipschitz := h.attention_lipschitz
    output_lipschitz := h.output_lipschitz
    attention_growth := h.attention_growth
    output_growth := h.output_growth
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (fiveDrive_bounds hu hq v).1
    drive_input_monotone := fun q hq v x hx y hy hxy ↦ by
      change fiveDrive x q v ≤ fiveDrive y q v
      have hs := share_sum_bounds v
      unfold fiveDrive
      have : x * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) ≤ y * (∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2)) :=
        mul_le_mul_of_nonneg_right hxy hs.1
      linarith
    drive_attended := fun u _ v ↦ by
      change fiveDrive u 0 v < fiveDrive u 1 v
      unfold fiveDrive; linarith [show (0 : ℝ) < 1 / 10 ^ 9 by norm_num]
    drive_magnitude_monotone := fun u hu q _ v w hvw ↦ by
      change fiveDrive u q v ≤ fiveDrive u q w
      unfold fiveDrive
      have : ∑ b, ∑ t, v b t ^ 2 / (1 + v b t ^ 2) ≤ ∑ b, ∑ t, w b t ^ 2 / (1 + w b t ^ 2) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ sq_share_mono (hvw b t)
      have := mul_le_mul_of_nonneg_left this hu
      linarith
    drive_magnitude_bounded := fun u hu q hq v b t ↦ ⟨u * (1 + 2 / 10 ^ 9) + 1 / 10 ^ 9, fun r ↦
      fiveDrive_abs_le hu hq _⟩
    drive_zero := fun v ↦ by change fiveDrive 0 0 v = 0; simp [fiveDrive]
    presence_nonnegative := h.presence_nonnegative
    presence_monotone := h.presence_monotone
    presence_zero := h.presence_zero
    gain_positive := h.gain_positive
    gain_monotone := h.gain_monotone
    delivery_nonnegative := h.delivery_nonnegative
    delivery_zero := h.delivery_zero
    response_zero := h.response_zero
    response_monotone := h.response_monotone
    attention_activity_monotone := h.attention_activity_monotone
    attention_value_monotone := h.attention_value_monotone
    output_activity_monotone := h.output_activity_monotone
    output_value_monotone := h.output_value_monotone
    amplitude_lipschitz := h.amplitude_lipschitz
    amplitude_growth := h.amplitude_growth
    activity_amplitude_bounded := h.activity_amplitude_bounded
    activity_noise_present := h.activity_noise_present
    relation_noise_present := h.relation_noise_present
    value_noise_present := h.value_noise_present
    trace_noise_zero := h.trace_noise_zero }

/-- Every mind's complete drift (it does not depend on the mind's sources or the noise size). -/
abbrev fiveDrift : MindDriftData (Fin 3) 2 Unit Unit := (fiveMind 0 0).drift

theorem fiveMind_drift (k : Fin 5) (e : ℝ) : (fiveMind k e).drift = fiveDrift := rfl

theorem five_nu : fiveDrift.activity.ν = 10 := by change ((10 : ℚ) : ℝ) = 10; norm_num
theorem five_sigma : fiveDrift.activity.σ = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
theorem five_g : fiveDrift.activity.g = 1 / 10 := by change ((1 / 10 : ℚ) : ℝ) = 1 / 10; norm_num
theorem five_beta : fiveDrift.β = 1 / 2 := by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num
theorem five_rate (l : Unit) : fiveDrift.rate l = 20 := by change ((20 : ℚ) : ℝ) = 20; norm_num
theorem five_tau (t : Unit) : fiveDrift.τ t = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
theorem five_eta0 : fiveDrift.η 0 = (eta0 : ℝ) := by change (((if (0 : Fin 2) = 0 then eta0 else 1 / 10 : ℚ)) : ℝ) = _; simp
theorem five_drive : fiveDrift.drive = fiveDrive := rfl
theorem five_psi (z : ℝ) : fiveDrift.transform.ψ z = max z 0 := rfl

theorem five_residue (r : Unit → ℝ) : fiveDrift.residue r = 0 := by
  change ∑ l : Unit, ((0 : ℚ) : ℝ) * r l = 0
  simp

theorem five_presence (r : Unit → ℝ) : fiveDrift.presence r = r () := by
  change ∑ l : Unit, ((1 : ℚ) : ℝ) * r l = r ()
  simp

theorem five_presenceDerivative (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    fiveDrift.presenceDerivative r l = 1 := by
  have := (fiveData 0).presenceDerivative_eq (fiveData_admissible 0) r hr l
  rw [show fiveDrift.presenceDerivative = ((fiveData 0).drift (fiveData_admissible 0)).presenceDerivative from rfl,
    this]
  norm_num [fiveData]

theorem five_reward0 (u : Fin 3 → ℝ) : fiveDrift.reward u 0 = 4000 * u 2 := by
  change ∑ i : {i : Fin 3 // i ∈ ({2} : Finset (Fin 3))},
    ((if i.val.val = 2 then (if (0 : Fin 2) = 0 then (4000 : ℚ) else 1000) else 0 : ℚ) : ℝ) * u i.val = _
  have h2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by simp
  rw [Finset.sum_eq_single ⟨2, h2⟩]
  · simp
  · intro i _ hi
    exfalso; apply hi
    exact Subtype.ext (Finset.mem_singleton.mp i.property)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem five_response (z : Fin 2 → ℝ) (b : Fin 2) : fiveDrift.response z b = z b := by
  change ∑ b', ((if b = b' then 1 else 0 : ℚ) : ℝ) * z b' = z b
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem five_gain (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    0 < fiveDrift.gain z ∧ fiveDrift.gain z ≤ 3 / 10 ^ 12 := by
  change 0 < ((1 / 10 ^ 12 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2,
    ((1 / 10 ^ 12 : ℚ) : ℝ) * min (z t b) ((1 : ℚ) : ℝ) ∧
    ((1 / 10 ^ 12 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2,
    ((1 / 10 ^ 12 : ℚ) : ℝ) * min (z t b) ((1 : ℚ) : ℝ) ≤ _
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  have h0 := hz () 0
  have h1 := hz () 1
  simp only [Pi.zero_apply] at h0 h1
  have a0 : 0 ≤ min (z () 0) 1 := le_min h0 zero_le_one
  have a1 : 0 ≤ min (z () 1) 1 := le_min h1 zero_le_one
  have b0 : min (z () 0) 1 ≤ 1 := min_le_right _ _
  have b1 : min (z () 1) 1 ≤ 1 := min_le_right _ _
  push_cast
  constructor <;> nlinarith

/-- The gain moves with surprise: it is strictly larger at unit surprise than at none. -/
theorem five_gain_moves : fiveDrift.gain 0 < fiveDrift.gain (fun _ _ ↦ 1) := by
  change ((1 / 10 ^ 12 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2,
    ((1 / 10 ^ 12 : ℚ) : ℝ) * min ((0 : Unit → Fin 2 → ℝ) t b) ((1 : ℚ) : ℝ) <
    ((1 / 10 ^ 12 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2, ((1 / 10 ^ 12 : ℚ) : ℝ) * min (1 : ℝ) ((1 : ℚ) : ℝ)
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply]
  norm_num

end
end MindFormal.A705SupportChoices
