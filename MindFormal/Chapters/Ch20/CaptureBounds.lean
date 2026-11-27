import MindFormal.Chapters.Ch20.Capture

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Capture
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA5 on every admitted own-noise run, with the sharp upper envelope.
Both bounds concern the complete moving native target; the lower constant
may be negative. Reflection and all other writers remain active. -/
theorem activity_envelope_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (i : Fin N) {lo hi b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ s ∈ Icc (0 : ℝ) H, lo ≤ (E.supportHistory ω).target i s ∧
      (E.supportHistory ω).target i s ≤ hi)
    (hN : ∀ s : ℝ≥0, s ≤ H → |(E.supportHistory ω).driver s (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) H,
      lo + ((E.supportHistory ω).x 0 i - lo) * Real.exp (-E.mind.activity.ν*t) - 2*b ≤
        (E.supportHistory ω).x t i ∧
      (E.supportHistory ω).x t i ≤
        hi + ((E.supportHistory ω).x 0 i - hi) * Real.exp (-E.mind.activity.ν*t) + 2*b := by
  let S := E.own.data.toPhysicalNoiseData
  let G := E.supportHistory ω
  intro t ht
  let tt : HorizonTime (H : ℝ) := ⟨t,ht⟩
  have hstart : mindActivity (S.start ω).val i = G.x 0 i := by
    change _ = mindActivity (G.state 0) i
    rw [physicalGlobal_state_zero]
    rfl
  have hw (s : HorizonTime (H : ℝ)) (_ : s ≤ tt) :
      |actualScalarDriver S H i ω s -
        actualScalarDriver S H i ω ⟨0,le_rfl,H.coe_nonneg⟩| ≤ b := by
    change |G.driver ⟨s,s.property.1⟩ (.inr (.inl i)) -
      G.driver 0 (.inr (.inl i))| ≤ b
    rw [G.driver_zero,Pi.zero_apply,sub_zero]
    exact hN _ s.property.2
  have hhi : 0 ≤ hi := (le_max_right _ _).trans (hT 0 ⟨le_rfl,H.coe_nonneg⟩).2
  have hl := activity_lower_comparison S H i ω (le_max_right lo 0) hb tt
    (fun s _ ↦ max_le (hT s s.property).1 (le_max_right _ _)) hw
  have hu := activity_upper_comparison_sharp S H i ω hhi hb tt
    (fun s _ ↦ (hT s s.property).2) hw
  rw [hstart] at hl hu
  change _ ≤ G.x t i at hl
  change G.x t i ≤ _ at hu
  have he : Real.exp (-E.mind.activity.ν*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := E.mind.activity.ν_pos; nlinarith [ht.1])
  have hm := le_max_left lo 0
  refine ⟨?_,hu⟩
  change Real.exp (-E.mind.activity.ν*t) * G.x 0 i +
    max lo 0 * (1-Real.exp (-E.mind.activity.ν*t)) - 2*b ≤ G.x t i at hl
  nlinarith

/-- The logarithmic decay test used for both CA5 deadlines. -/
theorem exponential_deadline {A B ν t : ℝ} (hA : 0 < A) (hB : 0 < B) (hν : 0 < ν) :
    A * Real.exp (-ν*t) < B ↔ Real.log (A/B)/ν < t := by
  rw [mul_comm A,← lt_div_iff₀ hA,← Real.lt_log_iff_exp_lt (div_pos hB hA),
    div_lt_iff₀ hν]
  rw [Real.log_div hA.ne' hB.ne',Real.log_div hB.ne' hA.ne']
  constructor <;> intro h <;> linarith

theorem exponential_deadline_le {A B ν t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hν : 0 < ν) :
    A * Real.exp (-ν*t) ≤ B ↔ Real.log (A/B)/ν ≤ t := by
  rw [mul_comm A,← le_div_iff₀ hA,← Real.le_log_iff_exp_le (div_pos hB hA),
    div_le_iff₀ hν]
  rw [Real.log_div hA.ne' hB.ne',Real.log_div hB.ne' hA.ne']
  constructor <;> intro h <;> linarith

/-- CA5: beyond the exclusion deadline the actual activity is below
the requested level at every remaining time in the certified interval. -/
theorem exclusion_deadline_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (i : Fin N) {lo hi b α : ℝ} (hb : 0 ≤ b)
    (hT : ∀ s ∈ Icc (0 : ℝ) H, lo ≤ (E.supportHistory ω).target i s ∧
      (E.supportHistory ω).target i s ≤ hi)
    (hN : ∀ s : ℝ≥0, s ≤ H → |(E.supportHistory ω).driver s (.inr (.inl i))| ≤ b)
    (hstart : α < (E.supportHistory ω).x 0 i) (hgap : hi + 2*b < α)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H)
    (hdeadline : Real.log (((E.supportHistory ω).x 0 i-hi)/(α-2*b-hi)) /
      E.mind.activity.ν < t) : (E.supportHistory ω).x t i < α := by
  have he := (activity_envelope_own E ω H i hb hT hN t ht).2
  have h := (exponential_deadline (by linarith : 0 < (E.supportHistory ω).x 0 i-hi)
    (by linarith : 0 < α-2*b-hi) E.mind.activity.ν_pos).mpr hdeadline
  linarith

/-- CA5: at or beyond the entry deadline the actual activity reaches the
level, hence the calibrated threshold is attained by that endpoint. -/
theorem entry_deadline_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (i : Fin N) {lo hi b α : ℝ} (hb : 0 ≤ b)
    (hT : ∀ s ∈ Icc (0 : ℝ) H, lo ≤ (E.supportHistory ω).target i s ∧
      (E.supportHistory ω).target i s ≤ hi)
    (hN : ∀ s : ℝ≥0, s ≤ H → |(E.supportHistory ω).driver s (.inr (.inl i))| ≤ b)
    (hstart : (E.supportHistory ω).x 0 i < α) (hgap : α < lo-2*b)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H)
    (hdeadline : Real.log ((lo-(E.supportHistory ω).x 0 i)/(lo-α-2*b)) /
      E.mind.activity.ν ≤ t) : α ≤ (E.supportHistory ω).x t i := by
  have he := (activity_envelope_own E ω H i hb hT hN t ht).1
  have h := (exponential_deadline_le (by linarith : 0 < lo-(E.supportHistory ω).x 0 i)
    (by linarith : 0 < lo-α-2*b) E.mind.activity.ν_pos).mpr hdeadline
  nlinarith

/-- A coordinate functional, used without enlarging the run interface. -/
def coordinateWeight (c : CoordinateIndex (Fin N) n T Λ) :
    CoordinateIndex (Fin N) n T Λ → ℝ := fun j ↦ if j = c then 1 else 0

theorem coordinate_weight_read (c : CoordinateIndex (Fin N) n T Λ)
    (x : CoordinateIndex (Fin N) n T Λ → ℝ) : ∑ j, coordinateWeight c j * x j = x c := by
  classical
  rw [Finset.sum_eq_single c]
  · simp [coordinateWeight]
  · intro j _ hj
    simp [coordinateWeight,hj]
  · simp

/-- CA5's stopped coordinate price on the actual own loading. The
variance budget is σ²H, with no cost for exactly zero loading. -/
theorem coordinate_noise_price (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {b σ : ℝ} (hb : 0 < b) :
    E.ground.μ.real {ω | (∃ t ≤ H, b ≤ |E.ownPath t ω c|) ∧
      E.LinearLoadingBound (coordinateWeight c) H σ ω} ≤ projectedNoisePrice b σ H := by
  simpa only [StateExperiment.linearNoise,coordinate_weight_read] using
    E.linearNoise_tail (coordinateWeight c) hH hb

/-- CA1/CA5: a value contrast is charged on its combined loading,
before squaring. Correlated nonzero coordinate rows can therefore cancel. -/
theorem contrast_noise_price (E : StateExperiment Ω N n T Λ J)
    (c d : CoordinateIndex (Fin N) n T Λ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {b σ : ℝ} (hb : 0 < b) :
    E.ground.μ.real {ω | (∃ t ≤ H, b ≤ |E.ownPath t ω c-E.ownPath t ω d|) ∧
      E.LinearLoadingBound (coordinateWeight c-coordinateWeight d) H σ ω} ≤
        projectedNoisePrice b σ H := by
  simpa only [StateExperiment.linearNoise,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    coordinate_weight_read] using
    E.linearNoise_tail (coordinateWeight c-coordinateWeight d) hH hb

theorem contrast_loading (E : StateExperiment Ω N n T Λ J)
    (c d : CoordinateIndex (Fin N) n T Λ) (ω : Ω) (s : ℝ) (j : J) :
    (∑ k, (coordinateWeight c-coordinateWeight d) k * E.ownLoading ω s k j) =
      E.ownLoading ω s c j-E.ownLoading ω s d j := by
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,coordinate_weight_read]

theorem noise_price_cases (b σ : ℝ) (H : ℝ≥0) :
    (σ = 0 → projectedNoisePrice b σ H = 0) ∧
    (σ ≠ 0 → projectedNoisePrice b σ H = 2*Real.exp (-b^2/(2*(σ^2*H)))) := by
  constructor <;> intro h <;> simp [projectedNoisePrice,h]

omit [MeasurableSpace Ω] in
/-- §4: monotone alignment on whole coupled records prevents aim loss.
No expectation comparison is substituted for the coupling hold. -/
theorem aligned_aim {R : Type*} (paid control : Ω → R) (measure aim : R → ℝ)
    (F : ℝ → ℝ) (hF : Monotone F) (halign : ∀ r, aim r = F (measure r))
    (hpaid : ∀ ω, measure (control ω) ≤ measure (paid ω)) :
    ∀ ω, aim (control ω) ≤ aim (paid ω) := by
  intro ω
  simpa only [halign] using hF (hpaid ω)

/-- §4: identical whole-record scores have identical expectation
differences under the two protocol laws. -/
theorem identical_aim_differences {R : Type*} [MeasurableSpace R]
    (paid control : Measure R) (measure aim : R → ℝ) (h : ∀ r, aim r = measure r) :
    (∫ r, aim r ∂paid)-(∫ r, aim r ∂control) =
      (∫ r, measure r ∂paid)-(∫ r, measure r ∂control) := by
  simp only [h]

/-- §4: assigning either aim to the same experiment changes only its
score. Both scored pairs retain exactly the same original trajectory. -/
theorem two_aims_one_run (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (aim₁ aim₂ : PhysicalGlobalData N n T Λ → ℝ) :
    ((E.supportHistory ω,aim₁ (E.supportHistory ω)).1).state =
      ((E.supportHistory ω,aim₂ (E.supportHistory ω)).1).state := rfl

end
end MindFormal.Capture
