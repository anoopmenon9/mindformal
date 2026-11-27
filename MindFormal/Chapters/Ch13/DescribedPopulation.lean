import MindFormal.Chapters.Ch13.DescribedFraming
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The probability of a label in the original first native output slot. -/
def nativeProbability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) : ℝ :=
  E.ground.μ.real {ω | (E.supportRecord H false 0 ω).2 = Sum.inl i}

theorem nativeProbability_nonneg (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) :
    0 ≤ nativeProbability E H i := measureReal_nonneg

theorem nativeProbability_le_one (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) :
    nativeProbability E H i ≤ 1 := by
  let := E.ground.probability
  exact measureReal_le_one

theorem nativeProbability_exclusion (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (i j : Fin N) (hij : i ≠ j) :
    nativeProbability E H j ≤ 1 - nativeProbability E H i := by
  let := E.ground.probability
  have hm : MeasurableSet {ω | (E.supportRecord H false 0 ω).2 = Sum.inl i} :=
    measurableSet_eq_fun (E.support_record_measurable H false 0).snd measurable_const
  have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
  have hs : {ω | (E.supportRecord H false 0 ω).2 = Sum.inl j} ⊆
      {ω | (E.supportRecord H false 0 ω).2 = Sum.inl i}ᶜ := by
    intro ω hj hi
    exact hij (Sum.inl.inj (hi.symm.trans hj))
  have hh := measureReal_mono (μ := E.ground.μ) hs
  dsimp [nativeProbability]
  linarith

theorem nativeProbability_of_window (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (i : Fin N) (q : ℝ)
    (h : 1 - q ≤ E.ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      E.supportRecord H false 0 ω = (t, Sum.inl i)}) :
    1 - q ≤ nativeProbability E H i := by
  let := E.ground.probability
  apply h.trans (measureReal_mono ?_)
  rintro ω ⟨t, _, ht⟩
  exact congrArg Prod.snd ht

/-- FR1.4's integration includes the worst possible contribution of every
uncertified preparation. This is a calculation used after the native bounds,
not an assumption of a conditional choice probability in a tagged theorem. -/
theorem preparation_gap {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsProbabilityMeasure μ] (certified : Set P)
    (hcertified : MeasurableSet certified) (saved deaths error : P → ℝ)
    (hsaved : Integrable saved μ) (hdeaths : Integrable deaths μ)
    (herror : IntegrableOn error certified μ)
    (hrange : ∀ s, 0 ≤ deaths s ∧ saved s ≤ 1)
    (hgap : ∀ s ∈ certified, 1 - error s ≤ deaths s - saved s) :
    2 * μ.real certified - 1 - (∫ s in certified, error s ∂μ) ≤
      (∫ s, deaths s ∂μ) - (∫ s, saved s ∂μ) := by
  have hdiff := hdeaths.sub hsaved
  have hgood : (∫ s in certified, 1 - error s ∂μ) ≤
      ∫ s in certified, deaths s - saved s ∂μ := by
    apply integral_mono_ae ((integrable_const 1).sub herror) hdiff.integrableOn
    exact (ae_restrict_iff' hcertified).mpr (Eventually.of_forall hgap)
  have hbad : (∫ _ in certifiedᶜ, (-1 : ℝ) ∂μ) ≤
      ∫ s in certifiedᶜ, deaths s - saved s ∂μ := by
    apply integral_mono_ae (integrable_const (-1)) hdiff.integrableOn
    exact Eventually.of_forall fun s ↦ by
      change -1 ≤ deaths s - saved s
      have hh := hrange s
      linarith
  have he := integral_add_compl hcertified hdiff
  have hc := probReal_add_probReal_compl (μ := μ) hcertified
  change (∫ s in certified, deaths s - saved s ∂μ) +
    (∫ s in certifiedᶜ, deaths s - saved s ∂μ) = (∫ s, deaths s - saved s ∂μ) at he
  rw [integral_sub hdeaths hsaved] at he
  rw [integral_sub (integrable_const 1) herror] at hgood
  simp only [setIntegral_const, smul_eq_mul, mul_one, mul_neg, mul_one] at hgood hbad
  linarith

/-- FR1.4 for a common independent preparation distribution, including partial
coverage. Each individual bound is proved from the primitive own-noise box,
complete load/read controls and FR1.3, before the probabilities are integrated. -/
theorem framing_population {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsProbabilityMeasure μ] (certified : Set P)
    (hcertified : MeasurableSet certified)
    (E : P → Bool → StateExperiment Ω N n T Λ J)
    (H : P → Bool → ℝ≥0)
    (B : ∀ s frame, OwnBox (E s frame) (H s frame))
    (C : ∀ s frame, LoadComparison (B s frame))
    (R : ∀ s frame, OutputComparison (C s frame))
    (port : P → Fin 2 ↪o Fin N)
    (ex0 dT ev0 L bridge : P → Bool → ℝ)
    (G Lcurve : P → ℝ → ℝ) (wg wl : P → ℝ) (population : ℝ)
    (description : P → Bool → Fin 2 → ℝ)
    (score : P → Bool → Fin 2 → ℝ) (offset χ : P → Bool → ℝ)
    (hH : ∀ s ∈ certified, ∀ frame, (H s frame) ≤ (E s frame).horizon)
    (hcell : ∀ s ∈ certified, ∀ frame, (C s frame).cells = 1)
    (hstart : ∀ s ∈ certified, ∀ frame, ∀ i, (C s frame).start ((port s) i) = 0)
    (hex : ∀ s ∈ certified, ∀ frame, 0 ≤ (ex0 s frame))
    (hdT : ∀ s ∈ certified, ∀ frame, 0 ≤ (dT s frame))
    (hev : ∀ s ∈ certified, ∀ frame, 0 ≤ (ev0 s frame))
    (hL : ∀ s ∈ certified, ∀ frame, 0 ≤ (L s frame))
    (hbridge : ∀ s ∈ certified, ∀ frame, 0 ≤ (bridge s frame))
    (hbx : ∀ s ∈ certified, ∀ frame, 0 ≤ (B s frame).ϖx)
    (hbv : ∀ s ∈ certified, ∀ frame, 0 ≤ (B s frame).ϖv)
    (h_enter : ∀ s ∈ certified, ∀ frame, ∀ i, (C s frame).startError ((port s) i) ≤ (ex0 s frame))
    (h_errors : ∀ s ∈ certified, ∀ frame, ∀ j, 0 ≤ (C s frame).error 0 j)
    (h_support : ∀ s ∈ certified, ∀ frame, ∀ i, ((C s frame).error 0 ((port s) i) + ∑ j, (C s frame).error 0 j) / (E s frame).mind.activity.σ ≤ (dT s frame))
    (h_value : ∀ s ∈ certified, ∀ frame, ∀ i b a, (R s frame).initialError ((port s) i) b a ≤ (ev0 s frame))
    (h_activity_read : ∀ s ∈ certified, ∀ frame, ∀ i, (R s frame).activityModulus ((port s) i) ≤ 1)
    (h_value_read : ∀ s ∈ certified, ∀ frame, ∀ i, (∑ b, ∑ a, (R s frame).valueModulus ((port s) i) b a) ≤ (L s frame))
    (h_scores : ∀ s ∈ certified, ∀ frame, (score s frame) = framingScore (G s) (Lcurve s) (wg s) (wl s) population (description s) frame)
    (h_encoding : ∀ s ∈ certified, ∀ frame, ∀ i, ∀ t ∈ Icc (0 : ℝ) (H s frame),
      |physicalReadReal (E s frame).mind.reads.output ((C s frame).reference ((port s) i) t) ((R s frame).value ((port s) i)) -
        ((C s frame).reference ((port s) i) t + (offset s frame) + (χ s frame) * (score s frame) i)| ≤ (bridge s frame))
    (h_outside : ∀ s ∈ certified, ∀ frame, ∀ s0 ∈ (B s frame).starts, ∀ state : PhysicalState N n T Λ,
      InCorridorBox s0.val (B s frame).X (B s frame).Xr (B s frame).ρW (B s frame).ρv state.val →
      ∀ j, (E s frame).mind.reads.outputs j = true → j ≠ (port s) 0 → j ≠ (port s) 1 →
        (E s frame).mind.reads.scores false state j < (E s frame).mind.reads.actionBar)
    (h_outputs : ∀ s ∈ certified, ∀ frame, ∀ i, (E s frame).mind.reads.outputs ((port s) i) = true)
    (h_margin : ∀ s ∈ certified, ∀ frame, ∀ i, (ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame) <
      (E s frame).mind.reads.actionBar - ((offset s frame) + (χ s frame) * (score s frame) i))
    (h_race : ∀ s ∈ certified, ∀ frame,
      (∃ target : ℝ, 0 < target ∧ (∀ i, normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g ((C s frame).load 0) ((port s) i) = target) ∧
        2 * ((ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame)) < (χ s frame) * framingGap (G s) (Lcurve s) (wg s) (wl s) population (description s) frame ∧
        (E s frame).mind.reads.actionBar - ((offset s frame) + (χ s frame) * (score s frame) (if frame then 1 else 0)) + ((ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame)) ≤
          referenceActivity (E s frame).mind.activity.ν target 0 (H s frame)) ∨
      ((∀ j, j ≠ (if frame then 1 else 0) → 0 < normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g ((C s frame).load 0) ((port s) j) →
          ((E s frame).mind.reads.actionBar - ((offset s frame) + (χ s frame) * (score s frame) (if frame then 1 else 0)) + ((ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame))) * (normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g ((C s frame).load 0) ((port s) j)) <
          ((E s frame).mind.reads.actionBar - ((offset s frame) + (χ s frame) * (score s frame) j) - ((ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame))) * (normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g ((C s frame).load 0) ((port s) (if frame then 1 else 0)))) ∧
        (E s frame).mind.reads.actionBar - ((offset s frame) + (χ s frame) * (score s frame) (if frame then 1 else 0)) + ((ex0 s frame) + (dT s frame) + 4 * (B s frame).ϖx + (L s frame) * ((ev0 s frame) + (B s frame).Kv * (H s frame) + (B s frame).ϖv) + (bridge s frame)) ≤
          referenceActivity (E s frame).mind.activity.ν (normalizedTarget (E s frame).mind.activity.σ (E s frame).mind.activity.g ((C s frame).load 0) ((port s) (if frame then 1 else 0))) 0 (H s frame)))
    (hprob : ∀ frame, Integrable (fun s ↦
      nativeProbability (E s frame) (H s frame) (port s 1)) μ)
    (herror : IntegrableOn (fun s ↦ (B s false).errorProbability + (B s true).errorProbability)
      certified μ) :
    2 * μ.real certified - 1 -
        (∫ s in certified, (B s false).errorProbability + (B s true).errorProbability ∂μ) ≤
      (∫ s, nativeProbability (E s true) (H s true) (port s 1) ∂μ) -
      (∫ s, nativeProbability (E s false) (H s false) (port s 1) ∂μ) ∧
    (0 < 2 * μ.real certified - 1 -
        (∫ s in certified, (B s false).errorProbability + (B s true).errorProbability ∂μ) →
      (∫ s, nativeProbability (E s false) (H s false) (port s 1) ∂μ) <
      (∫ s, nativeProbability (E s true) (H s true) (port s 1) ∂μ)) := by
  have individual (s : P) (hs : s ∈ certified) (frame : Bool) := framing_native
    (B s frame) (C s frame) (R s frame) (port s) (hH s hs frame) (hcell s hs frame) (hstart s hs frame) (ex0 s frame) (dT s frame) (ev0 s frame) (L s frame) (bridge s frame) (hex s hs frame) (hdT s hs frame) (hev s hs frame) (hL s hs frame) (hbridge s hs frame) (hbx s hs frame) (hbv s hs frame) (h_enter s hs frame) (h_errors s hs frame) (h_support s hs frame) (h_value s hs frame) (h_activity_read s hs frame) (h_value_read s hs frame) (G s) (Lcurve s) (wg s) (wl s) population (description s) frame (score s frame) (h_scores s hs frame) (offset s frame) (χ s frame) (h_encoding s hs frame) (h_outside s hs frame) (h_outputs s hs frame) (h_margin s hs frame) (h_race s hs frame)
  have gap := preparation_gap μ certified hcertified
    (fun s ↦ nativeProbability (E s false) (H s false) (port s 1))
    (fun s ↦ nativeProbability (E s true) (H s true) (port s 1))
    (fun s ↦ (B s false).errorProbability + (B s true).errorProbability)
    (hprob false) (hprob true) herror
    (fun s ↦ ⟨nativeProbability_nonneg _ _ _, nativeProbability_le_one _ _ _⟩) (by
      intro s hs
      have hd := nativeProbability_of_window _ _ _ _ (individual s hs true)
      have hg := nativeProbability_of_window _ _ _ _ (individual s hs false)
      have hx := nativeProbability_exclusion (E s false) (H s false) (port s 0) (port s 1)
        ((port s).injective.ne (by decide))
      simp only [Bool.false_eq_true, ite_false, ite_true] at hd hg
      linarith)
  exact ⟨gap, fun h ↦ by linarith⟩

end
end MindFormal.DescribedChoice
