import MindFormal.Tools.A735HeldSurvival.Law
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, RT1.6's single-option law, complete: almost-sure arrival,
`E[e^{-χτ}] = 1/𝒰_χ(c)` with `𝒰_χ(c) ≥ 1`, and the survival function's
Laplace transform `(1 - 1/𝒰_χ(c))/χ`. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open MindFormal.A699Shared
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

theorem exp_time_integrable (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T ς c : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (fun ω ↦ Real.exp (-χ * heldTime ν T ς B hc c ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (heldTime_measurable hB hc ν T ς c))).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by
    have : 0 ≤ heldTime ν T ς B hc c ω := NNReal.coe_nonneg _
    nlinarith)

/-- RT1.6's evaluated law of one held reflected passage from rest. The hit
of a positive requirement is almost surely finite, and for every positive
Laplace parameter `E[e^{-χτ}] = 1/𝒰_χ(c)`, with `𝒰_χ(c) ≥ 1`. -/
theorem held_passage_law (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ}
    (hς : ς ≠ 0) (hcpos : 0 < c) :
    μ {ω | heldHit ν T ς B hc c ω = ⊤} = 0 ∧
      ∀ χ : ℝ, 0 < χ → 1 ≤ passageU ν T ς χ c ∧
        ∫ ω, Real.exp (-χ * heldTime ν T ς B hc c ω) ∂μ = 1 / passageU ν T ς χ c := by
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  let S := {ω | heldHit ν T ς B hc c ω ≠ ⊤}
  have hSm : MeasurableSet S :=
    (heldHit_measurable hB hc ν T ς c) (measurableSet_singleton ⊤).compl
  let E : ℝ → ℝ := fun χ ↦ ∫ ω in S, Real.exp (-χ * heldTime ν T ς B hc c ω) ∂μ
  have hUE (χ : ℝ) (hχ : 0 < χ) : passageU ν T ς χ c * E χ = 1 :=
    held_laplace_arrival hB hc ν T hς hχ hcpos
  have hE0 (χ : ℝ) : 0 ≤ E χ := setIntegral_nonneg hSm fun ω _ ↦ (Real.exp_pos _).le
  have hES (χ : ℝ) (hχ : 0 < χ) : E χ ≤ μ.real S := by
    have h := setIntegral_mono_on (μ := μ) (s := S)
      (f := fun ω ↦ Real.exp (-χ * heldTime ν T ς B hc c ω)) (g := fun _ ↦ (1 : ℝ))
      (exp_time_integrable hB hc ν T ς c hχ.le).integrableOn (integrable_const _).integrableOn
      hSm (fun ω _ ↦ Real.exp_le_one_iff.mpr (by
        have : 0 ≤ heldTime ν T ς B hc c ω := NNReal.coe_nonneg _
        nlinarith))
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ] using h
  have hEpos (χ : ℝ) (hχ : 0 < χ) : 0 < E χ := by
    rcases (hE0 χ).lt_or_eq with h | h
    · exact h
    · have := hUE χ hχ
      rw [← h, mul_zero] at this
      exact absurd this zero_ne_one
  have hEq (χ : ℝ) (hχ : 0 < χ) : 1 / passageU ν T ς χ c = E χ := by
    have hU := hUE χ hχ
    have hUne : passageU ν T ς χ c ≠ 0 := left_ne_zero_of_mul_eq_one hU
    field_simp
    linarith
  have hlim : Tendsto (fun χ ↦ 1 / passageU ν T ς χ c) (𝓝[>] 0) (𝓝 1) := by
    have h := (passageU_tendsto_one (T := T) hν hς c).inv₀ one_ne_zero
    simpa only [one_div, inv_one] using h.mono_left nhdsWithin_le_nhds
  have hS1 : 1 ≤ μ.real S := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    rw [hEq χ hχ]
    exact hES χ hχ
  have hnull : μ {ω | heldHit ν T ς B hc c ω = ⊤} = 0 := by
    have hc' : {ω | heldHit ν T ς B hc c ω = ⊤} = Sᶜ := by
      ext ω
      simp [S]
    rw [hc']
    have hr : μ.real Sᶜ = 0 := by
      rw [measureReal_compl hSm, probReal_univ]
      linarith [measureReal_le_one (μ := μ) (s := S)]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hr
  refine ⟨hnull, fun χ hχ ↦ ⟨?_, ?_⟩⟩
  · have hU := hUE χ hχ
    have hE1 : E χ ≤ 1 := (hES χ hχ).trans measureReal_le_one
    nlinarith [hEpos χ hχ]
  · rw [hEq χ hχ, ← integral_add_compl hSm (exp_time_integrable hB hc ν T ς c hχ.le)]
    have hz : (∫ ω in Sᶜ, Real.exp (-χ * heldTime ν T ς B hc c ω) ∂μ) = 0 := by
      apply setIntegral_measure_zero
      have hc' : Sᶜ = {ω | heldHit ν T ς B hc c ω = ⊤} := by
        ext ω
        simp [S]
      rw [hc']
      exact hnull
    rw [hz, add_zero]

theorem exp_Ioi_cut {χ : ℝ} (hχ : 0 < χ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * (if t < r then 1 else 0)) =
      (1 - Real.exp (-χ * r)) / χ := by
  have he : (fun t : ℝ ↦ Real.exp (-χ * t) * (if t < r then (1 : ℝ) else 0)) =
      (Iio r).indicator (fun t ↦ Real.exp (-χ * t)) := by
    funext t
    by_cases ht : t < r
    · simp [ht]
    · simp [ht]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr]
  have hd (x : ℝ) : HasDerivAt (fun t ↦ -Real.exp (-χ * t) / χ) (Real.exp (-χ * x)) x := by
    have h := ((hasDerivAt_id x).const_mul (-χ)).exp.neg.div_const χ
    convert h using 1
    · funext t; simp
    · field_simp; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun t ↦ Real.exp (-χ * t)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- RT1.6: the actual survival function is the printed inverse Laplace
transform, `∫₀^∞ e^{-χt} S(t) dt = (1 - 1/𝒰_χ(c))/χ` for every `χ > 0`. -/
theorem held_survival_laplace (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς χ c : ℝ}
    (hς : ς ≠ 0) (hχ : 0 < χ) (hcpos : 0 < c) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * heldSurvival μ ν T ς B hc c t) =
      (1 - 1 / passageU ν T ς χ c) / χ := by
  let τ := heldTime ν T ς B hc c
  have hτm : Measurable τ := heldTime_measurable hB hc ν T ς c
  have hτ0 (ω : Ω) : 0 ≤ τ ω := NNReal.coe_nonneg _
  let F : ℝ → Ω → ℝ := fun t ω ↦ Real.exp (-χ * t) * (if t < τ ω then 1 else 0)
  have hS (t : ℝ) : heldSurvival μ ν T ς B hc c t = ∫ ω, (if t < τ ω then (1 : ℝ) else 0) ∂μ := by
    have he : (fun ω ↦ if t < τ ω then (1 : ℝ) else 0) = {ω | t < τ ω}.indicator 1 := by
      funext ω
      by_cases h : t < τ ω <;> simp [h]
    rw [he, integral_indicator (measurableSet_lt measurable_const hτm)]
    simp [heldSurvival, τ, Measure.real]
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    have hexp : Integrable (fun t : ℝ ↦ Real.exp (-χ * t)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hprod := hexp.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ)
    refine hprod.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hm : MeasurableSet {p : ℝ × Ω | p.1 < τ p.2} :=
        measurableSet_lt measurable_fst (hτm.comp measurable_snd)
      have : Function.uncurry F = fun p : ℝ × Ω ↦
          Real.exp (-χ * p.1) * {p : ℝ × Ω | p.1 < τ p.2}.indicator 1 p := by
        funext p
        obtain ⟨t, ω⟩ := p
        by_cases h : t < τ ω <;> simp [F, h]
      rw [this]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
        ((measurable_const.indicator hm))).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_one]
      apply mul_le_of_le_one_right (Real.exp_pos _).le
      split_ifs <;> simp
  have hswap := integral_integral_swap hint
  have hl : (∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * heldSurvival μ ν T ς B hc c t) =
      ∫ t in Ioi (0 : ℝ), ∫ ω, F t ω ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [hS t, ← integral_const_mul]
  rw [hl, hswap]
  have hin (ω : Ω) : (∫ t in Ioi (0 : ℝ), F t ω) = (1 - Real.exp (-χ * τ ω)) / χ :=
    exp_Ioi_cut hχ (hτ0 ω)
  simp only [hin]
  rw [integral_div, integral_sub (integrable_const _) (exp_time_integrable hB hc ν T ς c hχ.le),
    integral_const, probReal_univ, one_smul, ((held_passage_law hB hc ν T hς hcpos).2 χ hχ).2]

end
end MindFormal.A735HeldSurvival
