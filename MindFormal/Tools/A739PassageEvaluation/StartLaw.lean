import MindFormal.Tools.A739PassageEvaluation.StartKilled
import MindFormal.Tools.A735HeldSurvival.Passage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10, SE6's evaluated law from a general start `x0 ∈ [0, c]`: almost-sure arrival,
`E[e^{-χτ}] = 𝒰_χ(x0)/𝒰_χ(c)` and the survival transform `(1 - 𝒰_χ(x0)/𝒰_χ(c))/χ`. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open MindFormal.A699Shared MindFormal.A735HeldSurvival
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The first closed hit of `c` by the held path from `x0`; `⊤` is no arrival. -/
def startHit (ν : ℝ≥0) (T x0 ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) : Ω → WithTop ℝ≥0 :=
  levelHit (startGlobal ν T x0 ς B hc) c

/-- The real passage time; zero on the no-arrival event, which is null. -/
def startTime (ν : ℝ≥0) (T x0 ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) (ω : Ω) : ℝ :=
  (((startHit ν T x0 ς B hc c ω).untopD 0 : ℝ≥0) : ℝ)

/-- The survival function `S(t) = P(τ > t)` of the held comparison from `x0`. -/
def startSurvival (μ : Measure Ω) (ν : ℝ≥0) (T x0 ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (c : ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | t < startTime ν T x0 ς B hc c ω}

section
variable (hB : BrownianFiltration μ ℱ B) (hc : ∀ ω, Continuous fun t ↦ B () t ω)
  (ν : ℝ≥0) (T x0 : ℝ) (hx0 : 0 ≤ x0) (ς : ℝ)

include hB in
omit [IsProbabilityMeasure μ] in
theorem startGlobal_adapted : StronglyAdapted ℱ (startGlobal ν T x0 ς B hc) :=
  globalScalar_adapted ℱ ν T x0 _ (fun ω ↦ (hc ω).const_mul ς)
    (fun t ↦ stronglyMeasurable_const.mul ((hB.adapted ()) t))

include hx0 in
omit mΩ [IsProbabilityMeasure μ] in
theorem startGlobal_continuous (ω : Ω) : Continuous fun t ↦ startGlobal ν T x0 ς B hc t ω :=
  globalScalar_continuous ν T hx0 _ ((hc ω).const_mul ς)

include hB hx0 in
omit [IsProbabilityMeasure μ] in
theorem startHit_measurable (c : ℝ) : Measurable (startHit ν T x0 ς B hc c) :=
  (isStoppingTime_levelHit (startGlobal_adapted hB hc ν T x0 ς)
    (startGlobal_continuous hc ν T x0 hx0 ς) c).measurable'

include hB hx0 in
omit [IsProbabilityMeasure μ] in
theorem startTime_measurable (c : ℝ) : Measurable (startTime ν T x0 ς B hc c) :=
  NNReal.continuous_coe.measurable.comp ((startHit_measurable hB hc ν T x0 hx0 ς c).untopD 0)

include hB hx0 in
omit [IsProbabilityMeasure μ] in
theorem startKilled_measurable (c : ℝ) (H : ℝ≥0) :
    Measurable fun ω ↦ startGlobal ν T x0 ς B hc
      (cappedLevelHit (startGlobal ν T x0 ς B hc) c H ω) ω := by
  let X := startGlobal ν T x0 ς B hc
  have hτ := isStoppingTime_cappedLevelHit (startGlobal_adapted hB hc ν T x0 ς)
    (startGlobal_continuous hc ν T x0 hx0 ς) c H
  have hs := ((startGlobal_adapted hB hc ν T x0 ς).stoppedProcess
    (startGlobal_continuous hc ν T x0 hx0 ς) hτ H).mono (ℱ.le H)
  have he : (fun ω ↦ X (cappedLevelHit X c H ω) ω) =
      stoppedProcess X (fun ω ↦ (cappedLevelHit X c H ω : WithTop ℝ≥0)) H := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rw [min_eq_right (cappedLevelHit_le X c H ω)]
    rfl
  rw [he]
  exact hs.measurable
end

set_option maxHeartbeats 1000000 in
-- Dominated convergence over the stopped horizons carries the full test bounds.
/-- The Laplace identity on the arrival event from `x0`, derived from the killed
moments on every horizon by dominated convergence. -/
theorem start_laplace_arrival (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {x0 ς χ c : ℝ}
    (hx0 : 0 ≤ x0) (hxc : x0 ≤ c) (hς : ς ≠ 0) (hχ : 0 < χ) :
    passageU ν T ς χ c *
      (∫ ω in {ω | startHit ν T x0 ς B hc c ω ≠ ⊤},
        Real.exp (-χ * startTime ν T x0 ς B hc c ω) ∂μ) = passageU ν T ς χ x0 := by
  let X := startGlobal ν T x0 ς B hc
  let f := passageU ν T ς χ
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  have hf : ContDiff ℝ 2 f := passageU_contDiff hν hς
  obtain ⟨Df, hDf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    (s := Icc (0 : ℝ) c)
  have hXc := startGlobal_continuous hc ν T x0 hx0 ς
  have hX0 (ω : Ω) : X 0 ω = x0 := globalScalar_zero ν T hx0 _ ((hc ω).const_mul ς)
  have hXn (t : ℝ≥0) (ω : Ω) : 0 ≤ X t ω := globalScalar_nonneg ν T hx0 _ _ t
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-χ * cappedLevelHit X c n ω) *
    f (X (cappedLevelHit X c n ω) ω)
  let S := {ω | startHit ν T x0 ς B hc c ω ≠ ⊤}
  have hSm : MeasurableSet S :=
    (startHit_measurable hB hc ν T x0 hx0 ς c) (measurableSet_singleton ⊤).compl
  let G : Ω → ℝ := S.indicator fun ω ↦ Real.exp (-χ * startTime ν T x0 ς B hc c ω) * f c
  have hrange (n : ℕ) (ω : Ω) : X (cappedLevelHit X c n ω) ω ∈ Icc 0 c :=
    ⟨hXn _ ω, cappedLevelHit_before_le (hXc ω) ((hX0 ω).trans_le hxc) le_rfl⟩
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hτ := isStoppingTime_cappedLevelHit (startGlobal_adapted hB hc ν T x0 ς) hXc c n
    have hτm : Measurable fun ω ↦ cappedLevelHit X c n ω := by
      simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
    exact (((Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp hτm))).mul
        (hf.continuous.measurable.comp
          (startKilled_measurable hB hc ν T x0 hx0 ς c n)))).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ |Df| := Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-χ * cappedLevelHit X c n ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(cappedLevelHit X c n ω).coe_nonneg])
    have h2 : |f (X (cappedLevelHit X c n ω) ω)| ≤ |Df| := by
      have := hDf _ (hrange n ω)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc _ ≤ 1 * |Df| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = |Df| := one_mul _
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : startHit ν T x0 ς B hc c ω = ⊤
    · have hG : G ω = 0 := indicator_of_notMem (by simpa [S] using hω) _
      rw [hG]
      have hcap (n : ℕ) : cappedLevelHit X c n ω = n := by
        apply WithTop.coe_injective
        rw [coe_cappedLevelHit]
        change min (startHit ν T x0 ς B hc c ω) _ = _
        rw [hω, min_eq_right le_top]
      have hb (n : ℕ) : |F n ω| ≤ Real.exp (-χ * n) * |Df| := by
        dsimp only [F]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), hcap n]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have := hDf _ (hrange n ω)
        rw [Real.norm_eq_abs, hcap n] at this
        exact this.trans (le_abs_self _)
      have ht : Tendsto (fun n : ℕ ↦ Real.exp (-χ * n) * |Df|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -χ * (n : ℝ)) atTop atBot :=
          (tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
        have h2 := (Real.tendsto_exp_atBot.comp h1).mul_const |Df|
        rw [zero_mul] at h2
        exact h2
      exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hb n) ht
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
      have hG : G ω = Real.exp (-χ * t) * f c := by
        have hm : ω ∈ S := hω
        simp only [G, indicator_of_mem hm, startTime, ← ht, WithTop.untopD_coe]
      rw [hG]
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hcap : cappedLevelHit X c n ω = t := by
        apply WithTop.coe_injective
        rw [coe_cappedLevelHit]
        change min (startHit ν T x0 ς B hc c ω) _ = _
        have htn : t ≤ (n : ℝ≥0) := by
          have : (t : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
          exact_mod_cast this
        rw [← ht, min_eq_left (WithTop.coe_le_coe.mpr htn)]
      have hcontact : X t ω = c :=
        levelHit_contact (hXc ω) ((hX0 ω).trans_le hxc) ht.symm
      simp only [F, hcap, hcontact]
  have hT := tendsto_integral_of_dominated_convergence (fun _ ↦ |Df|) hFm
    (integrable_const _) hbound hlim
  have hone (n : ℕ) : ∫ ω, F n ω ∂μ = f x0 := start_killed_laplace hB hc n ν T hx0 hxc hς hχ
  simp only [hone] at hT
  have hG1 : ∫ ω, G ω ∂μ = f x0 := tendsto_nhds_unique hT tendsto_const_nhds
  rw [integral_indicator hSm, integral_mul_const] at hG1
  linarith [hG1]

theorem start_exp_integrable (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (ς c : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (fun ω ↦ Real.exp (-χ * startTime ν T x0 ς B hc c ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (startTime_measurable hB hc ν T x0 hx0 ς c))).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by
    have : 0 ≤ startTime ν T x0 ς B hc c ω := NNReal.coe_nonneg _
    nlinarith)

/-- SE6's evaluated law of the held reflected passage from `x0 ∈ [0, c]`, `c > 0`:
the hit is almost surely finite and `E[e^{-χτ}] = 𝒰_χ(x0)/𝒰_χ(c)` for every
positive Laplace parameter. -/
theorem start_passage_law (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {x0 ς c : ℝ}
    (hx0 : 0 ≤ x0) (hxc : x0 ≤ c) (hς : ς ≠ 0) (hcpos : 0 < c) :
    μ {ω | startHit ν T x0 ς B hc c ω = ⊤} = 0 ∧
      ∀ χ : ℝ, 0 < χ → ∫ ω, Real.exp (-χ * startTime ν T x0 ς B hc c ω) ∂μ =
        passageU ν T ς χ x0 / passageU ν T ς χ c := by
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  let S := {ω | startHit ν T x0 ς B hc c ω ≠ ⊤}
  have hSm : MeasurableSet S :=
    (startHit_measurable hB hc ν T x0 hx0 ς c) (measurableSet_singleton ⊤).compl
  let E : ℝ → ℝ := fun χ ↦ ∫ ω in S, Real.exp (-χ * startTime ν T x0 ς B hc c ω) ∂μ
  have hUE (χ : ℝ) (hχ : 0 < χ) : passageU ν T ς χ c * E χ = passageU ν T ς χ x0 :=
    start_laplace_arrival hB hc ν T hx0 hxc hς hχ
  have hU1 (χ : ℝ) (hχ : 0 < χ) : 1 ≤ passageU ν T ς χ c :=
    ((held_passage_law hB hc ν T hς hcpos).2 χ hχ).1
  have hES (χ : ℝ) (hχ : 0 < χ) : E χ ≤ μ.real S := by
    have h := setIntegral_mono_on (μ := μ) (s := S)
      (f := fun ω ↦ Real.exp (-χ * startTime ν T x0 ς B hc c ω)) (g := fun _ ↦ (1 : ℝ))
      (start_exp_integrable hB hc ν T hx0 ς c hχ.le).integrableOn
      (integrable_const _).integrableOn hSm (fun ω _ ↦ Real.exp_le_one_iff.mpr (by
        have : 0 ≤ startTime ν T x0 ς B hc c ω := NNReal.coe_nonneg _
        nlinarith))
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ] using h
  have hEq (χ : ℝ) (hχ : 0 < χ) : passageU ν T ς χ x0 / passageU ν T ς χ c = E χ := by
    have hU := hUE χ hχ
    have hUne : passageU ν T ς χ c ≠ 0 := by linarith [hU1 χ hχ]
    field_simp
    linarith
  have hlim : Tendsto (fun χ ↦ passageU ν T ς χ x0 / passageU ν T ς χ c) (𝓝[>] 0) (𝓝 1) := by
    have h := (passageU_tendsto_one (T := T) hν hς x0).div
      (passageU_tendsto_one (T := T) hν hς c) one_ne_zero
    rw [div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hS1 : 1 ≤ μ.real S := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    rw [hEq χ hχ]
    exact hES χ hχ
  have hnull : μ {ω | startHit ν T x0 ς B hc c ω = ⊤} = 0 := by
    have hc' : {ω | startHit ν T x0 ς B hc c ω = ⊤} = Sᶜ := by
      ext ω
      simp [S]
    rw [hc']
    have hr : μ.real Sᶜ = 0 := by
      rw [measureReal_compl hSm, probReal_univ]
      linarith [measureReal_le_one (μ := μ) (s := S)]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hr
  refine ⟨hnull, fun χ hχ ↦ ?_⟩
  rw [hEq χ hχ, ← integral_add_compl hSm (start_exp_integrable hB hc ν T hx0 ς c hχ.le)]
  have hz : (∫ ω in Sᶜ, Real.exp (-χ * startTime ν T x0 ς B hc c ω) ∂μ) = 0 := by
    apply setIntegral_measure_zero
    have hc' : Sᶜ = {ω | startHit ν T x0 ς B hc c ω = ⊤} := by
      ext ω
      simp [S]
    rw [hc']
    exact hnull
  rw [hz, add_zero]

/-- SE6: the survival function from `x0` has the transform
`∫₀^∞ e^{-χt} S(t) dt = (1 - 𝒰_χ(x0)/𝒰_χ(c))/χ` for every `χ > 0`. -/
theorem start_survival_laplace (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {x0 ς χ c : ℝ}
    (hx0 : 0 ≤ x0) (hxc : x0 ≤ c) (hς : ς ≠ 0) (hχ : 0 < χ) (hcpos : 0 < c) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * startSurvival μ ν T x0 ς B hc c t) =
      (1 - passageU ν T ς χ x0 / passageU ν T ς χ c) / χ := by
  let τ := startTime ν T x0 ς B hc c
  have hτm : Measurable τ := startTime_measurable hB hc ν T x0 hx0 ς c
  have hτ0 (ω : Ω) : 0 ≤ τ ω := NNReal.coe_nonneg _
  let F : ℝ → Ω → ℝ := fun t ω ↦ Real.exp (-χ * t) * (if t < τ ω then 1 else 0)
  have hS (t : ℝ) : startSurvival μ ν T x0 ς B hc c t =
      ∫ ω, (if t < τ ω then (1 : ℝ) else 0) ∂μ := by
    have he : (fun ω ↦ if t < τ ω then (1 : ℝ) else 0) = {ω | t < τ ω}.indicator 1 := by
      funext ω
      by_cases h : t < τ ω <;> simp [h]
    rw [he, integral_indicator (measurableSet_lt measurable_const hτm)]
    simp [startSurvival, τ, Measure.real]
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
  have hl : (∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * startSurvival μ ν T x0 ς B hc c t) =
      ∫ t in Ioi (0 : ℝ), ∫ ω, F t ω ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [hS t, ← integral_const_mul]
  rw [hl, hswap]
  have hin (ω : Ω) : (∫ t in Ioi (0 : ℝ), F t ω) = (1 - Real.exp (-χ * τ ω)) / χ :=
    exp_Ioi_cut hχ (hτ0 ω)
  simp only [hin]
  rw [integral_div, integral_sub (integrable_const _)
      (start_exp_integrable hB hc ν T hx0 ς c hχ.le),
    integral_const, probReal_univ, one_smul,
    (start_passage_law hB hc ν T hx0 hxc hς hcpos).2 χ hχ]

end
end MindFormal.A739PassageEvaluation
