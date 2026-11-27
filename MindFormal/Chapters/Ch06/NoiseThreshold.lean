import MindFormal.Chapters.Ch06.ShortfallBound
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.13 (SI2)–(SI3): the finite-horizon noise threshold on the actual run. On the event that every
coordinate's innovation stays below its budget ϖ_d through H, the certificate keeps the thought's
actual complete target at most α + ε_T, so the convolution of its own target stays at most the
upper comparison's deterministic path, at most α − b_H. The reflected activity stays within twice
its innovation's running maximum of that convolution (RP5); the thought reaches α by H only if its
innovation reaches b_H/2, which has probability at most 2e^{−b_H²/(8χ²H)} ≤ 2e^{−b_H²/(8χ²𝒱₀(H))},
𝒱₀(H) = (e^{2νH} − 1)/(2ν), by the per-coordinate Gaussian bound; the budgets fail with
probability at most Σ_d 2e^{−ϖ_d²/(2χ²G_d²H)}. Every term is at most 2e^{−K_H/χ²}, and below the
threshold χ_{ε,H} the sum is below ε.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- I's comparison at a constant target a from x₀: a + (x₀ − a)e^{−νt}. -/
theorem expConv_const (ν x₀ a t : ℝ) (hν : 0 < ν) :
    expConv ν x₀ (fun _ ↦ a) t = a + (x₀ - a) * Real.exp (-ν * t) := by
  rw [expConv_eq]
  have h := expKernel_integral hν t
  have : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * a =
      (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w))) * a := intervalIntegral.integral_mul_const _ _
  rw [this, ← mul_assoc, h]
  ring

/-- 11.13 (SI2)–(SI3) ON AN EVENT, for any case of noise. With the conditions of
`noise_threshold_SI2` and a finite set `D` of coordinates with nonzero bounds `G_d`: given a
measurable event of well-constructed draws whose complement has probability at most
`Σ_{d ∈ D} 2e^{−ϖ_d²/(2(χG_d)²H)}` and on which every innovation stays below its budget through `H`,
and a bound `2e^{−b_H²/(8χ²𝒱₀(H))}` on the chance that the thought's activity innovation reaches
`b_H/2` by `H`: (SI2), its form `2(|D| + 1)e^{−K/χ²}`, and (SI3). -/
theorem noise_threshold_SI2_of_event {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (hH : 0 < H) (i : Fin N) {α x0 εT χ K bH V0 : ℝ} (ϖ G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hχ : 0 < χ)
    (hx0 : ∀ z, mindActivity (experiment.data.toPhysicalNoiseData.start z).val i ≤ x0)
    (hεT : 0 ≤ εT)
    (hbHdef : bH =
      (α - x0) * Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * H) -
      εT * (1 - Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * H)))
    (hbH : 0 < bH)
    (hcert : ∀ z, experiment.data.toPhysicalNoiseData.Good z →
      (∀ s ∈ Icc (0 : ℝ) H, ∀ c,
        |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) H, actualTarget experiment.data.toPhysicalNoiseData i z s ≤ α + εT)
    (D : Finset (CoordinateIndex (Fin N) n T Λ)) (hGD : ∀ c ∈ D, G c ≠ 0)
    (hK : K ≤ bH ^ 2 / (8 * V0) ∧ ∀ c ∈ D, K ≤ ϖ c ^ 2 / (2 * G c ^ 2 * H))
    (good : Set Ω)
    (hgsub : good ⊆ {z | experiment.data.toPhysicalNoiseData.Good z})
    (hgc : experiment.data.μ.real goodᶜ ≤
      ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))))
    (hgξ : ∀ z ∈ good, ∀ s ∈ Icc (0 : ℝ) H, ∀ c,
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c)
    (hBadμ : experiment.data.μ.real ({z | ∃ s ∈ Icc (0 : ℝ) H, bH / 2 ≤
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal (.inr (.inl i))|} ∩
        good) ≤ 2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0)))) :
    experiment.data.μ.real (goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalNoiseData H i z s}) ≤
      2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) +
        ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) ∧
    experiment.data.μ.real (goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalNoiseData H i z s}) ≤
      2 * ((D.card : ℝ) + 1) * Real.exp (-(K / χ ^ 2)) ∧
    ∀ ε, 0 < ε → ε < 1 → χ < Real.sqrt (K / Real.log (2 * ((D.card : ℝ) + 1) / ε)) →
      experiment.data.μ.real (goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalNoiseData H i z s}) < ε := by
  classical
  set S := experiment.data.toPhysicalNoiseData with hSdef
  set μ := experiment.data.μ with hμdef
  set ν := S.data.activity.ν with hνdef
  have hν : 0 < ν := S.data.activity.ν_pos
  have hHr : (0 : ℝ) < H := hH
  set P := μ.real (goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ), α ≤ actualScalarPath S H i z s})
    with hPdef
  -- the thought's activity innovation reaching b_H/2
  set Bad := {z | ∃ s ∈ Icc (0 : ℝ) H,
    bH / 2 ≤ |(S.globalData z).driver s.toNNReal (.inr (.inl i))|} with hBad
  have hsub : goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ), α ≤ actualScalarPath S H i z s} ⊆
      goodᶜ ∪ Bad ∩ good := by
    rintro z (hz | ⟨s, hs⟩)
    · exact Or.inl hz
    by_cases hz : z ∈ good
    swap
    · exact Or.inl hz
    refine Or.inr ⟨?_, hz⟩
    by_contra hzB
    set G' := S.globalData z with hG'def
    have hξ : ∀ r ∈ Icc (0 : ℝ) H, |G'.driver r.toNNReal (.inr (.inl i))| < bH / 2 := by
      intro r hr
      by_contra hn
      exact hzB ⟨r, hr, le_of_not_gt hn⟩
    have htarget := hcert z (hgsub hz) (fun s hs c ↦ hgξ z hz s hs c)
    have hcont : Continuous fun r : ℝ ↦ |G'.driver r.toNNReal (.inr (.inl i))| :=
      ((continuous_apply _).comp (G'.driver.continuous.comp continuous_real_toNNReal)).abs
    obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.2.1)
      (hcont.continuousOn (s := Icc 0 (s : ℝ)))
    have hϖ' := hξ r0 ⟨hr0.1, hr0.2.trans s.2.2⟩
    have hcorr := G'.activity_near_targetConv i (t1 := s)
      (ϖ := |G'.driver r0.toNNReal (.inr (.inl i))|) (fun r hr ↦ hmax hr) s ⟨s.2.1, le_rfl⟩
    have h0 : mindActivity (G'.state 0) i ≤ x0 := by
      rw [physicalGlobal_state_zero]; exact hx0 z
    have hconv : G'.targetConv i s ≤ expConv ν x0 (fun _ ↦ α + εT) s :=
      expConv_mono hν s.2.1 h0 (G'.target_integrable i s.2.1) intervalIntegrable_const
        fun w hw ↦ htarget w ⟨hw.1, hw.2.trans s.2.2⟩
    rw [expConv_const ν x0 (α + εT) s hν] at hconv
    have hes : Real.exp (-ν * H) ≤ Real.exp (-ν * s) :=
      Real.exp_le_exp.mpr (by nlinarith [s.2.2])
    have hdet : (x0 - (α + εT)) * Real.exp (-ν * s) ≤ (x0 - (α + εT)) * Real.exp (-ν * H) :=
      mul_le_mul_of_nonpos_left hes (by
        have he0 := Real.exp_pos (-ν * H)
        have he1 : Real.exp (-ν * H) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_pos hν hHr; linarith)
        have h1 : 0 ≤ εT * (1 - Real.exp (-ν * H)) := mul_nonneg hεT (by linarith)
        have h2 : 0 < (α - x0) * Real.exp (-ν * H) := by rw [hbHdef] at hbH; linarith
        have h3 : 0 < α - x0 := pos_of_mul_pos_left h2 he0.le
        linarith)
    have h1 := (abs_le.mp hcorr).2
    change α ≤ mindActivity (G'.state s) i at hs
    rw [hbHdef] at hϖ'
    linarith
  -- (SI2)
  have hrw : ∀ c, ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H) = ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H) :=
    fun c ↦ by ring_nf
  have hSI2 : P ≤ 2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) +
      ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) := by
    have h1 : P ≤ μ.real (goodᶜ ∪ Bad ∩ good) := measureReal_mono hsub
    have h2 := measureReal_union_le (μ := μ) goodᶜ (Bad ∩ good)
    simp only [hrw] at hgc
    linarith
  -- every term at most 2e^{−K/χ²}
  have hχ2 : 0 < χ ^ 2 := by positivity
  have hterm1 : 2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) ≤ 2 * Real.exp (-(K / χ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have : bH ^ 2 / (8 * χ ^ 2 * V0) = bH ^ 2 / (8 * V0) / χ ^ 2 := by field_simp
    rw [this]
    exact neg_le_neg (div_le_div_of_nonneg_right hK.1 hχ2.le)
  have hterm2 : ∀ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) ≤
      2 * Real.exp (-(K / χ ^ 2)) := by
    intro c hc
    have hGc := hGD c hc
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have : ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H) = ϖ c ^ 2 / (2 * G c ^ 2 * H) / χ ^ 2 := by
      field_simp
    rw [this]
    exact neg_le_neg (div_le_div_of_nonneg_right (hK.2 c hc) hχ2.le)
  have hSI2' : P ≤ 2 * ((D.card : ℝ) + 1) * Real.exp (-(K / χ ^ 2)) := by
    have hs := Finset.sum_le_card_nsmul D _ _ hterm2
    rw [nsmul_eq_mul] at hs
    nlinarith
  refine ⟨hSI2, hSI2', fun ε hε hε1 hχε ↦ ?_⟩
  -- (SI3)
  have hNpos : (0 : ℝ) < 2 * ((D.card : ℝ) + 1) := by positivity
  have hL : 0 < Real.log (2 * ((D.card : ℝ) + 1) / ε) := by
    apply Real.log_pos
    rw [one_lt_div hε]
    have : (1 : ℝ) ≤ (D.card : ℝ) + 1 := by linarith [(Nat.cast_nonneg D.card : (0 : ℝ) ≤ _)]
    linarith
  have hsq : χ ^ 2 < K / Real.log (2 * ((D.card : ℝ) + 1) / ε) :=
    (Real.lt_sqrt hχ.le).mp hχε
  have hLK : Real.log (2 * ((D.card : ℝ) + 1) / ε) < K / χ ^ 2 := by
    rw [lt_div_iff₀ hχ2]
    rw [lt_div_iff₀ hL] at hsq
    linarith
  have hexp : Real.exp (-(K / χ ^ 2)) < ε / (2 * ((D.card : ℝ) + 1)) := by
    have hL' : Real.exp (-Real.log (2 * ((D.card : ℝ) + 1) / ε)) =
        ε / (2 * ((D.card : ℝ) + 1)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (Real.exp_lt_exp.mpr (neg_lt_neg hLK)).trans_eq hL'
  calc P ≤ 2 * ((D.card : ℝ) + 1) * Real.exp (-(K / χ ^ 2)) := hSI2'
    _ < 2 * ((D.card : ℝ) + 1) * (ε / (2 * ((D.card : ℝ) + 1))) :=
        mul_lt_mul_of_pos_left hexp hNpos
    _ = ε := by field_simp

/-- 11.13 (SI2)–(SI3), THE FINITE-HORIZON NOISE THRESHOLD. See the module header; `χ` is the noise
size (the thought's activity loading norm at most χ, every coordinate's at most χG_d), `ϖ` the
budgets, `hcert` the certificate, `bH` the remaining activity gap, `V0` the unscaled
integrating-factor variance and `K` any constant at most K_H. -/
theorem noise_threshold_SI2 (experiment : AdmittedExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : 0 < H) (i : Fin N) {α x0 εT χ K bH V0 : ℝ} (ϖ G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hϖ : ∀ c, 0 < ϖ c) (hχ : 0 < χ)
    (hact : Real.sqrt (loadNormSq (experiment.constant.matrix (.inr (.inl i)))) ≤ χ)
    (hG : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ χ * G c)
    (hx0 : ∀ z, mindActivity (experiment.data.toPhysicalBrownianData.start z).val i ≤ x0)
    (hεT : 0 ≤ εT)
    (hbHdef : bH =
      (α - x0) * Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * H) -
      εT * (1 - Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * H)))
    (hbH : 0 < bH)
    (hV0 : V0 = (Real.exp (2 * experiment.data.toPhysicalBrownianData.data.activity.ν * H) - 1) /
      (2 * experiment.data.toPhysicalBrownianData.data.activity.ν))
    (hcert : ∀ z, experiment.data.toPhysicalBrownianData.Good z →
      (∀ s ∈ Icc (0 : ℝ) H, ∀ c,
        |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal c| < ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) H, actualTarget experiment.data.toPhysicalBrownianData i z s ≤ α + εT)
    (hK : K ≤ bH ^ 2 / (8 * V0) ∧
      ∀ c, experiment.constant.matrix c ≠ 0 → K ≤ ϖ c ^ 2 / (2 * G c ^ 2 * H)) :
    experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} ≤
      2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) +
        ∑ c ∈ Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0),
          2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) ∧
    experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} ≤
      2 * ((Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0)).card + 1) *
        Real.exp (-(K / χ ^ 2)) ∧
    ∀ ε, 0 < ε → ε < 1 → χ < Real.sqrt (K / Real.log (2 *
      ((Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0)).card + 1) / ε)) →
      experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} < ε := by
  classical
  set S := experiment.data.toPhysicalBrownianData with hSdef
  set μ := experiment.data.μ with hμdef
  have : IsProbabilityMeasure μ := experiment.ground.probability
  have : IsProbabilityMeasure experiment.ground.μ := experiment.ground.probability
  set ν := S.data.activity.ν with hνdef
  have hν : 0 < ν := S.data.activity.ν_pos
  have hHr : (0 : ℝ) < H := hH
  set M := experiment.constant.matrix with hMdef
  set D := Finset.univ.filter (fun c ↦ M c ≠ 0) with hDdef
  -- the budgets' event, inside the good realizations
  have hGm : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hGnull : μ {z | ¬ S.Good z} = 0 := ae_iff.mp (physicalBrownian_good_ae S)
  have hGμ : 1 - 0 ≤ experiment.ground.μ.real {z | S.Good z} := by
    have hc := probReal_add_probReal_compl (μ := μ) hGm
    have h0 : μ.real {z | S.Good z}ᶜ = 0 := by
      rw [measureReal_def, Set.compl_ofPred, hGnull, ENNReal.toReal_zero]
    change 1 - 0 ≤ μ.real {z | S.Good z}
    linarith
  obtain ⟨good, hgm, hgsub, hgμ, hgξ⟩ := admitted_allowance_event experiment hH ϖ
    (fun c ↦ χ * G c) hϖ hG {z | S.Good z} hGm (εu := 0) hGμ
  have hsum0 : 0 ≤ ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hgc : μ.real goodᶜ ≤ ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))) := by
    have hc := probReal_add_probReal_compl (μ := μ) hgm
    have hm := min_le_right 1 (0 + ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))))
    change 1 - min 1 (0 + _) ≤ μ.real good at hgμ
    linarith
  -- the thought's activity innovation reaching b_H/2
  have hgood := physicalBrownian_good_ae S
  have hBadμ : μ.real {z | ∃ s ∈ Icc (0 : ℝ) H,
      bH / 2 ≤ |(S.globalData z).driver s.toNNReal (.inr (.inl i))|} ≤
        2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) := by
    set a := M (.inr (.inl i))
    have hae : {z | ∃ s ∈ Icc (0 : ℝ) H,
        bH / 2 ≤ |(S.globalData z).driver s.toNNReal (.inr (.inl i))|} ≤ᵐ[μ]
        {z | ∃ r ≤ H, bH / 2 ≤ |loadedSum a experiment.ground.brownian r z|} := by
      filter_upwards [hgood] with z hzG hz
      obtain ⟨r, hr, hb⟩ := hz
      refine ⟨r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
      rw [← admitted_driver_eq experiment hzG]
      exact hb
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae (μ := μ))
    have h2 := loaded_excursion experiment.ground.isBrownian experiment.ground.joint_independent a
      H hH (half_pos hbH)
    refine h1.trans (h2.trans ?_)
    split_ifs with h0
    · positivity
    have hℓ : 0 < loadNormSq a := lt_of_le_of_ne (loadNormSq_nonneg a) (Ne.symm h0)
    have hℓχ : loadNormSq a ≤ χ ^ 2 := by
      rw [← Real.sq_sqrt (loadNormSq_nonneg a)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hact 2
    have hHV : (H : ℝ) ≤ V0 := by
      rw [hV0, le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (2 * ν * H)]
    have hLV : loadNormSq a * H ≤ χ ^ 2 * V0 := mul_le_mul hℓχ hHV hHr.le (sq_nonneg χ)
    have hpos : 0 < 8 * (loadNormSq a * H) := by positivity
    have hq : bH ^ 2 / (8 * χ ^ 2 * V0) ≤ (bH / 2) ^ 2 / (2 * loadNormSq a * H) := by
      rw [show (bH / 2) ^ 2 / (2 * loadNormSq a * H) = bH ^ 2 / (8 * (loadNormSq a * H)) by
        field_simp; ring, show 8 * χ ^ 2 * V0 = 8 * (χ ^ 2 * V0) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg bH) hpos (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  -- the nonzero rows have nonzero bounds
  have hGD : ∀ c ∈ D, G c ≠ 0 := by
    intro c hc h0
    have hMc : M c ≠ 0 := (Finset.mem_filter.mp hc).2
    have hn : loadNormSq (M c) ≠ 0 := fun h ↦
      hMc (funext fun j ↦ eq_zero_of_loadNormSq_eq_zero h j)
    have hp : 0 < Real.sqrt (loadNormSq (M c)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (loadNormSq_nonneg _) (Ne.symm hn))
    have := hG c
    rw [h0, mul_zero] at this
    linarith
  obtain ⟨h1, h2, h3⟩ := noise_threshold_SI2_of_event experiment.toNoise H hH i ϖ G hχ hx0 hεT
    hbHdef hbH hcert D hGD ⟨hK.1, fun c hc ↦ hK.2 c (Finset.mem_filter.mp hc).2⟩ good hgsub hgc hgξ
    ((measureReal_mono Set.inter_subset_left).trans hBadμ)
  have hmono := measureReal_mono (μ := μ) (Set.subset_union_right (s := goodᶜ)
    (t := {z | ∃ s : HorizonTime (H : ℝ), α ≤ actualScalarPath S H i z s}))
  exact ⟨hmono.trans h1, hmono.trans h2, fun ε hε hε1 hχε ↦ hmono.trans_lt (h3 ε hε hε1 hχε)⟩

end
end MindFormal
