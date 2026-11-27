import MindFormal.Example.A617PaperConsumers.BankDoses
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "E" => experimentWorld noise hnoise_pos B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

/-- The comparison gain is used only in this error bound. The actual gain
is evaluated on the complete moving vector residual throughout. -/
theorem actual_gain_error (t : ℝ) : |actualGain G t - m| ≤ m * ε := by
  have hh := gain_bounds m_pos ε_pos.le
    (fun a b ↦ |assembledResidual (G).data ((G).input t) ((G).state t) a b|)
  change m ≤ actualGain G t ∧ actualGain G t ≤ m * (1 + ε) at hh
  exact abs_le.mpr ⟨by nlinarith [m_pos, ε_pos], by nlinarith [hh.2]⟩

theorem dose_constant_comparison {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ)
    (hc : ∀ k, 0 ≤ cut k) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ 1)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget 1 g (stepSignal cut inputJump s) i = stepSignal cut targetJump s i)
    (i j : Fin 32) :
    |roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t -
      (∫ s in (0 : ℝ)..t, m * stepSignal cut targetJump s j *
        ((1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i))| ≤
      t * m * ε + m * jumpVariation cut targetJump t / traceRate := by
  let S := fun s ↦ stepSignal cut targetJump s j
  let rbar := expConv traceRate 0 S
  let C := fun s ↦ (1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i
  have href := role_reference_bounds cut inputJump targetJump (X := 1)
    (by norm_num) (fun s hs i ↦ (hu s hs i).1) hmodel
  have hC s (hs : s ∈ Icc 0 t) : 0 ≤ C s ∧ C s ≤ 1 := by
    dsimp [C, β]
    constructor <;> nlinarith [(hu s hs i).1, (hu s hs i).2,
      (href s hs i).1.1, (href s hs i).1.2]
  have hri : IntervalIntegrable rbar volume 0 t :=
    (expConv_integral (ν := traceRate) (x₀ := 0) ht
      (stepSignal_integrable cut targetJump j 0 t)).1.continuousOn.intervalIntegrable
  have hSi : IntervalIntegrable S volume 0 t := stepSignal_integrable cut targetJump j 0 t
  have hCi : IntervalIntegrable C volume 0 t :=
    ((stepSignal_integrable cut inputJump i 0 t).const_mul (1 - β)).add
      ((stepSignal_integrable cut targetJump i 0 t).const_mul β)
  have hplain : IntervalIntegrable (fun s ↦ m * S s * C s) volume 0 t := by
    convert (stepSignal_mul_integrable cut targetJump j hCi).const_mul m using 1
    ext s; dsimp [S]; ring
  have hdose := role_dose_integrable noise hnoise_pos B hB H W ω cut inputJump targetJump i j ht
  have hpoint s (hs : s ∈ Icc 0 t) :
      |actualGain G s * rbar s * C s - m * S s * C s| ≤ m * ε + m * |rbar s - S s| := by
    have hm0 := m_pos.le
    have he0 := ε_pos.le
    have hge := actual_gain_error noise hnoise_pos B hB H W ω s
    have hr : |rbar s| ≤ 1 := by
      rw [abs_of_nonneg (href s hs j).2.1]; exact (href s hs j).2.2
    have hCa : |C s| ≤ 1 := by rw [abs_of_nonneg (hC s hs).1]; exact (hC s hs).2
    rw [show actualGain G s * rbar s * C s - m * S s * C s =
      ((actualGain G s - m) * rbar s + m * (rbar s - S s)) * C s by ring]
    calc
      _ ≤ (|actualGain G s - m| * |rbar s| + m * |rbar s - S s|) * |C s| := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [abs_mul, abs_of_pos m_pos] using abs_add_le
          ((actualGain G s - m) * rbar s) (m * (rbar s - S s))
      _ ≤ (m * ε * 1 + m * |rbar s - S s|) * 1 := by gcongr
      _ = _ := by ring
  have he : roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t -
      (∫ s in (0 : ℝ)..t, m * S s * C s) =
      ∫ s in (0 : ℝ)..t, actualGain G s * rbar s * C s - m * S s * C s := by
    rw [intervalIntegral.integral_sub hdose hplain]; rfl
  rw [he]
  have hmono := intervalIntegral.integral_mono_on ht (hdose.sub hplain).abs
    (intervalIntegrable_const.add ((hri.sub hSi).abs.const_mul m)) hpoint
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hri.sub hSi).abs.const_mul m),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  have hlag := stepSignal_lag (by norm_num : 0 < traceRate) ht cut targetJump hc j
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans (hmono.trans ?_)
  have hh := mul_le_mul_of_nonneg_left hlag m_pos.le
  dsimp only [rbar, S] at *
  nlinarith

/-- Fixed finite budgets are far below the strict first-order gaps. -/
def noiseBudget : ℝ := 1 / 10 ^ 60
def relationCap : ℝ := 1 / 10 ^ 18
def acquisitionError : ℝ := 1 / 10 ^ 31

theorem teaching_budget_closed (reverse : Bool) :
    roleDoseBound 1 1 ready +
      roleLinkError 1 1 relationCap
        (jumpVariation teachingCut (teachingTarget reverse) ready)
        noiseBudget noiseBudget ready < relationCap := by
  have hv := teaching_variation reverse ready
  have hm := (role_budgets_mono (U := 1) (X := 1) (Kw := relationCap)
    (bx := noiseBudget) (bw := noiseBudget) (a := (ready : ℝ)) (t := (ready : ℝ))
    (V' := 24) (by norm_num) (by norm_num) (by norm_num [relationCap])
    (by norm_num [noiseBudget]) hv le_rfl).2.1
  have hn : roleDoseBound 1 1 ready +
      roleLinkError 1 1 relationCap 24 noiseBudget noiseBudget ready < relationCap := by
    norm_num [roleDoseBound, roleLinkError, roleActivityError, roleTargetError, roleRawError,
      roleLoss, relationCap, noiseBudget, ready, m, ε, β, ν]
  linarith

/-- The learned matrix follows from the sensed calendar and original
innovation budgets. Every signed link, old filler and self-link is covered. -/
theorem teaching_matrix (reverse : Bool)
    (hworld : ∀ᵐ z ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) ready →
      ∀ h, ChronologicalHistory h → ∀ i,
      0 ≤ strictPastInput W.world s h z i - teachingDisplay reverse s i ∧
      strictPastInput W.world s h z i - teachingDisplay reverse s i ≤ ε) :
    ∀ᵐ z ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) ready, ∀ i,
        |((E).supportHistory z).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget) →
      (∀ s ∈ Icc (0 : ℝ) ready, ∀ i j,
        |((E).supportHistory z).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) →
      ∀ i j, |mindRelation (((E).supportHistory z).state ready) i j -
        firstOrderMatrix reverse i j| < acquisitionError := by
  have hh := role_prefix_certificate noise hnoise_pos B hB H W ready
    teachingCut (teachingInput reverse) (teachingTarget reverse) teaching_cut_nonneg
    (U := 1) (X := 1) (Kw := relationCap) (bx := noiseBudget) (bw := noiseBudget)
    (by norm_num) (by norm_num [noiseBudget]) (by norm_num [relationCap])
    (by norm_num [g, noiseBudget])
    (fun s _ i ↦ teaching_display_bounds reverse s i)
    (fun s _ i ↦ congrFun (teaching_model reverse s) i) hworld (teaching_budget_closed reverse)
  filter_upwards [hh] with z hz hx hw i j
  have he := (hz hx hw ready ⟨ready.coe_nonneg, le_rfl⟩).2.2 i j
  have hd := dose_constant_comparison noise hnoise_pos B hB H W z
    teachingCut (teachingInput reverse) (teachingTarget reverse) teaching_cut_nonneg
    ready.coe_nonneg (fun s _ i ↦ teaching_display_bounds reverse s i)
    (fun s _ i ↦ congrFun (teaching_model reverse s) i) i j
  rw [teaching_first_order] at hd
  have hv := teaching_variation reverse ready
  have hm := (role_budgets_mono (U := 1) (X := 1) (Kw := relationCap)
    (bx := noiseBudget) (bw := noiseBudget) (a := (ready : ℝ)) (t := (ready : ℝ))
    (V' := 24) (by norm_num) (by norm_num) (by norm_num [relationCap])
    (by norm_num [noiseBudget]) hv le_rfl).2.1
  have hb : roleLinkError 1 1 relationCap 24 noiseBudget noiseBudget ready +
      (ready : ℝ) * m * ε + m * 24 / traceRate < acquisitionError := by
    norm_num [roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
      relationCap, noiseBudget, ready, m, ε, β, ν, traceRate, acquisitionError]
  have hv' := mul_le_mul_of_nonneg_left hv m_pos.le
  have hdiv := div_le_div_of_nonneg_right hv' (by norm_num : 0 ≤ traceRate)
  have hd' := hd.trans (add_le_add_right hdiv ((ready : ℝ) * m * ε))
  have ht := (abs_sub_le
    (mindRelation (((E).supportHistory z).state ready) i j)
    (roleDose noise hnoise_pos B hB H W z teachingCut
      (teachingInput reverse) (teachingTarget reverse) i j ready)
    (firstOrderMatrix reverse i j)).trans (add_le_add (he.trans hm) hd')
  exact ht.trans_lt (by linarith only [hb])

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
