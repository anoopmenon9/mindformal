import MindFormal.Tools.StepConvolution
import MindFormal.Example.A617PaperConsumers.BankBounds
import MindFormal.Run.A595Carried.Trace
set_option linter.style.header false

/-! PG1.7: prefix discrepancies on the original page-family own-noise run. -/
namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord) (hB :
        CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)

local notation "E" => experimentWorld noise hnoise_pos B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

/-- The actual experiment retains the rationally specified physical constants. -/
theorem physical_constants :
    (G).data.activity.ν = ν ∧ (G).data.activity.σ = 1 ∧
    (G).data.activity.g = g ∧ (G).data.rate () = traceRate ∧ (G).data.β = β := by
  have hd : (G).data = canonicalPresenceData (mind noise).drift := rfl
  rw [hd]
  norm_num [canonicalPresenceData, mind, base, RationalMind.toInstance, EquationInstance.drift]


/-- PG1.7: the activity/trace ceiling follows directly from the actual
normalized target and the activity innovations. No relation bound is needed.
The zero start is the existing experiment's constructed start. -/
theorem role_activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - g + 2 * b ≤ X)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ mindActivity ((G).state s) i ∧ mindActivity ((G).state s) i ≤ X) ∧
      (0 ≤ mindTrace ((G).state s) i () ∧ mindTrace ((G).state s) i () ≤ X) := by
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity ((G).state s) i ≤ X := by
    intro s hs i
    have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
    have hc := (G).targetConv_le i hs.1
    rw [(physical_constants noise hnoise_pos B hB H W ω).2.2.1] at hc
    rw [hstart, show mindActivity (0 : MindState (Fin 32) 2 (Fin 2) Unit) i = 0 from rfl,
      max_eq_right (by linarith [(by norm_num : g < 1)] : (0 : ℝ) ≤ 1 - g)] at hc
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨((G).realPath s).property.1 i, hx s hs i⟩,
    ⟨((G).realPath s).property.2 i (), (G).trace_le hs.1 le_rfl
      (fun j l ↦ by rw [hstart]; exact hX0)
      (fun r hr ↦ hx r ⟨hr.1, hr.2.trans hs.2⟩) i ()⟩⟩

/-- PG1.7: on a stopped prefix, a finite step display's relaxation differs
pointwise from actual activity by at most d_x+2b_x. The return hold is allowed
almost everywhere, so values at the finitely many display cuts impose no extra
world restriction. The auxiliary relation cap is discharged by the cap induction. -/
theorem role_near_step_relaxation {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ)
    {t X Kw bx : ℝ} (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ ε)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw) :
    ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((G).state s) i -
        expConv ν 0 (fun r ↦ stepSignal cut targetJump r i) s| ≤
        roleTargetError X Kw + 2 * bx := by
  have hcaps := role_activity_trace_caps noise hnoise_pos B hB H W ω hbx hX hnoise
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have ha := ε_pos
  have hσ := (by norm_num : (0 : ℝ) < 1)
  have hd0 : 0 ≤ roleTargetError X Kw := by
    unfold roleTargetError roleRawError
    positivity
  have htarget : ∀ᵐ r ∂volume, r ∈ Icc 0 t → ∀ i,
      |(G).target i r - stepSignal cut targetJump r i| ≤ roleTargetError X Kw := by
    filter_upwards [hreturn] with r hr hrt i
    have hh := role_target_bound noise ((G).state r) ((G).input r) (stepSignal cut inputJump r)
      ((G).pulse r) ((G).realPath r).property
      (fun j ↦ (hcaps r hrt j).1.2)
      (hcap r hrt) ((G).input_nonneg r) (hu r hrt) (hr hrt) ((G).pulse_mem r) i
    rw [hmodel r hrt i] at hh
    unfold PhysicalGlobalData.target
    have hd : (G).data = canonicalPresenceData (mind noise).drift := rfl
    rw [hd]
    convert hh using 1
    norm_num [canonicalPresenceData, mind, base,
      RationalMind.toInstance, EquationInstance.drift]
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  intro s hs i
  have hf := (G).target_integrable i hs.1
  have hg := stepSignal_integrable cut targetJump i 0 s
  have hc := expConv_sub_le (ν := ν) (x₀ := 0) (xb₀ := 0)
    (by norm_num : 0 < ν) hs.1 hf hg (d₀ := 0) (by simp)
  have hi : (∫ r in (0 : ℝ)..s,
      Real.exp (-ν * (s - r)) * |(G).target i r - stepSignal cut targetJump r i|) ≤
      ∫ r in (0 : ℝ)..s, Real.exp (-ν * (s - r)) * roleTargetError X Kw := by
    apply intervalIntegral.integral_mono_ae_restrict hs.1
      ((hf.sub hg).abs.continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous fun r ↦
        Real.exp (-ν * (s - r)) * roleTargetError X Kw).intervalIntegrable _ _)
    filter_upwards [ae_restrict_of_ae htarget, ae_restrict_mem measurableSet_Icc] with r hr hrs
    exact mul_le_mul_of_nonneg_left (hr ⟨hrs.1, hrs.2.trans hs.2⟩ i) (Real.exp_pos _).le
  have hi' := mul_le_mul_of_nonneg_left hi (by norm_num : 0 < ν).le
  rw [intervalIntegral.integral_mul_const, ← mul_assoc,
    expKernel_integral (by norm_num : 0 < ν) s] at hi'
  have hc' : |(G).targetConv i s -
      expConv ν 0 (fun r ↦ stepSignal cut targetJump r i) s| ≤
        roleTargetError X Kw := by
    unfold PhysicalGlobalData.targetConv
    rw [(physical_constants noise hnoise_pos B hB H W ω).1]
    rw [hstart]
    change |expConv ν 0 ((G).target i) s - _| ≤ _
    have hp := mul_nonneg hd0 (Real.exp_pos (-ν * s)).le
    linarith
  have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
  exact (abs_sub_le _ ((G).targetConv i s) _).trans (by linarith)

/-- PG1.7: both integrated discrepancies follow on each stopped prefix,
with V_X the actual prefix jump sum. The D4 contraction and step cost are
derived above; the auxiliary cap is not a premise of the final certificate. -/
theorem role_integrated_discrepancies {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) (hc : ∀ k, 0 ≤ cut k)
    {t X Kw bx : ℝ} (ht : 0 ≤ t) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ ε)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw) (i : Fin 32) :
    (∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i - stepSignal cut targetJump s i|) ≤
      roleActivityError X Kw (jumpVariation cut targetJump t) bx t ∧
    (∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) i () -
      expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
      roleActivityError X Kw (jumpVariation cut targetJump t) bx t := by
  let S := fun s ↦ stepSignal cut targetJump s i
  let y := expConv ν 0 S
  have hSi : IntervalIntegrable S volume 0 t := stepSignal_integrable cut targetJump i 0 t
  have hyi : IntervalIntegrable y volume 0 t :=
    (expConv_integral (ν := ν) (x₀ := 0) ht hSi).1.continuousOn.intervalIntegrable
  have hxi : IntervalIntegrable (fun s ↦ mindActivity ((G).state s) i) volume 0 t :=
    ((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _
  have hn := role_near_step_relaxation noise hnoise_pos B hB H W ω cut inputJump targetJump
    hbx hKw hX hu hmodel hreturn hnoise hcap
  have hlag := stepSignal_lag (by norm_num : 0 < ν) ht cut targetJump hc i
  have hfirst : (∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i - S s|) ≤
      roleActivityError X Kw (jumpVariation cut targetJump t) bx t := by
    have hi := intervalIntegral.integral_mono_on ht (hxi.sub hSi).abs
      (((hxi.sub hyi).abs).add ((hyi.sub hSi).abs))
      (fun s _ ↦ abs_sub_le (mindActivity ((G).state s) i) (y s) (S s))
    rw [intervalIntegral.integral_add (hxi.sub hyi).abs (hyi.sub hSi).abs] at hi
    have hnear := intervalIntegral.integral_mono_on ht (hxi.sub hyi).abs
      (intervalIntegrable_const (c := roleTargetError X Kw + 2 * bx))
      (fun s hs ↦ hn s hs i)
    rw [intervalIntegral.integral_const] at hnear
    simp only [sub_zero, smul_eq_mul] at hnear
    have hlag' : (∫ s in (0 : ℝ)..t, |y s - S s|) ≤
        jumpVariation cut targetJump t / ν := hlag
    exact hi.trans ((add_le_add hnear hlag').trans (by
      unfold roleActivityError
      nlinarith [mul_nonneg ht hbx]))
  refine ⟨hfirst, ?_⟩
  have hr := expConv_integral_abs_sub (by norm_num : 0 < traceRate) ht hxi hSi
  have he : (∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) i () - expConv traceRate 0 S s|) =
      ∫ s in (0 : ℝ)..t,
        |expConv traceRate 0 (fun r ↦ mindActivity ((G).state r) i) s -
          expConv traceRate 0 S s| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
    have heq := A595Carried.actual_trace_convolution G i () hs.1
    rw [hstart, (physical_constants noise hnoise_pos B hB H W ω).2.2.2.1] at heq
    change mindTrace ((G).state s) i () = Real.exp (-traceRate * s) * 0 +
      traceRate * ∫ r in (0 : ℝ)..s, Real.exp (-traceRate * (s - r)) * mindActivity ((G).state r)
          i at heq
    dsimp only
    rw [heq]
    simp only [expConv_eq]
  rw [he]
  exact hr.trans hfirst

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
