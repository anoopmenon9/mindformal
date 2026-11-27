import MindFormal.Tools.StepConvolution
import MindFormal.Example.PageRoleBounds
import MindFormal.Example.PageRun
import MindFormal.Chapters.Ch10.WriterBudget
set_option linter.style.header false

/-! PG1.7: prefix discrepancies on the original page-family own-noise run. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- PG1.7: the activity/trace ceiling follows directly from the actual
normalized target and the activity innovations. No relation bound is needed.
The zero start is the existing experiment's constructed start. -/
theorem role_activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ mindActivity ((G).state s) i ∧ mindActivity ((G).state s) i ≤ X) ∧
      (0 ≤ mindTrace ((G).state s) i () ∧ mindTrace ((G).state s) i () ≤ X) := by
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity ((G).state s) i ≤ X := by
    intro s hs i
    have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
    have hc := (G).targetConv_le i hs.1
    change (G).targetConv i s ≤ max (mindActivity ((G).state 0) i) (1-P.activity.g) at hc
    rw [hstart, show mindActivity (0 : MindState (Fin N) 2 Unit Unit) i = 0 from rfl,
      max_eq_right (by linarith [P.activity.g_lt_one] : (0 : ℝ) ≤ 1-P.activity.g)] at hc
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
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    {t X Kw bx : ℝ} (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ P.a)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw) :
    ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((G).state s) i -
        expConv P.activity.ν 0 (fun r ↦ stepSignal cut targetJump r i) s| ≤
        roleTargetError P X Kw + 2*bx := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have ha := P.a_pos
  have hσ := P.activity.σ_pos
  have hd0 : 0 ≤ roleTargetError P X Kw := by
    unfold roleTargetError roleRawError
    positivity
  have htarget : ∀ᵐ r ∂volume, r ∈ Icc 0 t → ∀ i,
      |(G).target i r - stepSignal cut targetJump r i| ≤ roleTargetError P X Kw := by
    filter_upwards [hreturn] with r hr hrt i
    have hh := role_target_bound P ((G).state r) ((G).input r) (stepSignal cut inputJump r)
      ((G).pulse r) ((G).realPath r).property
      (fun j ↦ (hcaps r hrt j).1.2) (fun j ↦ (hcaps r hrt j).2.2)
      (hcap r hrt) ((G).input_nonneg r) (hu r hrt) (hr hrt) ((G).pulse_mem r) i
    rw [hmodel r hrt i] at hh
    exact hh
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  intro s hs i
  have hf := (G).target_integrable i hs.1
  have hg := stepSignal_integrable cut targetJump i 0 s
  have hc := expConv_sub_le (ν := P.activity.ν) (x₀ := 0) (xb₀ := 0)
    P.activity.ν_pos hs.1 hf hg (d₀ := 0) (by simp)
  have hi : (∫ r in (0 : ℝ)..s,
      Real.exp (-P.activity.ν*(s-r)) * |(G).target i r-stepSignal cut targetJump r i|) ≤
      ∫ r in (0 : ℝ)..s, Real.exp (-P.activity.ν*(s-r)) * roleTargetError P X Kw := by
    apply intervalIntegral.integral_mono_ae_restrict hs.1
      ((hf.sub hg).abs.continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous fun r ↦
        Real.exp (-P.activity.ν*(s-r)) * roleTargetError P X Kw).intervalIntegrable _ _)
    filter_upwards [ae_restrict_of_ae htarget, ae_restrict_mem measurableSet_Icc] with r hr hrs
    exact mul_le_mul_of_nonneg_left (hr ⟨hrs.1, hrs.2.trans hs.2⟩ i) (Real.exp_pos _).le
  have hi' := mul_le_mul_of_nonneg_left hi P.activity.ν_pos.le
  rw [intervalIntegral.integral_mul_const, ← mul_assoc,
    expKernel_integral P.activity.ν_pos s] at hi'
  have hc' : |(G).targetConv i s -
      expConv P.activity.ν 0 (fun r ↦ stepSignal cut targetJump r i) s| ≤
        roleTargetError P X Kw := by
    change |expConv P.activity.ν (mindActivity ((G).state 0) i) ((G).target i) s - _| ≤ _
    rw [hstart]
    change |expConv P.activity.ν 0 ((G).target i) s - _| ≤ _
    have hp := mul_nonneg hd0 (Real.exp_pos (-P.activity.ν*s)).le
    linarith
  have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
  exact (abs_sub_le _ ((G).targetConv i s) _).trans (by linarith)

/-- PG1.7: both integrated discrepancies follow on each stopped prefix,
with V_X the actual prefix jump sum. The D4 contraction and step cost are
derived above; the auxiliary cap is not a premise of the final certificate. -/
theorem role_integrated_discrepancies {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    {t X Kw bx : ℝ} (ht : 0 ≤ t) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ P.a)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw) (i : Fin N) :
    (∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i-stepSignal cut targetJump s i|) ≤
      roleActivityError P X Kw (jumpVariation cut targetJump t) bx t ∧
    (∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) i ()-
      expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
      roleActivityError P X Kw (jumpVariation cut targetJump t) bx t := by
  let S := fun s ↦ stepSignal cut targetJump s i
  let y := expConv P.activity.ν 0 S
  have hSi : IntervalIntegrable S volume 0 t := stepSignal_integrable cut targetJump i 0 t
  have hyi : IntervalIntegrable y volume 0 t :=
    (expConv_integral (ν := P.activity.ν) (x₀ := 0) ht hSi).1.continuousOn.intervalIntegrable
  have hxi : IntervalIntegrable (fun s ↦ mindActivity ((G).state s) i) volume 0 t :=
    ((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _
  have hn := role_near_step_relaxation P B hB H W ω cut inputJump targetJump
    hbx hKw hX hu hmodel hreturn hnoise hcap
  have hlag := stepSignal_lag P.activity.ν_pos ht cut targetJump hc i
  have hfirst : (∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i-S s|) ≤
      roleActivityError P X Kw (jumpVariation cut targetJump t) bx t := by
    have hi := intervalIntegral.integral_mono_on ht (hxi.sub hSi).abs
      (((hxi.sub hyi).abs).add ((hyi.sub hSi).abs))
      (fun s _ ↦ abs_sub_le (mindActivity ((G).state s) i) (y s) (S s))
    rw [intervalIntegral.integral_add (hxi.sub hyi).abs (hyi.sub hSi).abs] at hi
    have hnear := intervalIntegral.integral_mono_on ht (hxi.sub hyi).abs
      (intervalIntegrable_const (c := roleTargetError P X Kw+2*bx))
      (fun s hs ↦ hn s hs i)
    rw [intervalIntegral.integral_const] at hnear
    simp only [sub_zero, smul_eq_mul] at hnear
    dsimp only [roleActivityError]
    nlinarith
  refine ⟨hfirst, ?_⟩
  have hr := expConv_integral_abs_sub P.rate_pos ht hxi hSi
  have he : (∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) i ()-expConv P.rate 0 S s|) =
      ∫ s in (0 : ℝ)..t,
        |expConv P.rate 0 (fun r ↦ mindActivity ((G).state r) i) s-expConv P.rate 0 S s| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
    have heq := Logic.actual_trace_convolution G i () hs.1
    rw [hstart] at heq
    change mindTrace ((G).state s) i () = Real.exp (-P.rate*s)*0 +
      P.rate * ∫ r in (0 : ℝ)..s, Real.exp (-P.rate*(s-r))*mindActivity ((G).state r) i at heq
    dsimp only
    rw [heq]
    simp only [expConv_eq]
  rw [he]
  exact hr.trans hfirst

end
end MindFormal.Page
