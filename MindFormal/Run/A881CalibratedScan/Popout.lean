import MindFormal.Run.A881NativeBudgets.IntervalActivity
import MindFormal.Run.CompanionAttention.FirstCapture
import MindFormal.Equations.A881CalibratedScan.Calibration

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A prefix certificate for the complete evolving target, not a frozen
learned matrix. All intervals retain the actual original innovation. -/
theorem native_held_prefix_error (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ K z e₀ dT bx : ℝ, 0 ≤ e₀ → 0 ≤ dT → 0 ≤ bx →
      |activityPath E a i ω 0 - z| ≤ e₀ →
      ∀ t ∈ Icc (0 : ℝ) H,
      (∀ u ∈ Icc (0 : ℝ) t, |targetPath E a i ω u - K| ≤ dT) →
      (∀ u ∈ Icc (0 : ℝ) t, |innovationPath E a i ω u| ≤ bx) →
      |activityPath E a i ω t - referenceActivity (E.observed.member a).activity.ν K z t| ≤
        e₀ + dT + 8 * bx := by
  filter_upwards [A881NativeBudgets.native_interval_tracking E a i H hlo hup]
    with ω hω K z e₀ dT bx he hd hb hstart t ht htarget hnoise
  have hn : ∀ u ∈ Icc (0 : ℝ) t,
      |innovationPath E a i ω u - innovationPath E a i ω 0| ≤ 2 * bx := by
    intro u hu
    exact (abs_sub _ _).trans (by linarith [hnoise u hu, hnoise 0 ⟨le_rfl, ht.1⟩])
  have hh := hω 0 t le_rfl ht.1 ht.2 (fun _ ↦ K) z e₀ dT (2 * bx)
    intervalIntegrable_const (by positivity) hstart htarget hn
  have hc : expConv (E.observed.member a).activity.ν z (fun _ ↦ K) (t - 0) =
      referenceActivity (E.observed.member a).activity.ν K z t := by
    rw [sub_zero, expConv_eq, intervalIntegral.integral_mul_const]
    dsimp [referenceActivity]
    linear_combination K * expKernel_integral (E.observed.member a).activity.ν_pos t
  rw [hc] at hh
  have he0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (E.observed.member a).activity.ν_pos.le) ht.1)
  simp only [sub_zero] at hh
  nlinarith [mul_nonneg he (sub_nonneg.mpr he1), mul_nonneg hd he0]

structure FocusCalibration (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω)
    (K z e₀ dT bx eY : ℝ) : Prop where
  entry_error : 0 ≤ e₀
  target_error : 0 ≤ dT
  noise_error : 0 ≤ bx
  score_error : 0 ≤ eY
  entry : |activityPath E a i ω 0 - z| ≤ e₀
  eligible : E.observed.release a ω true = 0
  targets : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    |targetPath E a i ω t - K| ≤ dT
  innovations : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    |innovationPath E a i ω t| ≤ bx
  scores : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t →
    |nativeScore E a ω i t.toNNReal - activityPath E a i ω t| ≤ eY
  rivals : ∀ t ∈ Icc (0 : ℝ) H, beforeFirst E a H ω t → ∀ j, j ≠ i →
    nativeGuard E a ω j t.toNNReal < 0

/-- First literal IV selection, with errors in entry, complete target,
original innovation and score. Roots are shifted in level, not fitted in time. -/
theorem native_calibrated_focus (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ K z e₀ dT bx eY : ℝ,
      FocusCalibration E a i H ω K z e₀ dT bx eY →
      let b := max (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
      let err := e₀ + dT + 8 * bx + eY
      z < b - err → b + err < K →
      referenceLatency (E.observed.member a).activity.ν K z (b + err) ≤ H →
      ∃ t ∈ Icc (referenceLatency (E.observed.member a).activity.ν K z (b - err))
        (referenceLatency (E.observed.member a).activity.ν K z (b + err)),
        ((nativeClock E a H ω true).search 0).event = some (t, i) := by
  filter_upwards [native_held_prefix_error E a i H hlo hup, native_guard_actual E]
    with ω herror hguard K z e₀ dT bx eY C
  dsimp only
  let b := max (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
  let err := e₀ + dT + 8 * bx + eY
  intro hz ha hH
  have herr : 0 ≤ err := by dsimp [err]; linarith [C.entry_error,C.target_error,C.noise_error,C.score_error]
  have hν := (E.observed.member a).activity.ν_pos
  let hi := referenceLatency (E.observed.member a).activity.ν K z (b + err)
  have hzhi : z < b + err := by change z < b - err at hz; linarith
  have hhi : 0 < hi := reference_hit_pos hν hzhi ha
  have htrack (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (hb : beforeFirst E a H ω t) :=
    herror K z e₀ dT bx C.entry_error C.target_error C.noise_error C.entry t ht
      (fun u hu ↦ C.targets u ⟨hu.1, hu.2.trans ht.2⟩
        (fun v j he ↦ hu.2.trans (hb v j he)))
      (fun u hu ↦ C.innovations u ⟨hu.1, hu.2.trans ht.2⟩
        (fun v j he ↦ hu.2.trans (hb v j he)))
  let S := nativeClock E a H ω true
  have hrel : S.release 0 = 0 := S.initial_release
  obtain ⟨t, ht, he⟩ := search_selects_by_before (S.search 0) i
    (by rw [hrel]; exact hhi.le) hH (by
      intro hb
      have hx := (abs_le.mp (htrack hi ⟨hhi.le,hH⟩ hb)).1
      have hy := (abs_le.mp (C.scores hi ⟨hhi.le,hH⟩ hb)).1
      have hh := reference_hit_level hν hzhi ha
      change referenceActivity (E.observed.member a).activity.ν K z hi = b + err at hh
      rw [hh] at hx
      rw [native_clock_guard E a H ω hi ⟨hhi.le,hH⟩, hguard, C.eligible]
      have hα := le_max_left (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
      have hι := le_max_right (E.observed.member a).reads.awarenessBar (E.observed.member a).reads.attentionBar
      apply le_min _ (by simpa using hhi.le)
      apply le_min <;> dsimp [activityPath,err] at hx hy ⊢ <;> dsimp [b] at hx <;> linarith [C.score_error]) (by
      intro t ht hb j hj
      have ht' : t ∈ Icc (0 : ℝ) H := ⟨by simpa only [hrel] using ht.1, ht.2.trans hH⟩
      rw [native_clock_guard E a H ω t ht']
      exact (min_le_left _ _).trans_lt (C.rivals t ht' hb j hj))
  have ht0 : 0 ≤ t := by simpa only [hrel] using ht.1
  have htH : t ≤ H := ht.2.trans hH
  refine ⟨t, ⟨?_, ht.2⟩, he⟩
  by_contra! hbefore
  have hb : beforeFirst E a H ω t := by
    intro u j hu
    have hh := Option.some.inj (he.symm.trans hu)
    exact (congrArg Prod.fst hh).le
  have hx := (abs_le.mp (htrack t ⟨ht0,htH⟩ hb)).2
  have hy := (abs_le.mp (C.scores t ⟨ht0,htH⟩ hb)).2
  have hlt := reference_before_hit hν hz (show b - err < K by linarith) hbefore
  have hg := ((S.search 0).attained t i he).2.2
  rw [native_clock_guard E a H ω t ⟨ht0,htH⟩, hguard] at hg
  have hα := (le_min_iff.mp (le_min_iff.mp hg).1).1
  have hι := (le_min_iff.mp (le_min_iff.mp hg).1).2
  have hread : b ≤ activityPath E a i ω t + eY := by
    apply max_le
    · dsimp [activityPath]; linarith [C.score_error]
    · dsimp [activityPath] at hy ⊢; linarith
  linarith

end
end MindFormal.A881CalibratedScan
