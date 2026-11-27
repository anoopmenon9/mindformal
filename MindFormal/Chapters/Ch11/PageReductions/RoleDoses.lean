import MindFormal.Chapters.Ch11.RoleDoses
import MindFormal.Chapters.Ch11.PageReductions.FlatEnclosure
set_option linter.style.header false

/-! R1's complete first-order role rows, with the original constant gain.
Only the finite display specification enters these calculated coefficients. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page
open scoped NNReal BigOperators
variable {N : ℕ} (P : Parameters N)

theorem cohold_lower {K D : Type*} [Fintype K] [Fintype D]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    {t U Te d : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hTe : 0 ≤ Te) (hd : 0 ≤ d)
    (a : D → ℝ) (ha : ∀ k, 0 ≤ a k) (hat : ∀ k, a k + d ≤ t)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (a k + d)) (Ioc (a l) (a l + d)))
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (role cue : Fin N)
    (hplateau : ∀ k, ∀ s ∈ Ioc (a k) (a k + d),
      stepSignal cut inputJump s role = U ∧ stepSignal cut targetJump s role = Te ∧
      stepSignal cut targetJump s cue = Te) :
    Fintype.card D*P.gain*((1-P.β)*U+P.β*Te)*Te*
        (d-(1-Real.exp (-P.rate*d))/P.rate) ≤
      firstOrderMatrix P cut inputJump targetJump role cue t := by
  let f := fun s ↦ P.gain *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r cue) s *
      ((1-P.β)*stepSignal cut inputJump s role+P.β*stepSignal cut targetJump s role)
  let C := (1-P.β)*U+P.β*Te
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have href := reference_bounds P cut inputJump targetJump (X := 1)
    (by linarith [P.activity.g_pos]) hu hmodel
  have hfi : IntervalIntegrable f volume 0 t :=
    firstOrder_integrable P cut inputJump targetJump role cue ht
  have hf0 : ∀ s ∈ Icc 0 t, 0 ≤ f s := by
    intro s hs
    have hm := P.gain_pos
    exact mul_nonneg (mul_nonneg hm.le (href s hs cue).2.1)
      (add_nonneg (mul_nonneg hb1 (hu s hs role)) (mul_nonneg hb (href s hs role).1.1))
  have hk (k : D) : P.gain*C*Te*(d-(1-Real.exp (-P.rate*d))/P.rate) ≤
      ∫ s in a k..a k + d, f s := by
    have hi : IntervalIntegrable f volume (a k) (a k + d) := hfi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (by linarith : a k ≤ a k+d)]
      exact Icc_subset_Icc (ha k) (hat k))
    have hg : IntervalIntegrable (fun s ↦ P.gain*C*(Te*(1-Real.exp (-P.rate*(s-a k)))))
        volume (a k) (a k + d) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlo := intervalIntegral.integral_mono_on_of_le_Ioo
      (by linarith : a k ≤ a k+d) hg hi (fun s hs ↦ by
        have hst : s ∈ Icc 0 t := ⟨(ha k).trans hs.1.le, hs.2.le.trans (hat k)⟩
        have hp := hplateau k s ⟨hs.1, hs.2.le⟩
        have hr := expConv_plateau_lower P.rate_pos (ha k) ⟨hs.1.le, hs.2.le⟩
          (stepSignal_integrable cut targetJump cue 0 s)
          (fun r hr ↦ (href r ⟨hr.1, hr.2.trans hst.2⟩ cue).1.1)
          (fun r hr ↦ (hplateau k r hr).2.2.ge)
        have hm : P.gain ≤ P.gain := le_rfl
        have hm0 := P.gain_pos.le.trans hm
        have he : Real.exp (-P.rate*(s-a k)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.rate_pos.le)
            (sub_nonneg.mpr hs.1.le))
        have hr0 : 0 ≤ Te*(1-Real.exp (-P.rate*(s-a k))) := mul_nonneg hTe (by linarith)
        dsimp only [f]
        rw [hp.1, hp.2.1]
        change _ ≤ P.gain * _ * C
        calc
          _ = P.gain*(Te*(1-Real.exp (-P.rate*(s-a k))))*C := by ring
          _ ≤ _ := by gcongr)
    rw [intervalIntegral.integral_const_mul, integral_plateau_rise P.rate_pos] at hlo
    simpa only [add_sub_cancel_left, mul_assoc] using hlo
  have hsum := (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hk k)).trans
    (sum_plateau_integrals_le ht hd a ha hat hdis hfi hf0)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  convert hsum using 1
  · dsimp [C]
    ring
  · rfl

/-- An unshown role receives zero forcing in every comparison entry. -/
theorem absent_row {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (role j : Fin N)
    (habsent : ∀ s ∈ Icc 0 t, stepSignal cut inputJump s role = 0) :
    firstOrderMatrix P cut inputJump targetJump role j t = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with s hs
  rw [uIoc_of_le ht] at hs
  have hst : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
  have hx : stepSignal cut targetJump s role = 0 := by
    rw [← hmodel s hst role]
    simp [normalizedTarget, habsent s hst, P.activity.g_pos.le]
  simp [habsent s hst, hx]

/-- R1's exact upper coefficient, including the cue's carried trace. -/
theorem cohold_upper {K D : Type*} [Fintype K] [Fintype D]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    {t U Te d : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hTe : 0 ≤ Te) (hd : 0 ≤ d)
    (a : D → ℝ) (ha : ∀ k, 0 ≤ a k) (hat : ∀ k, a k + d ≤ t)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (a k + d)) (Ioc (a l) (a l + d)))
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (role cue : Fin N)
    (hcue : ∀ s ∈ Icc 0 t, stepSignal cut targetJump s cue ≤ Te)
    (hplateau : ∀ k, ∀ s ∈ Ioc (a k) (a k + d),
      stepSignal cut inputJump s role = U ∧ stepSignal cut targetJump s role = Te)
    (habsent : ∀ s ∈ Icc 0 t, (∀ k, s ∉ Ioc (a k) (a k + d)) →
      stepSignal cut inputJump s role = 0) :
    firstOrderMatrix P cut inputJump targetJump role cue t ≤
      Fintype.card D*P.gain*((1-P.β)*U+P.β*Te)*Te*d := by
  let f := fun s ↦ P.gain *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r cue) s *
      ((1-P.β)*stepSignal cut inputJump s role+P.β*stepSignal cut targetJump s role)
  let C := P.gain*Te*((1-P.β)*U+P.β*Te)
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hm := P.gain_pos.le
  have hi : IntervalIntegrable f volume 0 t :=
    firstOrder_integrable P cut inputJump targetJump role cue ht
  have href := reference_bounds P cut inputJump targetJump (X := 1)
    (by linarith [P.activity.g_pos]) hu hmodel
  have hsub (k : D) : Ioc (a k) (a k + d) ⊆ Ioc 0 t :=
    Ioc_subset_Ioc (ha k) (hat k)
  have hi' (k : D) : IntegrableOn f (Ioc (a k) (a k + d)) volume := hi.1.mono_set (hsub k)
  have heq : (∫ s in (0 : ℝ)..t, f s) = ∑ k, ∫ s in a k..a k+d, f s := by
    rw [intervalIntegral.integral_of_le ht,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (iUnion_subset hsub)]
    · rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hdis hi']
      apply Finset.sum_congr rfl
      intro k _
      exact (intervalIntegral.integral_of_le (by linarith : a k ≤ a k+d)).symm
    · intro s hs
      have hst : s ∈ Icc 0 t := ⟨hs.1.1.le, hs.1.2⟩
      have hz := habsent s hst (by simpa only [mem_iUnion, not_exists] using hs.2)
      have hx : stepSignal cut targetJump s role = 0 := by
        rw [← hmodel s hst role]
        simp [normalizedTarget, hz, P.activity.g_pos.le]
      simp [f, hz, hx]
  have hle (k : D) : (∫ s in a k..a k+d, f s) ≤ C*d := by
    have hint : IntervalIntegrable f volume (a k) (a k+d) := hi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (by linarith : a k ≤ a k+d)]
      exact Icc_subset_Icc (ha k) (hat k))
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo
      (by linarith : a k ≤ a k+d) hint (intervalIntegrable_const (c := C)) (fun s hs ↦ by
        have hst : s ∈ Icc 0 t := ⟨(ha k).trans hs.1.le, hs.2.le.trans (hat k)⟩
        have hr := expConv_bounds P.rate_pos hst.1 (x₀ := 0) (by norm_num)
          (stepSignal_integrable cut targetJump cue 0 s)
          (fun r hr ↦ (href r ⟨hr.1, hr.2.trans hst.2⟩ cue).1.1)
          (fun r hr ↦ hcue r ⟨hr.1, hr.2.trans hst.2⟩)
        rw [max_eq_right hTe] at hr
        rcases hr with ⟨hr0, hrTe⟩
        have hg : P.gain ≤ P.gain := le_rfl
        have hp := hplateau k s ⟨hs.1, hs.2.le⟩
        dsimp only [f, C]
        rw [hp.1, hp.2]
        gcongr)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
      using hh
  change (∫ s in (0 : ℝ)..t, f s) ≤ _
  rw [heq]
  have hh := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hle k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact hh.trans_eq (by dsimp [C]; ring)


end
end MindFormal.PageReductions.Flat
