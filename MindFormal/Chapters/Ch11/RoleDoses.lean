import MindFormal.Chapters.Ch11.RoleCertificate
set_option linter.style.header false

/-! PG1.9: demonstration doses of the original gain and the exact display filter. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators

/-- A plateau's instruction trace dominates the exact rise from zero, even
when earlier presentations have left a nonzero trace. -/
theorem expConv_plateau_lower {ν a b T s : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (ha : 0 ≤ a) (hs : s ∈ Icc a b)
    (hf : IntervalIntegrable f volume 0 s) (hf0 : ∀ r ∈ Icc 0 s, 0 ≤ f r)
    (hp : ∀ r ∈ Ioc a b, T ≤ f r) :
    T*(1-Real.exp (-ν*(s-a))) ≤ expConv ν 0 f s := by
  have hm := expConv_mono hν (ha.trans hs.1) (x₀ := 0) (x₀' := 0) le_rfl
    (stepJump_integrable a T 0 s) hf (fun r hr ↦ by
      unfold stepJump
      split_ifs with hlt
      · exact hp r ⟨hlt, hr.2.trans hs.2⟩
      · exact hf0 r hr)
  rw [expConv_stepJump hν ha (ha.trans hs.1)] at hm
  rcases hs.1.lt_or_eq with hlt | heq
  · simpa only [ite_eq_left hlt] using hm
  · subst s
    simpa using hm

/-- The exact PG1.9 trace-dose factor d_e-h_e. -/
theorem integral_plateau_rise {ν : ℝ} (hν : 0 < ν) (a b T : ℝ) :
    (∫ s in a..b, T*(1-Real.exp (-ν*(s-a)))) =
      T*(b-a-(1-Real.exp (-ν*(b-a)))/ν) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun s ↦ T*((s-a)+Real.exp (-ν*(s-a))/ν))
        (T*(1-Real.exp (-ν*(s-a)))) s := by
    intro s _
    convert (((hasDerivAt_id s).sub_const a).add
      ((((hasDerivAt_id s).sub_const a).const_mul (-ν)).exp.div_const ν)).const_mul T using 1
    · ext r
      simp only [Pi.add_apply, id_eq]
    · simp only [id_eq]
      field_simp
      ring
  have hi : IntervalIntegrable (fun s ↦ T*(1-Real.exp (-ν*(s-a)))) volume a b :=
    (by fun_prop : Continuous fun s ↦ T*(1-Real.exp (-ν*(s-a)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [sub_self, mul_zero, Real.exp_zero, zero_add]
  ring

/-- Disjoint teaching intervals cannot contribute more than the entire
nonnegative dose. This is an integral fact, with no held trajectory estimate. -/
theorem sum_plateau_integrals_le {D : Type*} [Fintype D] {f : ℝ → ℝ}
    {H d : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (a : D → ℝ)
    (ha : ∀ k, 0 ≤ a k) (haH : ∀ k, a k + d ≤ H)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (a k + d)) (Ioc (a l) (a l + d)))
    (hi : IntervalIntegrable f volume 0 H) (hf : ∀ s ∈ Icc 0 H, 0 ≤ f s) :
    (∑ k, ∫ s in a k..a k + d, f s) ≤ ∫ s in (0 : ℝ)..H, f s := by
  have hsub (k : D) : Ioc (a k) (a k + d) ⊆ Ioc 0 H :=
    Ioc_subset_Ioc (ha k) (haH k)
  have hi' (k : D) : IntegrableOn f (Ioc (a k) (a k + d)) volume := hi.1.mono_set (hsub k)
  have he (k : D) : (∫ s in a k..a k + d, f s) = ∫ s in Ioc (a k) (a k + d), f s :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [he]
  rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hdis hi',
    intervalIntegral.integral_of_le hH]
  apply setIntegral_mono_set hi.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hf s ⟨hs.1.le, hs.2⟩
  · exact (iUnion_subset hsub).eventuallySubset

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- PG1.9: each of any finite family of disjoint coheld demonstrations adds
the entry's exact minimum dose. Earlier trace and all other doses remain.
All hypotheses describe the finite display, never its realized trajectory. -/
theorem role_dose_plateaux_lower {K D : Type*} [Fintype K] [Fintype D]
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
    Fintype.card D*P.m*((1-P.β)*U+P.β*Te)*Te*
        (d-(1-Real.exp (-P.rate*d))/P.rate) ≤
      roleDose P B hB H W ω cut inputJump targetJump role cue t := by
  let f := fun s ↦ actualGain G s *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r cue) s *
      ((1-P.β)*stepSignal cut inputJump s role+P.β*stepSignal cut targetJump s role)
  let C := (1-P.β)*U+P.β*Te
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have href := role_reference_bounds P cut inputJump targetJump (X := 1)
    (by linarith [P.activity.g_pos]) hu hmodel
  have hfi : IntervalIntegrable f volume 0 t :=
    role_dose_integrable P B hB H W ω cut inputJump targetJump role cue ht
  have hf0 : ∀ s ∈ Icc 0 t, 0 ≤ f s := by
    intro s hs
    have hm := P.m_pos.trans_le (role_gain_bounds P B hB H W ω s).1
    exact mul_nonneg (mul_nonneg hm.le (href s hs cue).2.1)
      (add_nonneg (mul_nonneg hb1 (hu s hs role)) (mul_nonneg hb (href s hs role).1.1))
  have hk (k : D) : P.m*C*Te*(d-(1-Real.exp (-P.rate*d))/P.rate) ≤
      ∫ s in a k..a k + d, f s := by
    have hi : IntervalIntegrable f volume (a k) (a k + d) := hfi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (by linarith : a k ≤ a k+d)]
      exact Icc_subset_Icc (ha k) (hat k))
    have hg : IntervalIntegrable (fun s ↦ P.m*C*(Te*(1-Real.exp (-P.rate*(s-a k)))))
        volume (a k) (a k + d) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlo := intervalIntegral.integral_mono_on_of_le_Ioo
      (by linarith : a k ≤ a k+d) hg hi (fun s hs ↦ by
        have hst : s ∈ Icc 0 t := ⟨(ha k).trans hs.1.le, hs.2.le.trans (hat k)⟩
        have hp := hplateau k s ⟨hs.1, hs.2.le⟩
        have hr := expConv_plateau_lower P.rate_pos (ha k) ⟨hs.1.le, hs.2.le⟩
          (stepSignal_integrable cut targetJump cue 0 s)
          (fun r hr ↦ (href r ⟨hr.1, hr.2.trans hst.2⟩ cue).1.1)
          (fun r hr ↦ (hplateau k r hr).2.2.ge)
        have hm := (role_gain_bounds P B hB H W ω s).1
        have hm0 := P.m_pos.le.trans hm
        have he : Real.exp (-P.rate*(s-a k)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.rate_pos.le)
            (sub_nonneg.mpr hs.1.le))
        have hr0 : 0 ≤ Te*(1-Real.exp (-P.rate*(s-a k))) := mul_nonneg hTe (by linarith)
        dsimp only [f]
        rw [hp.1, hp.2.1]
        change _ ≤ actualGain G s * _ * C
        calc
          _ = P.m*(Te*(1-Real.exp (-P.rate*(s-a k))))*C := by ring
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

/-- A role absent from the display has exactly zero comparison dose for
all incoming entries. Actual noisy links are bounded later by PG1.8. -/
theorem role_dose_absent {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (role j : Fin N)
    (habsent : ∀ s ∈ Icc 0 t, stepSignal cut inputJump s role = 0) :
    roleDose P B hB H W ω cut inputJump targetJump role j t = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with s hs
  rw [uIoc_of_le ht] at hs
  have hst : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
  have hx : stepSignal cut targetJump s role = 0 := by
    rw [← hmodel s hst role]
    simp [normalizedTarget, habsent s hst, P.activity.g_pos.le]
  simp [habsent s hst, hx]

/-- PG1.9's wrong-role baseline cap. The cue is displayed only at height
at most Te, and the role only in the listed coheld plateaux. These are finite
display conditions; the actual gain, trace and received world remain unchanged. -/
theorem role_dose_plateaux_upper {K D : Type*} [Fintype K] [Fintype D]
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
    roleDose P B hB H W ω cut inputJump targetJump role cue t ≤
      2*Fintype.card D*P.m*((1-P.β)*U+P.β*Te)*Te*d := by
  let f := fun s ↦ actualGain G s *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r cue) s *
      ((1-P.β)*stepSignal cut inputJump s role+P.β*stepSignal cut targetJump s role)
  let C := 2*P.m*Te*((1-P.β)*U+P.β*Te)
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hm := P.m_pos.le
  have hi : IntervalIntegrable f volume 0 t :=
    role_dose_integrable P B hB H W ω cut inputJump targetJump role cue ht
  have href := role_reference_bounds P cut inputJump targetJump (X := 1)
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
        have hg := (role_gain_bounds P B hB H W ω s).2.le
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
end MindFormal.Page
