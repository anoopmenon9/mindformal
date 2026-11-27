import MindFormal.Chapters.Ch10.L82.HistoryEnvelope
import MindFormal.Tools.ItoExponential

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The LM1.6 innovation budget for the native adapted activity row.
The source norm bound is on the whole actual row, and the time energy is
integrated exactly rather than bounded by its terminal value times time. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

def activityEnergy (nu G : ℝ) (t : ℝ≥0) : ℝ :=
  G^2*(Real.exp (2*nu*t)-1)/(2*nu)

theorem activityEnergy_nonnegative {nu : ℝ} (hnu : 0 < nu)
    (G : ℝ) (t : ℝ≥0) : 0 ≤ activityEnergy nu G t := by
  apply div_nonneg
  · exact mul_nonneg (sq_nonneg G)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  · positivity

theorem activityEnergy_positive {nu G : ℝ} (hnu : 0 < nu)
    (hG : G ≠ 0) {t : ℝ≥0} (ht : 0 < t) : 0 < activityEnergy nu G t := by
  apply div_pos
  · exact mul_pos (sq_pos_of_ne_zero hG)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  · positivity

/-- The integrating-factor energy on a closed finite horizon. -/
theorem activityEnergy_integral {nu : ℝ} (hnu : 0 < nu)
    (G : ℝ) (t : ℝ≥0) :
    (∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)^2*G^2) =
      activityEnergy nu G t := by
  have hd : ∀ s ∈ uIcc (0:ℝ) (t:ℝ),
      HasDerivAt (fun r ↦ G^2*Real.exp (2*nu*r)/(2*nu))
        (Real.exp (nu*s)^2*G^2) s := by
    intro s _
    have h := ((((hasDerivAt_id s).const_mul (2*nu)).exp).const_mul (G^2)).div_const
      (2*nu)
    apply h.congr_deriv
    dsimp
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    have he : (2:ℝ)*(nu*s)=2*nu*s := by ring
    rw [he]
    field_simp [hnu.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (nu*s)^2*G^2)).intervalIntegrable _ _)]
  simp only [mul_zero,Real.exp_zero,mul_one]
  unfold activityEnergy
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- No state, input, focus or shared source is frozen in this identification. -/
theorem weightedActivityRow_native (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ,∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,∀ j,
      weightedActivityRow E i j (s,ω) =
        Real.exp (E.mind.activity.ν*s)*E.ownLoading ω s (.inr (.inl i)) j := by
  have := E.ground.probability
  have hm (j : J) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        weightedActivityRow E i j (s,ω) =
          Real.exp (E.mind.activity.ν*s)*E.ownRow (.inr (.inl i))
            (activityRowBound_spec E i) j (s,ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (μ := E.ground.μ) (T := E.horizon)
      (P := fun z ↦ weightedActivityRow E i j z =
        Real.exp (E.mind.activity.ν*z.1)*E.ownRow (.inr (.inl i))
          (activityRowBound_spec E i) j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      exact (Lp.stronglyMeasurable (weightedActivityRow E i j)).measurableSet_eq_fun
        ((show StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
            Real.exp (E.mind.activity.ν*z.1)) from own_exponential_predictable E).mul
          (Lp.stronglyMeasurable (E.ownRow (.inr (.inl i))
            (activityRowBound_spec E i) j)))
    · exact coeFn_mulWeightOn E.horizon _ (own_exponential_predictable E)
        (fun s hs _ ↦ own_exponential_bound E s hs) _
  filter_upwards [ae_all_iff.mpr hm,
    ae_all_iff.mpr fun j ↦ E.ownRow_native (.inr (.inl i))
      (activityRowBound_spec E i) j] with ω hw hn
  filter_upwards [ae_all_iff.mpr hw,ae_all_iff.mpr hn] with s hs hr j
  rw [hs j,hr j]

theorem ownLoading_activity_bound (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    {G : ℝ} (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2) (ω : Ω) (s : ℝ) :
    ∑ j,(E.ownLoading ω s (.inr (.inl i)) j)^2 ≤ G^2 := by
  apply hG
  exact ⟨((ownGlobal E ω).realPath s).property,
    (ownGlobal E ω).input_nonneg s,(ownGlobal E ω).pulse_mem s⟩

/-- The exact deterministic time energy bounds the quadratic variation
of the actual weighted row, at every fixed subhorizon. -/
theorem own_weighted_energy (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    {G : ℝ} (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2)
    (t : ℝ≥0) (ht : t ≤ E.horizon) :
    ∀ᵐ ω ∂E.ground.μ,
      sqIntegral t (fun z j ↦ weightedActivityRow E i j z) ω ≤
        ENNReal.ofReal (activityEnergy E.mind.activity.ν G t) := by
  have := E.ground.probability
  have hfi : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (E.mind.activity.ν*s)^2*G^2)
      (Ioc 0 t) timeMeasure := by
    apply IntegrableOn.mono_set
      (show IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (E.mind.activity.ν*s)^2*G^2)
        (Icc 0 t) timeMeasure from (by fun_prop : Continuous _).integrableOn_Icc)
    exact Ioc_subset_Icc_self
  have hi : (∫⁻ s in Ioc 0 t,
      ENNReal.ofReal (Real.exp (E.mind.activity.ν*s)^2*G^2) ∂timeMeasure) =
      ENNReal.ofReal (activityEnergy E.mind.activity.ν G t) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg G)),
      setIntegral_Ioc_timeMeasure]
    congr 1
    rw [← activityEnergy_integral E.mind.activity.ν_pos G t]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    dsimp
    rw [max_eq_left hs.1]
  filter_upwards [weightedActivityRow_native E i] with ω hrow
  apply le_trans _ hi.le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hrow]
    with s hs
  have heq : (∑ j,‖weightedActivityRow E i j (s,ω)‖ₑ^2) =
      ENNReal.ofReal (Real.exp (E.mind.activity.ν*s)^2*
        ∑ j,(E.ownLoading ω s (.inr (.inl i)) j)^2) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg
      (sq_nonneg _) (sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,mul_pow]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (ownLoading_activity_bound E i hG ω s) (sq_nonneg _))

/-- Maximal two-sided LM1.6 bound for the native adapted innovation.
This uses no independence between sources, coefficients or other reads. -/
theorem own_weighted_tail (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    {G : ℝ} (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2)
    (t : ℝ≥0) (ht : t ≤ E.horizon) {b : ℝ} (hb : 0 < b)
    (hV : 0 < activityEnergy E.mind.activity.ν G t) :
    E.ground.μ {ω | ∃ s ≤ t,b ≤ |ownWeightedActivity E i s ω|} ≤
      ENNReal.ofReal (2*Real.exp (-b^2/(2*activityEnergy E.mind.activity.ν G t))) := by
  have := E.ground.probability
  apply le_trans _ (itoVecCont_exp_bound_abs E.bridge.brownian
    (weightedActivityRow E i) ht hb hV)
  apply measure_mono_ae
  filter_upwards [own_weighted_energy E i hG t ht] with ω hω hhit
  exact ⟨hhit,hω⟩

/-- A zero native activity loading contributes no error term, rather than
an exponential expression with a zero denominator. -/
theorem own_weighted_zero (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ (0:ℝ)^2)
    (t : ℝ≥0) (ht : t ≤ E.horizon) :
    ∀ᵐ ω ∂E.ground.μ,∀ s ≤ t,ownWeightedActivity E i s ω = 0 := by
  have := E.ground.probability
  filter_upwards [own_weighted_energy E i hG t ht,
    itoVecCont_eq_zero_of_sqIntegral E.bridge.brownian (weightedActivityRow E i)]
    with ω hQ hI
  have hzero : sqIntegral t (fun z j ↦ weightedActivityRow E i j z) ω = 0 := by
    exact le_antisymm (by simpa [activityEnergy] using hQ) zero_le
  exact hI t ht hzero

end
end MindFormal.Logic.L82
