import MindFormal.Tools.A764RetentionMonotone.LinearRead
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option linter.style.header false

/-! Which retention shapes a positive mixture admits.

For a scalar read `V(d) = ∫ e^{-zd} dρ(z)` with finite positive `ρ`:
* a finite nonnegative exponential sum has exactly its own atoms as representing
  measure; a single exponential, a constant included, is exactly a one-atom
  mixture, and a baseline plus one decaying exponential has two atoms, one at zero
  (`finite_spectrum_measure`, `exponential_iff_one_atom`, `baseline_two_atoms`);
* for a positive read the hazard `-V'/V` is the mean rate of the surviving mixture
  `e^{-zd} dρ / V(d)`, and its derivative is minus that rate's variance
  (`hazard_eq_mean`, `hazard_hasDerivAt`);
* no finite nonnegative exponential sum equals a nonconstant power curve
  `c (1 + θd)^{-a}` (`finite_ne_power`). -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- **The scalar criterion at its printed condition.** A read finite and continuous at
zero is a positive exponential mixture over delay, with a unique finite representing
measure, exactly when it is completely monotone on positive delays. -/
theorem mixture_iff_completelyMonotone (V : ℝ → ℝ) (h0 : ContinuousWithinAt V (Ici 0) 0) :
    TauCeti.IsCompletelyMonotoneOnIoi V ↔
      ∃! ρ : Measure ℝ≥0, IsFiniteMeasure ρ ∧
        ∀ d : ℝ, 0 ≤ d → V d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ := by
  have h := TauCeti.hausdorff_bernstein_widder_existsUnique V
  simp only [TauCeti.RepresentsLaplace, TauCeti.laplaceTransform] at h
  rw [← h]
  refine ⟨fun hV ↦ ⟨fun t ht ↦ ?_, hV⟩, fun hV ↦ hV.2⟩
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | hpos
  · exact h0
  · exact (hV.1.continuousOn.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt

/-- The representing measure's mass is the read at zero. -/
theorem mixture_mass {V : ℝ → ℝ} {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    (hV : ∀ d : ℝ, 0 ≤ d → V d = ∫ z, Real.exp (-(d * (z : ℝ))) ∂ρ) : ρ.real univ = V 0 :=
  (TauCeti.RepresentsLaplace.apply_zero ⟨inferInstance, hV⟩).symm

/-- **A finite spectrum is its own representing measure.** A read equal on
`[0, ∞)` to a finite nonnegative exponential sum has the atoms of that sum as its
unique representing measure. -/
theorem finite_spectrum_measure {V : ℝ → ℝ} {ρ : Measure ℝ≥0} (hρ : TauCeti.RepresentsLaplace ρ V)
    (S : Finset ℝ≥0) {w : ℝ≥0 → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hV : ∀ d : ℝ, 0 ≤ d → V d = ∑ z ∈ S, w z * Real.exp (-(d * (z : ℝ)))) :
    ρ = ∑ z ∈ S, ENNReal.ofReal (w z) • Measure.dirac z := by
  refine hρ.unique ⟨isFiniteMeasure_sum_dirac _ _, fun d hd ↦ ?_⟩
  rw [hV d hd, TauCeti.laplaceTransform, integral_sum_dirac _ _ (fun z ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hw _)]

/-- **A single exponential, a constant included, is exactly a one-atom mixture.** -/
theorem exponential_iff_one_atom {V : ℝ → ℝ} {ρ : Measure ℝ≥0}
    (hρ : TauCeti.RepresentsLaplace ρ V) :
    (∃ c : ℝ, 0 ≤ c ∧ ∃ z : ℝ≥0, ∀ d : ℝ, 0 ≤ d → V d = c * Real.exp (-(d * (z : ℝ)))) ↔
      ∃ w : ℝ≥0, ∃ z : ℝ≥0, ρ = (w : ℝ≥0∞) • Measure.dirac z := by
  constructor
  · rintro ⟨c, hc, z, hV⟩
    have h := finite_spectrum_measure hρ {z} (w := fun _ ↦ c) (fun _ ↦ hc)
      (fun d hd ↦ by rw [hV d hd, Finset.sum_singleton])
    rw [Finset.sum_singleton] at h
    exact ⟨c.toNNReal, z, h⟩
  · rintro ⟨w, z, rfl⟩
    refine ⟨w, w.coe_nonneg, z, fun d hd ↦ ?_⟩
    rw [hρ.eq_laplaceTransform hd, TauCeti.laplaceTransform_smul_measure,
      TauCeti.laplaceTransform_dirac, ENNReal.coe_toReal]

/-- **A baseline plus one decaying exponential has two atoms, one at zero.** -/
theorem baseline_two_atoms {V : ℝ → ℝ} {ρ : Measure ℝ≥0} (hρ : TauCeti.RepresentsLaplace ρ V)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {z : ℝ≥0}
    (hV : ∀ d : ℝ, 0 ≤ d → V d = b + c * Real.exp (-(d * (z : ℝ)))) (hz : z ≠ 0) :
    ρ = ENNReal.ofReal b • Measure.dirac 0 + ENNReal.ofReal c • Measure.dirac z := by
  classical
  have h := finite_spectrum_measure hρ {0, z} (w := fun y ↦ if y = 0 then b else c)
    (fun y ↦ by split_ifs <;> assumption) (fun d hd ↦ by
      rw [hV d hd, Finset.sum_pair (Ne.symm hz)]
      simp [hz])
  rw [Finset.sum_pair (Ne.symm hz)] at h
  simpa [hz] using h

/-! ## Hazard of a positive mixture -/

/-- The surviving mixture at delay `d`: the representing measure reweighted by
`e^{-zd} / V(d)`. -/
def surviving (ρ : Measure ℝ≥0) (d : ℝ) : Measure ℝ≥0 :=
  ρ.withDensity fun z ↦
    ((Real.exp (-(d * (z : ℝ))) / TauCeti.laplaceTransform ρ d).toNNReal : ℝ≥0∞)

theorem laplace_pos {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] (hne : ρ ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    0 < TauCeti.laplaceTransform ρ d := by
  have : NeZero ρ := ⟨hne⟩
  rw [TauCeti.laplaceTransform_apply]
  exact integral_exp_pos (TauCeti.integrable_exp_neg_mul ρ hd)

theorem integral_surviving {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] (hne : ρ ≠ 0) {d : ℝ}
    (hd : 0 ≤ d) (g : ℝ≥0 → ℝ) :
    ∫ z, g z ∂(surviving ρ d) =
      (∫ z, Real.exp (-(d * (z : ℝ))) * g z ∂ρ) / TauCeti.laplaceTransform ρ d := by
  have hL := laplace_pos hne hd
  rw [surviving, integral_withDensity_eq_integral_smul (by fun_prop)]
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only
  rw [Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hL.le)]
  ring

theorem surviving_probability {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] (hne : ρ ≠ 0) {d : ℝ}
    (hd : 0 ≤ d) : IsProbabilityMeasure (surviving ρ d) := by
  have hL := laplace_pos hne hd
  constructor
  rw [surviving, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun z : ℝ≥0 ↦
      Real.exp (-(d * (z : ℝ))) / TauCeti.laplaceTransform ρ d) ρ :=
    (TauCeti.integrable_exp_neg_mul ρ hd).div_const _
  have h := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun z ↦ div_nonneg (Real.exp_pos _).le hL.le)
  rw [integral_div, ← TauCeti.laplaceTransform_apply, div_self hL.ne', ENNReal.ofReal_one] at h
  rw [h]
  rfl

/-- The `k`-th weighted moment `∫ zᵏ e^{-zd} dρ`. -/
def moment (ρ : Measure ℝ≥0) (k : ℕ) (d : ℝ) : ℝ := ∫ z, (z : ℝ) ^ k * Real.exp (-(d * (z : ℝ))) ∂ρ

theorem moment_integrable {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] (k : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k * Real.exp (-(d * (z : ℝ)))) ρ := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (interior_mem hd) k (μ := ρ)
  have h2 := h.const_mul ((-1) ^ k)
  refine h2.congr (.of_forall fun z ↦ ?_)
  simp only [mul_neg]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

/-- The read and its first two derivatives through the weighted moments. -/
theorem mgf_derivs {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] {d : ℝ} (hd : 0 < d) :
    HasDerivAt (mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ) (-moment ρ 1 d) d ∧
      HasDerivAt (iteratedDeriv 1 (mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ)) (moment ρ 2 d) d ∧
      iteratedDeriv 1 (mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ) d = -moment ρ 1 d := by
  have hm := interior_mem (ρ := ρ) hd
  refine ⟨?_, ?_, ?_⟩
  · convert hasDerivAt_mgf hm using 1
    rw [moment, ← integral_neg]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [pow_one, mul_neg, neg_mul]
  · convert hasDerivAt_iteratedDeriv_mgf hm 1 using 1
    rw [moment]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mul_neg]; ring_nf
  · rw [iteratedDeriv_mgf hm 1, moment, ← integral_neg]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [pow_one, mul_neg, neg_mul]

/-- **The hazard of a positive read is the surviving mixture's mean rate.** -/
theorem hazard_eq_mean {V : ℝ → ℝ} {ρ : Measure ℝ≥0} (hρ : TauCeti.RepresentsLaplace ρ V)
    (hne : ρ ≠ 0) {d : ℝ} (hd : 0 < d) :
    0 < V d ∧ -deriv V d / V d = ∫ z, (z : ℝ) ∂(surviving ρ d) := by
  have := hρ.isFiniteMeasure
  have hL := laplace_pos hne hd.le
  have hev : V =ᶠ[𝓝 d] mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ := by
    filter_upwards [Ioi_mem_nhds hd] with y hy
    rw [hρ.eq_laplaceTransform (le_of_lt hy), TauCeti.laplaceTransform_eq_mgf]
  have hVd : V d = TauCeti.laplaceTransform ρ d := hρ.eq_laplaceTransform hd.le
  refine ⟨hVd ▸ hL, ?_⟩
  rw [hev.deriv_eq, (mgf_derivs hd).1.deriv, integral_surviving hne hd.le, hVd, neg_neg, moment]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [pow_one]; ring

/-- **Its derivative is minus the variance of the surviving rate.** -/
theorem hazard_hasDerivAt {V : ℝ → ℝ} {ρ : Measure ℝ≥0} (hρ : TauCeti.RepresentsLaplace ρ V)
    (hne : ρ ≠ 0) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun t ↦ -deriv V t / V t)
      (-∫ z, ((z : ℝ) - ∫ y, (y : ℝ) ∂(surviving ρ d)) ^ 2 ∂(surviving ρ d)) d := by
  have := hρ.isFiniteMeasure
  have hL := laplace_pos hne hd.le
  obtain ⟨h1, h2, h3⟩ := mgf_derivs (ρ := ρ) hd
  have hev : (fun t ↦ -deriv V t / V t) =ᶠ[𝓝 d] fun t ↦
      -iteratedDeriv 1 (mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ) t / mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ t := by
    filter_upwards [Ioi_mem_nhds hd] with t ht
    have hevt : V =ᶠ[𝓝 t] mgf (fun z : ℝ≥0 ↦ -(z : ℝ)) ρ := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      rw [hρ.eq_laplaceTransform (le_of_lt hy), TauCeti.laplaceTransform_eq_mgf]
    rw [hevt.deriv_eq, iteratedDeriv_one, hevt.eq_of_nhds]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hq := h2.neg.div h1 (by rw [← TauCeti.laplaceTransform_eq_mgf]; exact hL.ne')
  convert hq using 1
  set L := TauCeti.laplaceTransform ρ d with hLdef
  have hmean : ∫ y, (y : ℝ) ∂(surviving ρ d) = moment ρ 1 d / L := by
    rw [integral_surviving hne hd.le, moment]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [pow_one]; ring
  set m := moment ρ 1 d / L with hm
  have hI : ∫ z, Real.exp (-(d * (z : ℝ))) * ((z : ℝ) - m) ^ 2 ∂ρ =
      moment ρ 2 d - 2 * m * moment ρ 1 d + m ^ 2 * L := by
    have e1 := moment_integrable (ρ := ρ) 2 hd
    have e2 := moment_integrable (ρ := ρ) 1 hd
    have e0 := TauCeti.integrable_exp_neg_mul ρ hd.le
    have hfun : (fun z : ℝ≥0 ↦ Real.exp (-(d * (z : ℝ))) * ((z : ℝ) - m) ^ 2) =
        fun z : ℝ≥0 ↦ ((z : ℝ) ^ 2 * Real.exp (-(d * (z : ℝ))) -
          (2 * m) * ((z : ℝ) ^ 1 * Real.exp (-(d * (z : ℝ))))) +
          m ^ 2 * Real.exp (-(d * (z : ℝ))) := by
      funext z; ring
    have e12 : Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ 2 * Real.exp (-(d * (z : ℝ))) -
        (2 * m) * ((z : ℝ) ^ 1 * Real.exp (-(d * (z : ℝ))))) ρ := e1.sub (e2.const_mul _)
    rw [hfun, integral_add e12 (e0.const_mul _), integral_sub e1 (e2.const_mul _),
      integral_const_mul, integral_const_mul, ← moment, ← moment, ← TauCeti.laplaceTransform_apply]
  rw [hmean, integral_surviving hne hd.le, hI, Pi.neg_apply, h3,
    ← TauCeti.laplaceTransform_eq_mgf]
  rw [hm, ← hLdef]
  field_simp
  ring

/-! ## A finite spectrum is no power curve -/

theorem rpow_neg_double {a θ d : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hd : 0 ≤ d) :
    (2 : ℝ) ^ (-a) * (1 + θ * d) ^ (-a) ≤ (1 + 2 * θ * d) ^ (-a) := by
  have h1 : 0 < 1 + θ * d := by positivity
  have h2 : 0 < 1 + 2 * θ * d := by positivity
  rw [← Real.mul_rpow (by norm_num) h1.le]
  exact Real.rpow_le_rpow_of_nonpos h2 (by nlinarith) (by linarith)

/-- **A finite spectrum is no power curve.** No finite nonnegative exponential sum
equals a nonconstant power curve `c (1 + θ d)^{-a}` on `[0, ∞)`. -/
theorem finite_ne_power (S : Finset ℝ≥0) {w : ℝ≥0 → ℝ} (hw : ∀ z, 0 ≤ w z) {c a θ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hθ : 0 < θ) :
    ¬ ∀ d : ℝ, 0 ≤ d →
      ∑ z ∈ S, w z * Real.exp (-(d * (z : ℝ))) = c * (1 + θ * d) ^ (-a) := by
  classical
  intro h
  set F : ℝ → ℝ := fun d ↦ ∑ z ∈ S, w z * Real.exp (-(d * (z : ℝ))) with hF
  set W0 := ∑ z ∈ S.filter (· = 0), w z
  set Sp := S.filter (· ≠ 0)
  have hsplit : ∀ d, F d = W0 + ∑ z ∈ Sp, w z * Real.exp (-(d * (z : ℝ))) := by
    intro d
    rw [hF]
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not S (· = 0)]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [(Finset.mem_filter.mp hz).2]
    simp
  have hSp : ∀ d, 0 ≤ ∑ z ∈ Sp, w z * Real.exp (-(d * (z : ℝ))) :=
    fun d ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hw z) (Real.exp_pos _).le
  have hlim : Tendsto (fun d ↦ c * (1 + θ * d) ^ (-a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ ↦ 1 + θ * d) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hθ)
    simpa using ((tendsto_rpow_neg_atTop ha).comp h1).const_mul c
  have hW0 : W0 = 0 := by
    have hle : W0 ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 0] with d hd
      rw [← h d hd]
      change W0 ≤ F d
      rw [hsplit d]
      linarith [hSp d])
    exact le_antisymm hle (Finset.sum_nonneg fun z _ ↦ hw z)
  by_cases hne : Sp.Nonempty
  · set ζ := Sp.min' hne
    have hζ : 0 < (ζ : ℝ) := by
      have := (Finset.mem_filter.mp (Sp.min'_mem hne)).2
      exact lt_of_le_of_ne ζ.coe_nonneg (fun h ↦ this (NNReal.coe_eq_zero.mp h.symm))
    have hdecay : ∀ d, 0 ≤ d → F (2 * d) ≤ Real.exp (-(ζ * d)) * F d := by
      intro d hd
      rw [hsplit, hsplit, hW0, zero_add, zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hzζ : (ζ : ℝ) ≤ z := Sp.min'_le z hz
      have : Real.exp (-(2 * d * (z : ℝ))) ≤ Real.exp (-(ζ * d)) * Real.exp (-(d * (z : ℝ))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      calc w z * Real.exp (-(2 * d * (z : ℝ)))
          ≤ w z * (Real.exp (-(ζ * d)) * Real.exp (-(d * (z : ℝ)))) :=
            mul_le_mul_of_nonneg_left this (hw z)
        _ = _ := by ring
    set d := (a * Real.log 2 + 1) / ζ with hd
    have hd0 : 0 ≤ d := div_nonneg (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
      hζ.le
    have hpow := rpow_neg_double ha hθ hd0
    have h2d := h (2 * d) (by positivity)
    have h1d := h d hd0
    have hdec := hdecay d hd0
    rw [show F (2 * d) = c * (1 + θ * (2 * d)) ^ (-a) from h2d,
      show F d = c * (1 + θ * d) ^ (-a) from h1d] at hdec
    have hP : 0 < (1 + θ * d) ^ (-a) := Real.rpow_pos_of_pos (by positivity) _
    have hkey : (2 : ℝ) ^ (-a) ≤ Real.exp (-(ζ * d)) := by
      have : c * ((2 : ℝ) ^ (-a) * (1 + θ * d) ^ (-a)) ≤
          c * (Real.exp (-(ζ * d)) * (1 + θ * d) ^ (-a)) := by
        calc c * ((2 : ℝ) ^ (-a) * (1 + θ * d) ^ (-a)) ≤ c * (1 + θ * (2 * d)) ^ (-a) := by
              rw [show θ * (2 * d) = 2 * θ * d by ring]
              exact mul_le_mul_of_nonneg_left hpow hc.le
          _ ≤ _ := by linarith
      have := le_of_mul_le_mul_left this hc
      exact le_of_mul_le_mul_right this hP
    have hexp : Real.exp (-(ζ * d)) = (2 : ℝ) ^ (-a) * Real.exp (-1) := by
      rw [hd, mul_div_cancel₀ _ hζ.ne', Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 1; ring
    rw [hexp] at hkey
    have h2pos : 0 < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
    have : Real.exp (-1) < 1 := by simp
    nlinarith
  · have hF0 := h 0 le_rfl
    change F 0 = _ at hF0
    rw [hsplit, hW0, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hF0
    simp at hF0
    linarith

end
end MindFormal.A764RetentionMonotone
