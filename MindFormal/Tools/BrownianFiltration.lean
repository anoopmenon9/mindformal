import MathFin.Foundations.ItoIsometryAdapted
set_option linter.style.header false

/-!
Several Brownian sources on one filtration. The ported Itô stack (`vendor/`) integrates against
one Brownian motion in its own natural filtration; the run's integrand reads every source and the
start, so the integral is re-based here on a filtration in which each of finitely many sources is
Brownian. The structure's fields are the ground's (`EquationGround`): each source Brownian, each
adapted, the whole paths independent, and the vector of all increments after any time independent
of the information at that time. The lemmas are the increment facts the integral uses: the
martingale difference, the square kernel, and the rectangle pairing, with the pairing of two
different sources zero.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Finitely or infinitely many standard Brownian sources `B j` on one filtration `ℱ`: each source
is Brownian under `μ` and adapted to `ℱ`; the sources' whole paths are independent; and for every
time `s` the vector of all increments after `s` is independent of `ℱ s`. -/
structure BrownianFiltration {Ω J : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (B : J → ℝ≥0 → Ω → ℝ) : Prop where
  brownian : ∀ j, IsBrownianReal (B j) μ
  adapted : ∀ j, StronglyAdapted ℱ (B j)
  joint_independent : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ
  future_independent : ∀ s : ℝ≥0, Indep (ℱ s)
    (MeasurableSpace.comap (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z)
      inferInstance) μ

namespace BrownianFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A source at time `s` is known at any later time `t`. -/
theorem measurable_le (hB : BrownianFiltration μ ℱ B) (j : J) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[ℱ t] (B j s) :=
  (hB.adapted j s).measurable.mono (ℱ.mono hst) le_rfl

/-- Each source value is measurable. -/
theorem measurable (hB : BrownianFiltration μ ℱ B) (j : J) (t : ℝ≥0) : Measurable (B j t) :=
  (hB.adapted j t).measurable.mono (ℱ.le t) le_rfl

/-- What is known at `s` is independent of any measurable function of the increments after `s`. -/
theorem indepFun_future (hB : BrownianFiltration μ ℱ B) {s : ℝ≥0} {φ : Ω → ℝ}
    (hφ : Measurable[ℱ s] φ) {H : (J × ℝ≥0 → ℝ) → ℝ} (hH : Measurable H) :
    IndepFun φ (fun z ↦ H (fun p ↦ B p.1 (s + p.2) z - B p.1 s z)) μ := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hB.future_independent s) ?_)
    hφ.comap_le
  rw [show (fun z ↦ H (fun p ↦ B p.1 (s + p.2) z - B p.1 s z))
      = H ∘ (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hH.comap_le

omit mΩ in
/-- An increment after `s` read through the vector of increments after `s`. -/
theorem increment_eq_future {s t : ℝ≥0} (hst : s ≤ t) (j : J) (z : Ω) :
    B j t z - B j s z = (fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) (j, t - s) := by
  simp only [add_tsub_cancel_of_le hst]

/-- What is known at `s` is independent of a later increment of any source. -/
theorem indepFun_increment (hB : BrownianFiltration μ ℱ B) (j : J) {s t : ℝ≥0} (hst : s ≤ t)
    {φ : Ω → ℝ} (hφ : Measurable[ℱ s] φ) :
    IndepFun φ (fun z ↦ B j t z - B j s z) μ := by
  have h := hB.indepFun_future hφ (H := fun x ↦ x (j, t - s)) (measurable_pi_apply _)
  simpa only [← increment_eq_future hst] using h

/-- Each increment of a source is centered. -/
theorem integral_increment (hB : BrownianFiltration μ ℱ B) (j : J) (s t : ℝ≥0) :
    ∫ z, (B j t z - B j s z) ∂μ = 0 := by
  have h := ((hB.brownian j).hasLaw_sub t s).integral_eq
  rwa [integral_id_gaussianReal] at h

/-- The martingale difference: what is known at `s`, times a later increment, has mean zero. -/
theorem integral_mul_increment (hB : BrownianFiltration μ ℱ B) (j : J) {s t : ℝ≥0}
    (hst : s ≤ t) {φ : Ω → ℝ} (hφ : Measurable[ℱ s] φ) :
    ∫ z, φ z * (B j t z - B j s z) ∂μ = 0 := by
  rw [(hB.indepFun_increment j hst hφ).integral_fun_mul_eq_mul_integral
      (hφ.mono (ℱ.le s) le_rfl).aestronglyMeasurable
      ((hB.measurable j t).sub (hB.measurable j s)).aestronglyMeasurable,
    hB.integral_increment j s t, mul_zero]

/-- The square kernel: what is known at `s`, times a later increment squared, has mean
`E[χ] (t - s)`. -/
theorem integral_mul_increment_sq (hB : BrownianFiltration μ ℱ B) (j : J) {s t : ℝ≥0}
    (hst : s ≤ t) {χ : Ω → ℝ} (hχ : Measurable[ℱ s] χ) :
    ∫ z, χ z * (B j t z - B j s z) ^ 2 ∂μ = (∫ z, χ z ∂μ) * ((t : ℝ) - s) := by
  have hi := (hB.indepFun_increment j hst hχ).comp (φ := id) (ψ := fun x : ℝ ↦ x ^ 2)
    measurable_id (by fun_prop)
  have key := hi.integral_fun_mul_eq_mul_integral (hχ.mono (ℱ.le s) le_rfl).aestronglyMeasurable
    (((hB.measurable j t).sub (hB.measurable j s)).pow_const 2).aestronglyMeasurable
  simp only [Function.comp_apply, id_eq] at key
  rw [key, MathFin.ItoIsometryAdapted.integral_increment_sq (hB.brownian j).toIsPreBrownianReal hst]

/-- Two increments of sources after a common start `a`: their product has mean `min b c - a` for
one source and `0` for two different sources. -/
theorem integral_increment_mul_increment [DecidableEq J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B)
    (j k : J) {a b c : ℝ≥0} (hab : a ≤ b) (hac : a ≤ c) :
    ∫ z, (B j b z - B j a z) * (B k c z - B k a z) ∂μ
      = if j = k then ((min b c : ℝ≥0) : ℝ) - a else 0 := by
  split_ifs with hjk
  · subst hjk
    exact MathFin.ItoIsometryAdapted.integral_two_increment (hB.brownian j).toIsPreBrownianReal
      hab hac
  · have hi := (hB.joint_independent.indepFun hjk).comp
      (φ := fun x : ℝ≥0 → ℝ ↦ x b - x a) (ψ := fun x : ℝ≥0 → ℝ ↦ x c - x a)
      (by fun_prop) (by fun_prop)
    have key := hi.integral_fun_mul_eq_mul_integral
      ((hB.measurable j b).sub (hB.measurable j a)).aestronglyMeasurable
      ((hB.measurable k c).sub (hB.measurable k a)).aestronglyMeasurable
    simp only [Function.comp_apply] at key
    rw [key, hB.integral_increment j a b, zero_mul]

/-- Square-integrability of what is known at `s` times a later increment. -/
theorem memLp_mul_increment (hB : BrownianFiltration μ ℱ B) (j : J) {s t : ℝ≥0} (hst : s ≤ t)
    {φ : Ω → ℝ} (hφ : Measurable[ℱ s] φ) (hφ2 : MemLp φ 2 μ) :
    MemLp (fun z ↦ φ z * (B j t z - B j s z)) 2 μ := by
  have hφm : Measurable φ := hφ.mono (ℱ.le s) le_rfl
  have hΔm : Measurable (fun z ↦ B j t z - B j s z) := (hB.measurable j t).sub (hB.measurable j s)
  have hΔsq : Integrable (fun z ↦ (B j t z - B j s z) ^ 2) μ :=
    (hB.brownian j).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_sub.memLp_two
      |>.integrable_sq
  have hi := (hB.indepFun_increment j hst hφ).comp (φ := fun x : ℝ ↦ x ^ 2)
    (ψ := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
  have hprod : Integrable (fun z ↦ (φ z) ^ 2 * (B j t z - B j s z) ^ 2) μ :=
    hi.integrable_mul hφ2.integrable_sq hΔsq
  refine (memLp_two_iff_integrable_sq (hφm.mul hΔm).aestronglyMeasurable).mpr ?_
  simpa [mul_pow] using hprod

/-- A bounded factor times a product of two increments is integrable. -/
theorem integrable_bdd_mul_increments [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) (j k : J) (a b c d : ℝ≥0) :
    Integrable (fun z ↦ h z * ((B j b z - B j a z) * (B k d z - B k c z))) μ := by
  have hprod : Integrable (fun z ↦ (B j b z - B j a z) * (B k d z - B k c z)) μ :=
    (hB.brownian j).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_sub.memLp_two
      |>.integrable_mul
        (hB.brownian k).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  exact hprod.bdd_mul hh.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)

/-- The rectangle pairing, oriented case `s ≤ s'`. -/
private theorem rect_pairing_aux [DecidableEq J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B)
    (j k : J) {f g : Ω → ℝ} {s t s' t' : ℝ≥0} (hf : Measurable[ℱ s] f) (hg : Measurable[ℱ s'] g)
    {Cf Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (hst' : s' ≤ t') (hss' : s ≤ s') :
    ∫ z, (f z * (B j t z - B j s z)) * (g z * (B k t' z - B k s' z)) ∂μ
      = if j = k then (∫ z, f z * g z ∂μ) * max 0 ((min (t : ℝ) t') - max (s : ℝ) s') else 0 := by
  have hfg : Measurable[ℱ s'] (fun z ↦ f z * g z) := (hf.mono (ℱ.mono hss') le_rfl).mul hg
  have hfgb : ∀ z, |f z * g z| ≤ Cf * Cg := fun z ↦ by
    rw [abs_mul]
    exact mul_le_mul (hfb z) (hgb z) (abs_nonneg _) (le_trans (abs_nonneg _) (hfb z))
  have hmax : max (s : ℝ) s' = (s' : ℝ) := max_eq_right (by exact_mod_cast hss')
  rw [hmax]
  by_cases hts : t ≤ s'
  · -- the first increment is over before the second starts
    have hχ : Measurable[ℱ s'] (fun z ↦ f z * (B j t z - B j s z) * g z) :=
      ((hf.mono (ℱ.mono hss') le_rfl).mul
        ((hB.measurable_le j hts).sub (hB.measurable_le j hss'))).mul hg
    have h0 := hB.integral_mul_increment k hst' hχ
    have hzero : max (0 : ℝ) ((min (t : ℝ) t') - s') = 0 := by
      refine max_eq_left ?_
      have : (min (t : ℝ) t') ≤ (s' : ℝ) := le_trans (min_le_left _ _) (by exact_mod_cast hts)
      linarith
    rw [hzero, mul_zero, ite_self, ← h0]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  · -- split the first increment at the later start
    replace hts := not_le.mp hts
    have hT1 : ∫ z, f z * g z * ((B j s' z - B j s z) * (B k t' z - B k s' z)) ∂μ = 0 := by
      have hχ : Measurable[ℱ s'] (fun z ↦ f z * g z * (B j s' z - B j s z)) :=
        hfg.mul ((hB.measurable_le j le_rfl).sub (hB.measurable_le j hss'))
      rw [← hB.integral_mul_increment k hst' hχ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hindep : IndepFun (fun z ↦ f z * g z)
        (fun z ↦ (B j t z - B j s' z) * (B k t' z - B k s' z)) μ := by
      have hi := hB.indepFun_future hfg
        (H := fun x ↦ x (j, t - s') * x (k, t' - s'))
        ((measurable_pi_apply _).mul (measurable_pi_apply _))
      simpa only [← increment_eq_future hts.le, ← increment_eq_future hst'] using hi
    have hXm : Measurable (fun z ↦ (B j t z - B j s' z) * (B k t' z - B k s' z)) :=
      ((hB.measurable j t).sub (hB.measurable j s')).mul
        ((hB.measurable k t').sub (hB.measurable k s'))
    have hT2 : ∫ z, f z * g z * ((B j t z - B j s' z) * (B k t' z - B k s' z)) ∂μ
        = (∫ z, f z * g z ∂μ) * (if j = k then ((min t t' : ℝ≥0) : ℝ) - s' else 0) := by
      rw [hindep.integral_fun_mul_eq_mul_integral
          (hfg.mono (ℱ.le s') le_rfl).aestronglyMeasurable hXm.aestronglyMeasurable,
        hB.integral_increment_mul_increment j k hts.le hst']
    have hsum : ∫ z, (f z * (B j t z - B j s z)) * (g z * (B k t' z - B k s' z)) ∂μ
        = (∫ z, f z * g z * ((B j s' z - B j s z) * (B k t' z - B k s' z)) ∂μ)
          + ∫ z, f z * g z * ((B j t z - B j s' z) * (B k t' z - B k s' z)) ∂μ := by
      have hfgm : Measurable (fun z ↦ f z * g z) := hfg.mono (ℱ.le s') le_rfl
      rw [← integral_add (hB.integrable_bdd_mul_increments hfgm hfgb j k s s' s' t')
        (hB.integrable_bdd_mul_increments hfgm hfgb j k s' t s' t')]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hcoe : ((min t t' : ℝ≥0) : ℝ) = min (t : ℝ) t' := NNReal.coe_min t t'
    rw [hsum, hT1, hT2, zero_add, hcoe]
    split_ifs
    · congr 1
      have h1 : (s' : ℝ) ≤ min (t : ℝ) t' :=
        le_min (by exact_mod_cast hts.le) (by exact_mod_cast hst')
      rw [max_eq_right (by linarith)]
    · rw [mul_zero]

/-- **The rectangle pairing** on one filtration carrying several sources. For `f` known at `s`
and `g` known at `s'`, both bounded, the pairing of `f` times an increment of source `j` over
`(s,t]` with `g` times an increment of source `k` over `(s',t']` has mean `E[fg]` times the
length of the overlap for one source, and `0` for two different sources. -/
theorem rect_pairing [DecidableEq J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j k : J)
    {f g : Ω → ℝ} {s t s' t' : ℝ≥0} (hf : Measurable[ℱ s] f) (hg : Measurable[ℱ s'] g)
    {Cf Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (hst : s ≤ t) (hst' : s' ≤ t') :
    ∫ z, (f z * (B j t z - B j s z)) * (g z * (B k t' z - B k s' z)) ∂μ
      = if j = k then (∫ z, f z * g z ∂μ) * max 0 ((min (t : ℝ) t') - max (s : ℝ) s') else 0 := by
  rcases le_total s s' with h | h
  · exact hB.rect_pairing_aux j k hf hg hfb hgb hst' h
  · rw [show (∫ z, (f z * (B j t z - B j s z)) * (g z * (B k t' z - B k s' z)) ∂μ)
        = ∫ z, (g z * (B k t' z - B k s' z)) * (f z * (B j t z - B j s z)) ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring),
      hB.rect_pairing_aux k j hg hf hgb hfb hst h]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [min_comm (t' : ℝ) t, max_comm (s' : ℝ) s]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    · simp only [hjk, Ne.symm hjk, ↓reduceIte]

end BrownianFiltration
end
end MindFormal
