import MindFormal.Tools.ItoBounds
import MindFormal.Tools.ItoStopping
import MindFormal.Tools.ReflectedPaths
set_option linter.style.header false

/-!
The reflected equation with coefficients that depend on the state, on one filtration carrying
several Brownian sources. The state lives in `I → ℝ` and is reflected by a reflection of paths
`reflect` (`PathReflection`: the floor `0` at marked coordinates, or declared floors and caps), of
Lipschitz constant `lip`. The drift and the amplitude are predictable in `(s, ω)` at each state
and Lipschitz in the state with one constant `L`, bounded by `K` at the zero
state. The equation is solved by a Picard map on the predictable `L²` space of states on `[0,T]`:
a state `X` gives the free path `x₀ + ∫₀ᵗ b(s, X_s) ds + Σₖ ∫₀ᵗ σₖ(s, X_s) dBᵏ` (the drift
integral pathwise, the amplitude integral the continuous version of `ItoFiltration`), and the map
sends `X` to the class of the reflection of that path, which is continuous, adapted and
predictable when every null set is known at time `0`. Its fixed point is the solution: on a short
horizon the map contracts.

The estimates are cut at each time `s`: the squared running maximum of the free path's difference
has mean at most `2 L² (s + 4 |I| |J|)` times the cut squared distance of the states, by the
Cauchy–Schwarz inequality on the drift and Doob's `L²` inequality and the stopped isometry on each
coordinate's integral; the reflection multiplies it by at most `lip²`.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-! ### Cut integrals over the integrand space as iterated integrals -/

/-- Cutting the integrand measure at `s`: Lebesgue measure on `(0, s ∧ T]` times `μ`. -/
theorem predMeasure_restrict_cutSet [SFinite μ] (T s : ℝ≥0) :
    (predMeasure ℱ μ T).restrict (cutSet s)
      = ((timeMeasure.restrict (Set.Ioc 0 (min s T))).prod μ).trim ℱ.predictable_le_prod := by
  rw [predMeasure, restrict_trim ℱ.predictable_le_prod _ (measurableSet_cutSet ℱ s), cutSet,
    ← Measure.restrict_prod_eq_prod_univ, MathFin.ItoIntegralCLM.timeMeasure_T,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, min_comm]

/-- **A cut integral of a predictable function is an iterated integral**, the time inside. -/
theorem lintegral_cutSet [SFinite μ] {T : ℝ≥0} {g : ℝ≥0 × Ω → ℝ≥0∞}
    (hg : Measurable[ℱ.predictable] g) (s : ℝ≥0) :
    ∫⁻ z in cutSet s, g z ∂(predMeasure ℱ μ T)
      = ∫⁻ ω, ∫⁻ u in Set.Ioc 0 (min s T), g (u, ω) ∂timeMeasure ∂μ := by
  rw [predMeasure_restrict_cutSet, lintegral_trim _ hg,
    lintegral_prod_symm _ (hg.mono ℱ.predictable_le_prod le_rfl).aemeasurable]

/-- A cut integral of a predictable function is an iterated integral, the time outside. -/
theorem lintegral_cutSet' [SFinite μ] {T : ℝ≥0} {g : ℝ≥0 × Ω → ℝ≥0∞}
    (hg : Measurable[ℱ.predictable] g) (s : ℝ≥0) :
    ∫⁻ z in cutSet s, g z ∂(predMeasure ℱ μ T)
      = ∫⁻ u in Set.Ioc 0 (min s T), ∫⁻ ω, g (u, ω) ∂μ ∂timeMeasure := by
  rw [predMeasure_restrict_cutSet, lintegral_trim _ hg,
    lintegral_prod _ (hg.mono ℱ.predictable_le_prod le_rfl).aemeasurable]

/-- The cut at `s` and at `s ∧ T` integrate alike: the integrand measure lives on `(0,T]`. -/
theorem setLIntegral_cutSet_min [SFinite μ] {T : ℝ≥0} (g : ℝ≥0 × Ω → ℝ≥0∞) (s : ℝ≥0) :
    ∫⁻ z in cutSet (min s T), g z ∂(predMeasure ℱ μ T)
      = ∫⁻ z in cutSet s, g z ∂(predMeasure ℱ μ T) := by
  rw [predMeasure_restrict_cutSet, predMeasure_restrict_cutSet, min_assoc, min_self]

/-- A cut squared `L²` norm as a cut integral. -/
theorem ofReal_norm_cut_sq [IsFiniteMeasure μ] (T s : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ENNReal.ofReal (‖cut μ T s f‖ ^ 2) = ∫⁻ z in cutSet s, ‖f z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [norm_cut_sq, ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_sq.integrableOn) (ae_of_all _ fun z ↦ sq_nonneg _)]
  refine lintegral_congr fun z ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- For a vector, the squared size is at most the sum of the coordinates' squared sizes. -/
theorem enorm_sq_le_sum [Fintype I] (v : I → ℝ) : ‖v‖ₑ ^ 2 ≤ ∑ i, ‖v i‖ₑ ^ 2 := by
  have hle : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  have hsq : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
    calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ i, v i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ∑ i, v i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (∑ i, v i ^ 2) := ENNReal.ofReal_le_ofReal hsq
    _ = ∑ i, ‖v i‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `(a + b)² ≤ 2 (a² + b²)` in `ℝ≥0∞`. -/
theorem add_sq_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- **Cauchy–Schwarz on a set**: `(∫⁻_A f)² ≤ ν(A) ∫⁻_A f²`. -/
theorem lintegral_sq_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) : (∫⁻ x, f x ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ x, f x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2) Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∫⁻ a, (f * fun _ ↦ (1 : ℝ≥0∞) : α → ℝ≥0∞) a ∂ν = ∫⁻ a, f a ∂ν :=
    lintegral_congr fun a ↦ by simp
  have e2 : ∫⁻ _a, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ν = ν Set.univ := by simp
  have e3 : ∫⁻ a, f a ^ (2 : ℝ) ∂ν = ∫⁻ a, f a ^ 2 ∂ν :=
    lintegral_congr fun a ↦ ENNReal.rpow_two (f a)
  rw [e1, e2, e3] at h
  calc (∫⁻ x, f x ∂ν) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν Set.univ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = ν Set.univ * ∫⁻ x, f x ^ 2 ∂ν := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
        ring


/-- `(⨆ r ≤ s, a r)² = ⨆ r ≤ s, (a r)²` in `ℝ≥0∞`. -/
theorem sq_iSup₂ {ι : Type*} (p : ι → Prop) (a : ι → ℝ≥0∞) :
    (⨆ r, ⨆ (_ : p r), a r) ^ 2 = ⨆ r, ⨆ (_ : p r), a r ^ 2 := by
  have hm : Monotone fun x : ℝ≥0∞ ↦ x ^ 2 := fun x y h ↦ pow_le_pow_left₀ zero_le h 2
  have hc : ∀ x : ℝ≥0∞, ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ 2) x :=
    fun x ↦ (ENNReal.continuous_pow 2).continuousAt
  rw [Monotone.map_iSup_of_continuousAt (hc _) hm (by simp)]
  congr 1
  funext r
  exact Monotone.map_iSup_of_continuousAt (hc _) hm (by simp)

/-- The running maximum of a process with almost surely continuous paths is almost everywhere
measurable: almost surely it is the maximum over the rational grid. -/
theorem aemeasurable_iSup_le {E : Type*} [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E}
    (hX : ∀ t, Measurable fun ω ↦ ‖X t ω‖ₑ) (hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) (s : ℝ≥0) :
    AEMeasurable (fun ω ↦ ⨆ r ≤ s, ‖X r ω‖ₑ) μ := by
  refine (Measurable.iSup fun q : ℚ ↦ hX (rationalGridTime s q)).aemeasurable.congr ?_
  filter_upwards [hc] with ω hω
  refine le_antisymm (iSup_le fun q ↦ le_iSup₂_of_le (rationalGridTime s q) (min_le_right _ _)
    le_rfl) (iSup₂_le fun r hr ↦ ?_)
  have h := enorm_le_iSup_grid (f := fun t ↦ ‖X t ω‖) (continuous_norm.comp hω) hr
  simpa only [enorm_norm] using h

/-! ### Coefficients and integrands -/

/-- **Coefficients** of a reflected equation on the states `I → ℝ`, driven by the sources `J`: a
drift and an amplitude, predictable in `(s, ω)` at each state, Lipschitz in the state with one
constant `L` uniformly in `(s, ω)`, and bounded by `K` at the zero state. -/
structure LipschitzCoeff (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I] [Fintype J] where
  /-- The drift `b(s, ω, x)`. -/
  drift : ℝ≥0 × Ω → (I → ℝ) → I → ℝ
  /-- The amplitude `σ(s, ω, x)`, coordinate `i` against source `k`. -/
  amp : ℝ≥0 × Ω → (I → ℝ) → I → J → ℝ
  drift_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ drift z x
  amp_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ amp z x
  /-- The Lipschitz constant. -/
  L : ℝ≥0
  drift_lip : ∀ z, LipschitzWith L (drift z)
  amp_lip : ∀ z, LipschitzWith L (amp z)
  /-- The bound at the zero state. -/
  K : ℝ
  drift_zero : ∀ z, ‖drift z 0‖ ≤ K
  amp_zero : ∀ z, ‖amp z 0‖ ≤ K

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J)

theorem drift_le (z : ℝ≥0 × Ω) (x : I → ℝ) : ‖c.drift z x‖ ≤ c.K + c.L * ‖x‖ := by
  have h := (c.drift_lip z).dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  linarith [norm_sub_norm_le (c.drift z x) (c.drift z 0), c.drift_zero z]

theorem amp_le (z : ℝ≥0 × Ω) (x : I → ℝ) (i : I) (k : J) : |c.amp z x i k| ≤ c.K + c.L * ‖x‖ := by
  have h := (c.amp_lip z).dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  have h1 : |c.amp z x i k| ≤ ‖c.amp z x‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (c.amp z x i) k).trans (norm_le_pi_norm (c.amp z x) i)
  linarith [norm_sub_norm_le (c.amp z x) (c.amp z 0), c.amp_zero z]

/-- The drift differs at two states by at most `L` times their distance. -/
theorem enorm_drift_sub_le (z : ℝ≥0 × Ω) (x y : I → ℝ) :
    ‖c.drift z x - c.drift z y‖ₑ ≤ c.L * ‖x - y‖ₑ := by
  simpa [edist_eq_enorm_sub] using (c.drift_lip z).edist_le_mul x y

/-- Each coordinate of the amplitude differs at two states by at most `L` times their distance. -/
theorem enorm_amp_sub_le (z : ℝ≥0 × Ω) (x y : I → ℝ) (i : I) (k : J) :
    ‖c.amp z x i k - c.amp z y i k‖ₑ ≤ c.L * ‖x - y‖ₑ := by
  have h := (c.amp_lip z).edist_le_mul x y
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub] at h
  refine le_trans ?_ h
  have h1 : ‖c.amp z x i k - c.amp z y i k‖ ≤ ‖c.amp z x - c.amp z y‖ :=
    (norm_le_pi_norm (c.amp z x i - c.amp z y i) k).trans
      (norm_le_pi_norm (c.amp z x - c.amp z y) i)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h1

variable {T : ℝ≥0}

/-- The drift at a predictable state is predictable. -/
theorem stronglyMeasurable_drift {X : ℝ≥0 × Ω → I → ℝ} (hX : Measurable[ℱ.predictable] X) :
    StronglyMeasurable[ℱ.predictable] fun z ↦ c.drift z (X z) :=
  stronglyMeasurable_coeff_comp c.drift_meas (fun z ↦ (c.drift_lip z).continuous) hX

/-- The amplitude at a predictable state is predictable. -/
theorem stronglyMeasurable_amp {X : ℝ≥0 × Ω → I → ℝ} (hX : Measurable[ℱ.predictable] X)
    (i : I) (k : J) : StronglyMeasurable[ℱ.predictable] fun z ↦ c.amp z (X z) i k := by
  have h := stronglyMeasurable_coeff_comp c.amp_meas (fun z ↦ (c.amp_lip z).continuous) hX
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (continuous_apply k |>.comp (continuous_apply i)).comp_stronglyMeasurable h

/-- The drift at a state in the integrand space is in it. -/
theorem memLp_drift [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z ↦ c.drift z (X z)) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ c.K + c.L * ‖X z‖)
    ((memLp_const c.K).add ((Lp.memLp X).norm.const_mul (c.L : ℝ)))
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (c.drift_le z (X z)).trans (le_abs_self _)

/-- Each coordinate of the amplitude at a state in the integrand space is in it. -/
theorem memLp_amp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    MemLp (fun z ↦ c.amp z (X z) i k) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ c.K + c.L * ‖X z‖)
    ((memLp_const c.K).add ((Lp.memLp X).norm.const_mul (c.L : ℝ)))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (c.amp_le z (X z) i k).trans (le_abs_self _)

/-- Coordinate `(i, k)` of the amplitude at a state, in the integrand space. -/
def ampLp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  (c.memLp_amp X i k).toLp _

theorem coeFn_ampLp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    ⇑(c.ampLp X i k) =ᵐ[predMeasure ℱ μ T] fun z ↦ c.amp z (X z) i k :=
  (c.memLp_amp X i k).coeFn_toLp

end LipschitzCoeff

/-! ### The two size bounds: the drift integral and the integral against the sources -/

/-- **The size of a drift path**: the mean squared running maximum up to `s` of the drift path of a
predictable rate is at most `|(0, s ∧ T]|` times the cut squared size of the rate. -/
theorem lintegral_iSup_driftPath_sq [SFinite μ] [Fintype I] {T : ℝ≥0} {β : ℝ≥0 × Ω → I → ℝ}
    (hβ : Measurable[ℱ.predictable] β) (s : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ s, ‖driftPath β T r ω‖ₑ) ^ 2 ∂μ
      ≤ timeMeasure (Set.Ioc 0 (min s T))
        * ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have hβ' : Measurable β := hβ.mono ℱ.predictable_le_prod le_rfl
  have hg : Measurable[ℱ.predictable] fun z ↦ ‖β z‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hβ.enorm.pow_const 2
  rw [lintegral_cutSet hg s, ← lintegral_const_mul' _ _
    (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ω ↦ ?_
  have hsup : (⨆ r ≤ s, ‖driftPath β T r ω‖ₑ)
      ≤ ∫⁻ u in Set.Ioc 0 (min s T), ‖β (u, ω)‖ₑ ∂timeMeasure :=
    iSup₂_le fun r hr ↦ (enorm_driftPath_le β T r ω).trans (lintegral_mono_set
      (Set.Ioc_subset_Ioc_right (min_le_min_right T hr)))
  refine (pow_le_pow_left₀ zero_le hsup 2).trans ?_
  have h := lintegral_sq_le (timeMeasure.restrict (Set.Ioc 0 (min s T)))
    (f := fun u ↦ ‖β (u, ω)‖ₑ) (hβ'.comp measurable_prodMk_right).enorm.aemeasurable
  rwa [Measure.restrict_apply_univ] at h

/-- **The size of the integral against the sources**: for integrands `f i k`, the mean squared
running maximum up to `s` of the vector `(Σₖ ∫₀ᵗ f i k dBᵏ)ᵢ` is at most `4` times the sum of the
integrands' cut squared sizes. -/
theorem lintegral_iSup_itoVec_sq [Fintype I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T))
    (s : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ s, ‖fun i ↦ itoVecCont B T (f i) r ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ∑ i, ∑ k, ∫⁻ z in cutSet s, ‖f i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  classical
  have hcont : ∀ i, ∀ᵐ ω ∂μ, Continuous fun t ↦ itoVecCont B T (f i) t ω :=
    fun i ↦ (itoVecCont_spec hB T (f i)).1
  have hmeas : ∀ i t, Measurable fun ω ↦ ‖itoVecCont B T (f i) t ω‖ₑ := fun i t ↦
    (((itoVecCont_spec hB T (f i)).2.2.1 t).mono (ℱ.le t)).measurable.enorm
  -- the vector's running maximum, squared, is at most the sum of the coordinates'
  have hpt : ∀ ω, (⨆ r ≤ s, ‖fun i ↦ itoVecCont B T (f i) r ω‖ₑ) ^ 2
      ≤ ∑ i, (⨆ r ≤ s, ‖itoVecCont B T (f i) r ω‖ₑ) ^ 2 := by
    intro ω
    rw [sq_iSup₂]
    refine iSup₂_le fun r hr ↦ (enorm_sq_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact pow_le_pow_left₀ zero_le
      (le_iSup₂_of_le (f := fun r (_ : r ≤ s) ↦ ‖itoVecCont B T (f i) r ω‖ₑ) r hr le_rfl) 2
  -- each coordinate: Doob, then the stopped isometry
  have hcoord : ∀ i, ∫⁻ ω, (⨆ r ≤ s, ‖itoVecCont B T (f i) r ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ∑ k, ∫⁻ z in cutSet s, ‖f i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
    intro i
    have hL : itoVecCont B T (f i) s =ᵐ[μ] ⇑(∑ k, itoAt hB k T (min s T) (f i k)) :=
      ((itoVecCont_spec hB T (f i)).2.2.2 s).trans (Lp.coeFn_fun_finsetSum _ _).symm
    have hL2 : MemLp (itoVecCont B T (f i) s) 2 μ := (Lp.memLp _).ae_eq hL.symm
    refine (martingale_sup_sq (itoVecCont_martingale hB T (f i)) (hcont i) s).trans ?_
    gcongr
    rw [lintegral_enorm_sq hL2]
    have hnorm : ∫ ω, itoVecCont B T (f i) s ω ^ 2 ∂μ
        = ‖∑ k, itoAt hB k T (min s T) (f i k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hL] with ω hω
      rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hnorm, itoVecAt_norm_sq, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ofReal_norm_cut_sq, setLIntegral_cutSet_min]
  calc ∫⁻ ω, (⨆ r ≤ s, ‖fun i ↦ itoVecCont B T (f i) r ω‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ ω, ∑ i, (⨆ r ≤ s, ‖itoVecCont B T (f i) r ω‖ₑ) ^ 2 ∂μ := lintegral_mono hpt
    _ = ∑ i, ∫⁻ ω, (⨆ r ≤ s, ‖itoVecCont B T (f i) r ω‖ₑ) ^ 2 ∂μ :=
        lintegral_finsetSum' _ fun i _ ↦
          (aemeasurable_iSup_le (hmeas i) (hcont i) s).pow_const 2
    _ ≤ ∑ i, 4 * ∑ k, ∫⁻ z in cutSet s, ‖f i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 4 * ∑ i, ∑ k, ∫⁻ z in cutSet s, ‖f i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
        rw [Finset.mul_sum]


/-! ### Linearity of the continuous version -/

/-- The continuous version is linear, almost surely at all times. -/
theorem itoCont_sub [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, itoCont B j T f t ω - itoCont B j T g t ω = itoCont B j T (f - g) t ω := by
  refine ae_forall_eq_of_continuous (X := fun t ω ↦ itoCont B j T f t ω - itoCont B j T g t ω) ?_
    (itoCont_continuous hB j T (f - g)) fun t ↦ ?_
  · filter_upwards [itoCont_continuous hB j T f, itoCont_continuous hB j T g] with ω h1 h2
    exact h1.sub h2
  · filter_upwards [itoCont_version hB j T f t, itoCont_version hB j T g t,
      itoCont_version hB j T (f - g) t,
      Lp.coeFn_sub (itoAt hB j T (min t T) f) (itoAt hB j T (min t T) g)] with ω h1 h2 h3 h4
    rw [h1, h2, h3, map_sub, h4, Pi.sub_apply]

/-- The continuous version of the vector integral is linear, almost surely at all times. -/
theorem itoVecCont_sub [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T f t ω - itoVecCont B T g t ω = itoVecCont B T (f - g) t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦ itoCont_sub hB k T (f k) (g k)] with ω hω t
  simp only [itoVecCont, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- A predictable integrable function of `(s, ω)` is, for almost every `ω`, integrable in `s` over
`(0,T]`. -/
theorem ae_integrableOn_section [SFinite μ] {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {f : ℝ≥0 × Ω → E} (hf : Integrable f (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ f (s, ω)) (Set.Ioc 0 T) timeMeasure :=
  (integrable_of_integrable_trim ℱ.predictable_le_prod hf).prod_left_ae


/-! ### Helpers on sizes -/

/-- A continuous path's running maximum up to a time is finite. -/
theorem iSup_enorm_lt_top {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0 → E} (hp : Continuous p)
    (t : ℝ≥0) : ⨆ s ≤ t, ‖p s‖ₑ < ∞ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hp.continuousOn
  refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC s ⟨zero_le, hs⟩)

/-- The reflection multiplies the running maximum of the difference of two continuous inputs by
at most its constant. -/
theorem enorm_reflectPath_sub_le [Fintype I] (reflect : PathReflection I) (T : ℝ≥0)
    {p q : ℝ≥0 → I → ℝ} (hp : Continuous p) (hq : Continuous q) (t : ℝ≥0) :
    ‖reflectPath reflect T p t - reflectPath reflect T q t‖ₑ
      ≤ reflect.lip * ⨆ s ≤ t, ‖p s - q s‖ₑ := by
  set S := ⨆ s ≤ t, ‖p s - q s‖ₑ
  have hS : S ≠ ∞ := (iSup_enorm_lt_top (hp.sub hq) t).ne
  have hle : ∀ s ≤ t, ‖p s - q s‖ ≤ S.toReal := fun s hs ↦ by
    rw [← ENNReal.ofReal_le_iff_le_toReal hS, ofReal_norm]
    exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖p s - q s‖ₑ) s hs
  have h := reflectPath_error reflect T hp hq t ENNReal.toReal_nonneg hle
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖reflectPath reflect T p t - reflectPath reflect T q t‖
      ≤ ENNReal.ofReal (reflect.lip * S.toReal) := ENNReal.ofReal_le_ofReal h
    _ = reflect.lip * S := by
      rw [ENNReal.ofReal_mul reflect.lip.coe_nonneg, ENNReal.ofReal_toReal hS,
        ENNReal.ofReal_coe_nnreal]

/-- The reflection of a continuous input is at most its constant times its running maximum. -/
theorem enorm_reflectPath_le [Fintype I] (reflect : PathReflection I) (T : ℝ≥0)
    {p : ℝ≥0 → I → ℝ} (hp : Continuous p) (t : ℝ≥0) :
    ‖reflectPath reflect T p t‖ₑ ≤ reflect.lip * ⨆ s ≤ t, ‖p s‖ₑ := by
  have h0 : reflectPath reflect T (0 : ℝ≥0 → I → ℝ) t = 0 := by
    have := reflectPath_norm_le reflect T (continuous_zero : Continuous (0 : ℝ≥0 → I → ℝ)) t
      le_rfl (fun s _ ↦ by simp)
    simpa using this
  have h := enorm_reflectPath_sub_le reflect T hp
    (continuous_zero : Continuous (0 : ℝ≥0 → I → ℝ)) t
  simpa [h0] using h

/-- The squared `L²` size as an integral. -/
theorem eLpNorm_two_sq {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] {ν : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A function whose squared size has finite integral is in `L²`. -/
theorem memLp_two_of_lintegral {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E]
    {ν : Measure α} {f : α → E} (hf : AEStronglyMeasurable f ν)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ∞) : MemLp f 2 ν := by
  have h' : eLpNorm f 2 ν < ∞ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf]
    simpa [ENNReal.rpow_two] using h
  exact h'

/-- The integrand measure lives on `(0,T] × Ω`. -/
theorem lintegral_predMeasure_cutSet [SFinite μ] {T : ℝ≥0} (g : ℝ≥0 × Ω → ℝ≥0∞) :
    ∫⁻ z, g z ∂(predMeasure ℱ μ T) = ∫⁻ z in cutSet T, g z ∂(predMeasure ℱ μ T) := by
  rw [predMeasure_restrict_cutSet, min_self]
  rfl

/-- Two predictable functions that agree at all times on almost every path agree almost everywhere
for the integrand measure. -/
theorem ae_predMeasure_of_ae [SFinite μ] {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] {T : ℝ≥0} {g h : ℝ≥0 × Ω → E}
    (hg : StronglyMeasurable[ℱ.predictable] g) (hh : StronglyMeasurable[ℱ.predictable] h)
    (hgh : ∀ᵐ ω ∂μ, ∀ u, g (u, ω) = h (u, ω)) : g =ᵐ[predMeasure ℱ μ T] h := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hN : MeasurableSet {z | g z = h z} := hg.measurableSet_eq_fun hh
  rw [Filter.EventuallyEq, ae_iff]
  change predMeasure ℱ μ T {z | g z = h z}ᶜ = 0
  rw [predMeasure, trim_measurableSet_eq ℱ.predictable_le_prod hN.compl,
    Measure.prod_apply_symm (ℱ.predictable_le_prod _ hN.compl)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hgh] with ω hω
  simp [hω]


/-- The length of `(0, b]`. -/
theorem timeMeasure_Ioc_zero (b : ℝ≥0) : timeMeasure (Set.Ioc 0 b) = b := by
  rw [timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- A function in `L²` has a finite squared-size integral. -/
theorem lintegral_sq_lt_top {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E]
    {ν : Measure α} {f : α → E} (hf : MemLp f 2 ν) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ∞ := by
  rw [← eLpNorm_two_sq hf.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hf

/-- The squared distance of two states is their cut squared distance at `T`. -/
theorem edist_sq_eq_cut [SFinite μ] {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (X Y : Lp E 2 (predMeasure ℱ μ T)) :
    edist X Y ^ 2 = ∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [Lp.edist_def, eLpNorm_two_sq ((Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable Y)),
    lintegral_predMeasure_cutSet]
  rfl

/-- The vector of integrals against the sources is adapted. -/
theorem stronglyAdapted_itoVec [Finite I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    StronglyAdapted ℱ fun t ω i ↦ itoVecCont B T (f i) t ω := by
  intro t
  have hm : ∀ i, StronglyMeasurable[ℱ t] fun ω ↦ itoVecCont B T (f i) t ω :=
    fun i ↦ (itoVecCont_spec hB T (f i)).2.2.1 t
  let : MeasurableSpace Ω := ℱ t
  exact (measurable_pi_iff.mpr fun i ↦ (hm i).measurable).stronglyMeasurable

/-- The vector of integrals against the sources has continuous paths, almost surely. -/
theorem continuous_itoVec [Countable I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ fun i ↦ itoVecCont B T (f i) t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (itoVecCont_spec hB T (f i)).1] with ω h
  exact continuous_pi h

/-! ### The free path, the reflected path at a state, and the Picard map -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0}

/-- **The free path at a state** `X` of the integrand space: the start, plus the drift integral of
`b(s, X_s)`, plus for each coordinate `i` the integral `Σₖ ∫₀ᵗ σᵢₖ(s, X_s) dBᵏ`, on `[0,T]`. -/
def freePath [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  x₀ ω + driftPath (fun z ↦ c.drift z (X z)) T t ω + fun i ↦ itoVecCont B T (c.ampLp X i) t ω

/-- **The reflected path at a state**: the reflection of the free path. -/
def solPath [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (reflect : PathReflection I) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  reflectPath reflect T (fun s ↦ c.freePath B x₀ X s ω) t

variable [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)
  {x₀ : Ω → I → ℝ}

include hB in
/-- The free path is adapted, for a start known at time `0`. -/
theorem stronglyAdapted_freePath (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) : StronglyAdapted ℱ (c.freePath B x₀ X) := by
  intro t
  have h1 : StronglyMeasurable[ℱ t] x₀ := hx₀.mono (ℱ.mono zero_le)
  have h2 := stronglyAdapted_driftPath
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable) T t
  have hm : ∀ i, StronglyMeasurable[ℱ t] fun ω ↦ itoVecCont B T (c.ampLp X i) t ω :=
    fun i ↦ (itoVecCont_spec hB T (c.ampLp X i)).2.2.1 t
  have h3 : StronglyMeasurable[ℱ t] fun ω i ↦ itoVecCont B T (c.ampLp X i) t ω := by
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr fun i ↦ (hm i).measurable).stronglyMeasurable
  exact (h1.add h2).add h3

include hB in
/-- The free path is continuous, almost surely. -/
theorem continuous_freePath (x₀ : Ω → I → ℝ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ c.freePath B x₀ X t ω := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_all_iff.mpr fun i ↦ (itoVecCont_spec hB T (c.ampLp X i)).1] with ω h1 h2
  exact (continuous_const.add (continuous_driftPath T h1)).add (continuous_pi h2)

include hB in
/-- **The reflected path at a state is adapted**, when every null set is known at time `0`. -/
theorem stronglyAdapted_solPath (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyAdapted ℱ (c.solPath B reflect x₀ X) :=
  stronglyAdapted_reflectPath hnull reflect T (c.stronglyAdapted_freePath hB hx₀ X)
    (c.continuous_freePath hB x₀ X)

omit [IsProbabilityMeasure μ] in
/-- The reflected path at a state is continuous on every path. -/
theorem continuous_solPath [IsFiniteMeasure μ] (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (ω : Ω) :
    Continuous fun t ↦ c.solPath B reflect x₀ X t ω :=
  continuous_reflectPath reflect T _

include hB in
/-- **The reflected path at a state is predictable.** -/
theorem stronglyMeasurable_solPath (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ c.solPath B reflect x₀ X z.1 z.2 :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (c.stronglyAdapted_solPath hB reflect hnull hx₀ X)
    fun ω _ ↦ (c.continuous_solPath reflect x₀ X ω).continuousWithinAt

end LipschitzCoeff


/-! ### The size of the free path and the Picard map -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0}
  [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)
  {x₀ : Ω → I → ℝ}

include hB in
/-- **The size of the free path**: the mean squared running maximum up to `s` is at most three
times the start's mean square, plus `|(0, s ∧ T]|` times the drift's cut squared size, plus four
times the amplitude's. -/
theorem lintegral_iSup_freePath_sq (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 ∂μ
      ≤ 3 * (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
        + timeMeasure (Set.Ioc 0 (min s T))
          * ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑ k, ∫⁻ z in cutSet s, ‖c.ampLp X i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
  set D := driftPath (fun z ↦ c.drift z (X z)) T
  set M : ℝ≥0 → Ω → I → ℝ := fun t ω i ↦ itoVecCont B T (c.ampLp X i) t ω
  have hx₀m : Measurable x₀ := (hx₀.mono (ℱ.le 0)).measurable
  have hDad := stronglyAdapted_driftPath
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable) T
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦ ((hDad t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two)] with ω h
    exact continuous_driftPath T h
  have hMm : ∀ t, Measurable fun ω ↦ ‖M t ω‖ₑ := fun t ↦
    ((stronglyAdapted_itoVec hB (c.ampLp X) t).mono (ℱ.le t)).measurable.enorm
  have hpt : ∀ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2
      ≤ 3 * (‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) := by
    intro ω
    refine le_trans (pow_le_pow_left₀ zero_le (iSup₂_le fun r hr ↦ ?_) 2) (add_three_sq_le _ _ _)
    change ‖x₀ ω + D r ω + M r ω‖ₑ ≤ _
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · exact le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖D r ω‖ₑ) r hr
    · exact le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖M r ω‖ₑ) r hr
  have ha : AEMeasurable (fun ω ↦ ‖x₀ ω‖ₑ ^ 2) μ := (hx₀m.enorm.pow_const 2).aemeasurable
  have hb : AEMeasurable (fun ω ↦ (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hDm hDc s).pow_const 2
  calc ∫⁻ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ ω, 3 * (‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) ∂μ :=
        lintegral_mono hpt
    _ = 3 * (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 ∂μ
          + ∫⁻ ω, (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
        have hab : AEMeasurable (fun ω ↦ ‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ := ha.add hb
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hab,
          lintegral_add_left' ha]
    _ ≤ _ := by
        gcongr
        · exact lintegral_iSup_driftPath_sq
            (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).measurable s
        · exact lintegral_iSup_itoVec_sq hB (c.ampLp X) s

include hB in
/-- The free path's mean squared running maximum is finite, for a start in `L²`. -/
theorem lintegral_iSup_freePath_sq_lt_top (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀2 : MemLp x₀ 2 μ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 ∂μ < ∞ := by
  refine (c.lintegral_iSup_freePath_sq hB hx₀ X s).trans_lt ?_
  have h1 := lintegral_sq_lt_top hx₀2
  have h2 : ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T) < ∞ :=
    (setLIntegral_le_lintegral _ _).trans_lt (lintegral_sq_lt_top (c.memLp_drift X))
  have h3 : ∀ i k, ∫⁻ z in cutSet s, ‖c.ampLp X i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) < ∞ :=
    fun i k ↦ (setLIntegral_le_lintegral _ _).trans_lt (lintegral_sq_lt_top (Lp.memLp _))
  have h4 : timeMeasure (Set.Ioc 0 (min s T)) < ∞ := by
    rw [timeMeasure_Ioc_zero]; exact ENNReal.coe_lt_top
  refine ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨h1, ENNReal.mul_lt_top h4 h2⟩, ENNReal.mul_lt_top (by norm_num) ?_⟩)
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun k _ ↦ h3 i k

include hB in
/-- **The reflected path at a state is in the integrand space**, for a start in `L²`. -/
theorem memLp_solPath (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z : ℝ≥0 × Ω ↦ c.solPath B reflect x₀ X z.1 z.2) 2 (predMeasure ℱ μ T) := by
  have hsm := c.stronglyMeasurable_solPath hB reflect hnull hx₀ X
  have hg : Measurable[ℱ.predictable]
      fun z : ℝ≥0 × Ω ↦ ‖c.solPath B reflect x₀ X z.1 z.2‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hsm.measurable.enorm.pow_const 2
  refine memLp_two_of_lintegral hsm.aestronglyMeasurable ?_
  rw [lintegral_predMeasure_cutSet, lintegral_cutSet' hg]
  have hbound : ∀ u, ∫⁻ ω, ‖c.solPath B reflect x₀ X u ω‖ₑ ^ 2 ∂μ
      ≤ (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω, (⨆ r ≤ T, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 ∂μ := by
    intro u
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [c.continuous_freePath hB x₀ X] with ω hω
    have h1 := enorm_reflectPath_le reflect T hω (min u T)
    rw [reflectPath_min] at h1
    calc ‖c.solPath B reflect x₀ X u ω‖ₑ ^ 2
        ≤ (reflect.lip * ⨆ r ≤ min u T, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le h1 2
      _ ≤ (reflect.lip * ⨆ r ≤ T, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_right (biSup_mono
            (f := fun r ↦ ‖c.freePath B x₀ X r ω‖ₑ)
            fun r (hr : r ≤ min u T) ↦ hr.trans (min_le_right u T)) (reflect.lip : ℝ≥0∞)) 2
      _ = (reflect.lip : ℝ≥0∞) ^ 2 * (⨆ r ≤ T, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 := by ring
  calc ∫⁻ u in Set.Ioc 0 (min T T), ∫⁻ ω, ‖c.solPath B reflect x₀ X u ω‖ₑ ^ 2 ∂μ ∂timeMeasure
      ≤ ∫⁻ _ in Set.Ioc 0 (min T T), (reflect.lip : ℝ≥0∞) ^ 2
          * ∫⁻ ω, (⨆ r ≤ T, ‖c.freePath B x₀ X r ω‖ₑ) ^ 2 ∂μ ∂timeMeasure := lintegral_mono hbound
    _ < ∞ := by
        rw [setLIntegral_const, timeMeasure_Ioc_zero]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
          (c.lintegral_iSup_freePath_sq_lt_top hB hx₀ hx₀2 X T)) ENNReal.coe_lt_top

/-- **The Picard map**: a state goes to the class of the reflected path at it. -/
def picard (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) : Lp (I → ℝ) 2 (predMeasure ℱ μ T) :=
  (c.memLp_solPath hB reflect hnull hx₀ hx₀2 X).toLp _

theorem coeFn_picard (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ⇑(c.picard hB reflect hnull hx₀ hx₀2 X) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ c.solPath B reflect x₀ X z.1 z.2 :=
  (c.memLp_solPath hB reflect hnull hx₀ hx₀2 X).coeFn_toLp

end LipschitzCoeff


/-! ### The estimate between two states -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0}
  [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)
  {x₀ : Ω → I → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The drift's cut squared difference at two states is at most `L²` times theirs. -/
theorem cut_drift_sub_le (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    ∫⁻ z in cutSet s, ‖c.drift z (X z) - c.drift z (Y z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ (c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (c.enorm_drift_sub_le z (X z) (Y z)) 2

/-- Each amplitude coordinate's cut squared difference at two states is at most `L²` times
theirs. -/
theorem cut_amp_sub_le (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) (i : I) (k : J) :
    ∫⁻ z in cutSet s, ‖(c.ampLp X - c.ampLp Y) i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ (c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_sub (c.ampLp X i k) (c.ampLp Y i k), c.coeFn_ampLp X i k,
    c.coeFn_ampLp Y i k] with z h1 h2 h3
  rw [Pi.sub_apply, Pi.sub_apply, h1, Pi.sub_apply, h2, h3, ← mul_pow]
  exact pow_le_pow_left₀ zero_le (c.enorm_amp_sub_le z (X z) (Y z) i k) 2

include hB in
/-- **The free paths at two states**: the mean squared running maximum up to `s` of their difference
is at most `2 L² (|(0, s ∧ T]| + 4 |I| |J|)` times the states' cut squared distance at `s`. -/
theorem lintegral_iSup_freePath_sub_sq (x₀ : Ω → I → ℝ) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (s : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 ∂μ
      ≤ 2 * (c.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min s T))
          + 4 * (Fintype.card I * Fintype.card J))
        * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  set β : ℝ≥0 × Ω → I → ℝ := fun z ↦ c.drift z (X z) - c.drift z (Y z)
  set f : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := c.ampLp X - c.ampLp Y
  set D := driftPath β T
  set M : ℝ≥0 → Ω → I → ℝ := fun t ω i ↦ itoVecCont B T (f i) t ω
  have hβ : StronglyMeasurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable)
  have hβi : Integrable β (predMeasure ℱ μ T) :=
    ((c.memLp_drift X).sub (c.memLp_drift Y)).integrable one_le_two
  -- the difference of the free paths, almost surely at all times
  have hdiff : ∀ᵐ ω ∂μ, ∀ r, c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω = D r ω + M r ω := by
    filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
      ae_integrableOn_section ((c.memLp_drift Y).integrable one_le_two),
      ae_all_iff.mpr fun i ↦ itoVecCont_sub hB T (c.ampLp X i) (c.ampLp Y i)] with ω hX hY hM r
    have hsub : Set.Ioc 0 (min r T) ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right (min_le_right r T)
    have hd : driftPath (fun z ↦ c.drift z (X z)) T r ω - driftPath (fun z ↦ c.drift z (Y z)) T r ω
        = D r ω := (integral_sub (hX.mono_set hsub) (hY.mono_set hsub)).symm
    funext i
    have hMi := hM i r
    simp only [freePath, Pi.add_apply, Pi.sub_apply] at hMi ⊢
    rw [← congrFun hd i, Pi.sub_apply, show M r ω i = itoVecCont B T (f i) r ω from rfl,
      show f i = c.ampLp X i - c.ampLp Y i from rfl, ← hMi]
    ring
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦
    ((stronglyAdapted_driftPath hβ T t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section hβi] with ω h
    exact continuous_driftPath T h
  have hpt : ∀ᵐ ω ∂μ, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2
      ≤ 2 * ((⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) := by
    filter_upwards [hdiff] with ω hω
    refine le_trans (pow_le_pow_left₀ zero_le (iSup₂_le fun r hr ↦ ?_) 2) (add_sq_le_two _ _)
    rw [hω r]
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖D r ω‖ₑ) r hr)
      (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖M r ω‖ₑ) r hr))
  have ha : AEMeasurable (fun ω ↦ (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hDm hDc s).pow_const 2
  have hcard : ∑ _i : I, ∑ _k : J, (c.L : ℝ≥0∞) ^ 2
      * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      = (Fintype.card I * Fintype.card J) * ((c.L : ℝ≥0∞) ^ 2
        * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc ∫⁻ ω, (⨆ r ≤ s, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ ω, 2 * ((⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) ∂μ :=
        lintegral_mono_ae hpt
    _ = 2 * (∫⁻ ω, (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 ∂μ + ∫⁻ ω, (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' ha]
    _ ≤ 2 * (timeMeasure (Set.Ioc 0 (min s T))
          * ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
          + 4 * ∑ i, ∑ k, ∫⁻ z in cutSet s, ‖f i k z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
        gcongr
        · exact lintegral_iSup_driftPath_sq hβ.measurable s
        · exact lintegral_iSup_itoVec_sq hB f s
    _ ≤ 2 * (timeMeasure (Set.Ioc 0 (min s T))
          * ((c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
          + 4 * ∑ _i : I, ∑ _k : J, (c.L : ℝ≥0∞) ^ 2
            * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
        gcongr with i _ k _
        · exact c.cut_drift_sub_le X Y s
        · exact c.cut_amp_sub_le X Y s i k
    _ = _ := by
        rw [hcard]
        ring

include hB in
/-- **The reflected paths at two states**: at each time `u`, their mean squared difference is at
most `2 lip² L² (T + 4 |I| |J|)` times the states' cut squared distance at `u`. -/
theorem lintegral_solPath_sub_sq (x₀ : Ω → I → ℝ) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (u : ℝ≥0) :
    ∫⁻ ω, ‖c.solPath B reflect x₀ X u ω - c.solPath B reflect x₀ Y u ω‖ₑ ^ 2 ∂μ
      ≤ 2 * (reflect.lip : ℝ≥0∞) ^ 2 * (c.L : ℝ≥0∞) ^ 2
        * (T + 4 * (Fintype.card I * Fintype.card J))
        * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have hpt : ∀ᵐ ω ∂μ, ‖c.solPath B reflect x₀ X u ω - c.solPath B reflect x₀ Y u ω‖ₑ ^ 2
      ≤ (reflect.lip : ℝ≥0∞) ^ 2
        * (⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 := by
    filter_upwards [c.continuous_freePath hB x₀ X, c.continuous_freePath hB x₀ Y] with ω hX hY
    calc ‖c.solPath B reflect x₀ X u ω - c.solPath B reflect x₀ Y u ω‖ₑ ^ 2
        ≤ (reflect.lip * ⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le (enorm_reflectPath_sub_le reflect T hX hY u) 2
      _ = _ := by ring
  have htm : timeMeasure (Set.Ioc 0 (min u T)) ≤ T := by
    rw [timeMeasure_Ioc_zero]; exact_mod_cast min_le_right u T
  calc ∫⁻ ω, ‖c.solPath B reflect x₀ X u ω - c.solPath B reflect x₀ Y u ω‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ ω, (reflect.lip : ℝ≥0∞) ^ 2
          * (⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 ∂μ :=
        lintegral_mono_ae hpt
    _ = (reflect.lip : ℝ≥0∞) ^ 2
          * ∫⁻ ω, (⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c.freePath B x₀ Y r ω‖ₑ) ^ 2 ∂μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min u T))
          + 4 * (Fintype.card I * Fintype.card J))
        * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
        gcongr
        exact c.lintegral_iSup_freePath_sub_sq hB x₀ X Y u
    _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c.L : ℝ≥0∞) ^ 2
        * (T + 4 * (Fintype.card I * Fintype.card J))
        * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
        gcongr
    _ = _ := by ring

include hB in
/-- **The Picard map's time-resolved estimate**: the cut squared distance at `t` of the images of
two states is at most `2 lip² L² (T + 4 |I| |J|)` times the integral over `(0, t ∧ T]` of the
states' cut squared distance. -/
theorem cut_picard_sub_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    ∫⁻ z in cutSet t, ‖c.picard hB reflect hnull hx₀ hx₀2 X z
        - c.picard hB reflect hnull hx₀ hx₀2 Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ 2 * (reflect.lip : ℝ≥0∞) ^ 2 * (c.L : ℝ≥0∞) ^ 2
        * (T + 4 * (Fintype.card I * Fintype.card J))
        * ∫⁻ u in Set.Ioc 0 (min t T),
          ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) ∂timeMeasure := by
  have hX := c.stronglyMeasurable_solPath hB reflect hnull hx₀ X
  have hY := c.stronglyMeasurable_solPath hB reflect hnull hx₀ Y
  have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦
      ‖c.solPath B reflect x₀ X z.1 z.2 - c.solPath B reflect x₀ Y z.1 z.2‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hX.sub hY).measurable.enorm.pow_const 2
  have hcongr : ∫⁻ z in cutSet t, ‖c.picard hB reflect hnull hx₀ hx₀2 X z
        - c.picard hB reflect hnull hx₀ hx₀2 Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      = ∫⁻ z in cutSet t, ‖c.solPath B reflect x₀ X z.1 z.2
        - c.solPath B reflect x₀ Y z.1 z.2‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [c.coeFn_picard hB reflect hnull hx₀ hx₀2 X,
      c.coeFn_picard hB reflect hnull hx₀ hx₀2 Y] with z h1 h2
    rw [h1, h2]
  rw [hcongr, lintegral_cutSet' hg, ← lintegral_const_mul' _ _ (by
    simp [ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  exact lintegral_mono fun u ↦ c.lintegral_solPath_sub_sq hB reflect x₀ X Y u

end LipschitzCoeff

/-! ### One step: the contraction on a short horizon and the solution -/

omit mΩ in
theorem cutSet_mono {u v : ℝ≥0} (h : u ≤ v) : cutSet (Ω := Ω) u ⊆ cutSet v :=
  Set.prod_mono (Set.Ioc_subset_Ioc_right h) le_rfl

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0}
  [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)
  {x₀ : Ω → I → ℝ}

/-- The constant of the time-resolved estimate, `2 lip² L² (T + 4 |I| |J|)`; `8 L² (T + 4 |I| |J|)`
for the zero-floor reflection. -/
def rate (c : LipschitzCoeff ℱ I J) (reflect : PathReflection I) (T : ℝ≥0) : ℝ≥0 :=
  2 * reflect.lip ^ 2 * c.L ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J))

theorem coe_rate : ((c.rate reflect T : ℝ≥0) : ℝ≥0∞)
    = 2 * (reflect.lip : ℝ≥0∞) ^ 2 * (c.L : ℝ≥0∞) ^ 2
      * (T + 4 * (Fintype.card I * Fintype.card J)) := by
  simp [rate]

include hB in
/-- **The squared distance of the images is at most `rate · T` times the squared distance.** -/
theorem edist_picard_sq_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    edist (c.picard hB reflect hnull hx₀ hx₀2 X) (c.picard hB reflect hnull hx₀ hx₀2 Y) ^ 2
      ≤ ((c.rate reflect T * T : ℝ≥0) : ℝ≥0∞) * edist X Y ^ 2 := by
  rw [edist_sq_eq_cut, edist_sq_eq_cut]
  have h0 := c.cut_picard_sub_le hB reflect hnull hx₀ hx₀2 X Y T
  rw [min_self, ← coe_rate] at h0
  have h1 : ∫⁻ u in Set.Ioc 0 T, ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ∂timeMeasure ≤ T * ∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
    calc ∫⁻ u in Set.Ioc 0 T, ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
          ∂timeMeasure
        ≤ ∫⁻ _ in Set.Ioc 0 T, ∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
          ∂timeMeasure :=
          setLIntegral_mono' measurableSet_Ioc fun u hu ↦ lintegral_mono_set (cutSet_mono hu.2)
      _ = T * ∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
          rw [setLIntegral_const, timeMeasure_Ioc_zero, mul_comm]
  calc _ ≤ ((c.rate reflect T : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc 0 T,
        ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) ∂timeMeasure := h0
    _ ≤ ((c.rate reflect T : ℝ≥0) : ℝ≥0∞) * (T * ∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) := by gcongr
    _ = _ := by push_cast; ring

/-- From squares to the quantities, in `ℝ≥0∞`. -/
theorem le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hab
  exact absurd h (not_le.mpr (ENNReal.pow_lt_pow_left two_ne_zero (not_le.mp hab)))

include hB in
/-- **The Picard map contracts on a short horizon**: when `rate · T < 1`, it is a contraction with
constant `√(rate · T)`. -/
theorem picard_contractingWith (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) (hT : c.rate reflect T * T < 1) :
    ContractingWith (NNReal.sqrt (c.rate reflect T * T))
      (c.picard (T := T) hB reflect hnull hx₀ hx₀2) := by
  refine ⟨by rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.mpr hT,
    fun X Y ↦ le_of_sq_le_sq ?_⟩
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  exact c.edist_picard_sq_le hB reflect hnull hx₀ hx₀2 X Y

/-- A process solves the reflected equation on `[0,T]`: its paths are continuous, it is adapted, it
is in the integrand space, and almost surely at all times it is the reflection of
`x₀ + ∫₀ᵗ b(s, Z_s) ds + Σₖ ∫₀ᵗ σₖ(s, Z_s) dBᵏ`, the integrands read at its own class. -/
def IsSolution (B : J → ℝ≥0 → Ω → ℝ) (reflect : PathReflection I) (x₀ : Ω → I → ℝ)
    (Z : ℝ≥0 → Ω → I → ℝ) : Prop :=
  (∀ ω, Continuous fun t ↦ Z t ω) ∧ StronglyAdapted ℱ Z ∧
    ∃ hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T),
      ∀ᵐ ω ∂μ, ∀ t, Z t ω = c.solPath B reflect x₀ (hZ.toLp _) t ω

include hB in
/-- The class of a solution is a fixed point of the Picard map. -/
theorem picard_class_of_isSolution (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {Z : ℝ≥0 → Ω → I → ℝ}
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZa : StronglyAdapted ℱ Z)
    (hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T))
    (heq : ∀ᵐ ω ∂μ, ∀ t, Z t ω = c.solPath B reflect x₀ (hZ.toLp _) t ω) :
    c.picard hB reflect hnull hx₀ hx₀2 (hZ.toLp _) = hZ.toLp _ := by
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hZa
      fun ω _ ↦ (hZc ω).continuousWithinAt
  refine Lp.ext ?_
  filter_upwards [c.coeFn_picard hB reflect hnull hx₀ hx₀2 (hZ.toLp _), hZ.coeFn_toLp,
    ae_predMeasure_of_ae (T := T) (c.stronglyMeasurable_solPath hB reflect hnull hx₀ (hZ.toLp _))
      hZp (by filter_upwards [heq] with ω hω u using (hω u).symm)] with z h1 h2 h3
  rw [h1, h2, h3]

include hB in
/-- **The reflected equation, one step.** On a horizon short enough for the contraction
(`rate · T < 1`), with every null set known at time `0` and a start known at time `0` and in `L²`,
the reflected equation has a solution `Z`, equal on every path and at every time to the reflection
of its free path; and every solution is almost surely equal to `Z` at all times. -/
theorem exists_unique_solution_short (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) (hT : c.rate reflect T * T < 1) :
    ∃ Z : ℝ≥0 → Ω → I → ℝ, c.IsSolution (μ := μ) (T := T) B reflect x₀ Z ∧
      ∀ Z', c.IsSolution (μ := μ) (T := T) B reflect x₀ Z' → ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z t ω := by
  set Φ := c.picard (T := T) hB reflect hnull hx₀ hx₀2
  have hΦ := c.picard_contractingWith hB reflect hnull hx₀ hx₀2 hT
  set X := ContractingWith.fixedPoint Φ hΦ
  have hX : Φ X = X := hΦ.fixedPoint_isFixedPt
  have hZ := c.memLp_solPath hB reflect hnull hx₀ hx₀2 X
  have hcl : hZ.toLp _ = X := hX
  refine ⟨c.solPath B reflect x₀ X, ⟨c.continuous_solPath reflect x₀ X,
    c.stronglyAdapted_solPath hB reflect hnull hx₀ X, hZ, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun ω t ↦ by rw [hcl]
  · rintro Z' ⟨hc', ha', hZ', heq'⟩
    have hfix := c.picard_class_of_isSolution hB reflect hnull hx₀ hx₀2 hc' ha' hZ' heq'
    have hY : hZ'.toLp _ = X := hΦ.fixedPoint_unique hfix
    filter_upwards [heq'] with ω hω t
    rw [hω t, hY]

end LipschitzCoeff

end ItoFiltration
end
end MindFormal
