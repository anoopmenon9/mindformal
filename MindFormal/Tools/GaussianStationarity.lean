import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Kernel.Invariance
set_option linter.style.header false

/-!
Two scalar stationary-distribution tools. Adding an independent Gaussian increment of positive
variance preserves no probability distribution, without any moment assumption on that
distribution. An affine Gaussian transition does preserve the matching Gaussian when its mean
and variance balance. Applying either fact to a native coordinate still requires identifying its
transition and the independence of its innovation from the entering information.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- A positive-variance Gaussian has characteristic function of modulus strictly less than
one at every nonzero frequency. Its mean may be arbitrary. -/
theorem norm_charFun_gaussian_lt_one (m : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {t : ℝ} (ht : t ≠ 0) : ‖charFun (gaussianReal m v) t‖ < 1 := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero, Complex.div_ofNat_re]
  apply Real.exp_lt_one_iff.mpr
  have hv' : (0 : ℝ) < v := hv
  nlinarith [sq_pos_of_ne_zero ht]

/-- No probability distribution on the real line is invariant under convolution with a
Gaussian of positive variance. There is no finite-mean or finite-variance assumption on `ν`:
continuity of its characteristic function at zero supplies the contradiction. -/
theorem not_gaussian_convolution_invariant (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℝ) {v : ℝ≥0} (hv : 0 < v) : ν ≠ ν ∗ gaussianReal m v := by
  intro heq
  have hzero : charFun ν (0 : ℝ) ≠ 0 := by simp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), charFun ν t ≠ 0 :=
    continuous_charFun.continuousAt.eventually_ne hzero
  obtain ⟨t, hφ, ht⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0)).exists
  have hid : charFun ν t = charFun ν t * charFun (gaussianReal m v) t := by
    calc charFun ν t = charFun (ν ∗ gaussianReal m v) t := congrArg (fun ρ ↦ charFun ρ t) heq
      _ = _ := charFun_conv t
  have hn := congrArg norm hid
  rw [norm_mul] at hn
  have hstrict := norm_charFun_gaussian_lt_one m hv (ne_of_gt ht)
  have hpos : 0 < ‖charFun ν t‖ := norm_pos_iff.mpr hφ
  nlinarith

/-- Adding an independent Gaussian increment of positive variance changes the distribution
of any real random initial value. The initial value need only be measurable almost surely. -/
theorem not_identDistrib_add_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hi : IndepFun X Y μ) {m : ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal m v) μ) (hv : 0 < v) :
    ¬ IdentDistrib X (fun ω ↦ X ω + Y ω) μ μ := by
  intro hsame
  apply not_gaussian_convolution_invariant (μ.map X) m hv
  calc μ.map X = μ.map (fun ω ↦ X ω + Y ω) := hsame.map_eq
    _ = μ.map X ∗ μ.map Y := hi.map_add_eq_map_conv_map₀ hX hY.aemeasurable
    _ = μ.map X ∗ gaussianReal m v := by rw [hY.map_eq]

/-- A scalar affine Gaussian transition preserves its Gaussian entering distribution when
the innovation has the balancing mean and variance. This includes every positive-time OU
transition after its coefficient and Wiener-integral identifications have been established. -/
theorem gaussian_affine_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {m : ℝ} {v w : ℝ≥0} {a : ℝ}
    (hX : HasLaw X (gaussianReal m v) μ)
    (hY : HasLaw Y (gaussianReal ((1 - a) * m) w) μ)
    (hi : IndepFun X Y μ) (hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * v + w = v) :
    HasLaw (fun ω ↦ a * X ω + Y ω) (gaussianReal m v) μ where
  aemeasurable := (hX.aemeasurable.const_mul a).add hY.aemeasurable
  map_eq := by
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (hi.comp (φ := fun x ↦ a * x) (ψ := id) (by fun_prop) measurable_id)
      (gaussianReal_const_mul hX a) hY
    have hm : a * m + (1 - a) * m = m := by ring
    simpa only [Function.comp_def, id_eq, Pi.add_def, hm, hvar] using h

/-- The affine Gaussian transition, including a deterministic transition when `w = 0`. -/
def gaussianAffineKernel (a m : ℝ) (w : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (a * x + (1 - a) * m) w
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id |>.add measurable_const).prodMk measurable_const)

instance (a m : ℝ) (w : ℝ≥0) : IsMarkovKernel (gaussianAffineKernel a m w) where
  isProbabilityMeasure x := by change IsProbabilityMeasure (gaussianReal _ _); infer_instance

/-- A balanced Gaussian is an invariant probability measure of the entire transition kernel,
not just a law for one chosen coupling. No strict positivity of either variance is needed. -/
theorem gaussianAffineKernel_invariant (a m : ℝ) (v w : ℝ≥0)
    (hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * v + w = v) :
    (gaussianAffineKernel a m w).Invariant (gaussianReal m v) := by
  let ν := gaussianReal m v
  let γ := gaussianReal ((1 - a) * m) w
  have hX : HasLaw Prod.fst ν (ν.prod γ) := ⟨measurable_fst.aemeasurable, by simp [ν, γ]⟩
  have hY : HasLaw Prod.snd γ (ν.prod γ) := ⟨measurable_snd.aemeasurable, by simp [ν, γ]⟩
  have hi : IndepFun Prod.fst Prod.snd (ν.prod γ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simpa only [Function.id_def, Prod.mk.eta, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, one_smul] using Measure.map_id (μ := ν.prod γ)
  have hlaw := (gaussian_affine_stationary hX hY hi hvar).map_eq
  change ν.bind (gaussianAffineKernel a m w) = ν
  refine Eq.trans ?_ hlaw
  ext s hs
  have hf : Measurable (fun z : ℝ × ℝ ↦ a * z.1 + z.2) := by fun_prop
  rw [Measure.bind_apply hs (gaussianAffineKernel a m w).aemeasurable,
    Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro x
  change gaussianReal (a * x + (1 - a) * m) w s = _
  rw [add_comm (a * x), ← gaussianReal_map_const_add (μ := (1 - a) * m) (v := w) (a * x),
    Measure.map_apply (by fun_prop) hs]
  rfl

/-- Every nonnegative-time OU transition preserves `N(m,v)`. Here `k` is its nonnegative
decay rate and the innovation variance is `v(1 - exp(-2kt))`; this proves invariance for the
explicit Gaussian kernel. Identifying a native coordinate with that kernel is separate. -/
theorem gaussianOUKernel_invariant (m : ℝ) (v k t : ℝ≥0) :
    (gaussianAffineKernel (Real.exp (-(k : ℝ) * t)) m
      (v * (1 - NNReal.mk (Real.exp (-(k : ℝ) * t) ^ 2) (sq_nonneg _)))).Invariant
      (gaussianReal m v) := by
  apply gaussianAffineKernel_invariant
  have hle : NNReal.mk (Real.exp (-(k : ℝ) * t) ^ 2) (sq_nonneg _) ≤ 1 := by
    change Real.exp (-(k : ℝ) * t) ^ 2 ≤ (1 : ℝ)
    have h0 := Real.exp_pos (-(k : ℝ) * t)
    have h1 : Real.exp (-(k : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg k.coe_nonneg t.coe_nonneg])
    nlinarith
  have hv : NNReal.mk (Real.exp (-(k : ℝ) * t) ^ 2) (sq_nonneg _) * v ≤ v := by
    simpa using mul_le_mul hle (le_refl v) bot_le bot_le
  rw [mul_tsub, mul_one, mul_comm v, add_tsub_cancel_of_le hv]

end
end MindFormal
