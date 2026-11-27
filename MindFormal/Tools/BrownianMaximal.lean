import MindFormal.Tools.BrownianData
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
set_option linter.style.header false

/-!
02.20 RP6, RP9--RP10: constant additive Brownian amplitudes only.
Continuous Brownian existence is the external standard theorem described in
BrownianData; Brownian bounds here take supplied IsBrownianReal data.
Countable measurable versions handle evaluations without assuming a complete
realization measure. The exponential martingale is proved from the increment
laws and independence, before using the discrete maximal inequality.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

/-- 02.20 RP6. For a real random variable of centered Gaussian law with
nonnegative variance v under any measure, and arbitrary real parameters z,c,
exp(z X-c) is integrable. The Gaussian law is supplied; no exponential
integrability conclusion is a hypothesis. -/
theorem gaussian_exponential_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (z c : ℝ) :
    Integrable (fun ω ↦ Real.exp (z * X ω - c)) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hi : Integrable (fun ω ↦ Real.exp (z * X ω)) μ := by
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal hX]
    exact Real.exp_pos _
  simpa only [sub_eq_add_neg, Real.exp_add] using hi.mul_const (Real.exp (-c))

/-- 02.20 RP6. Under a supplied centered real Gaussian law of nonnegative
variance v, the expectation of exp(z X-c), for arbitrary real z,c, equals
exp(v z^2/2-c). No probability or completeness instance beyond that law is
needed for this expectation identity. -/
theorem gaussian_exponential_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (z c : ℝ) :
    ∫ ω, Real.exp (z * X ω - c) ∂μ = Real.exp (v * z ^ 2 / 2 - c) := by
  simp_rw [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const]
  change mgf X μ z * _ = _
  rw [mgf_gaussianReal hX]
  simp

/-- 02.20 RP6. For a supplied Brownian process, a nondecreasing sequence
of nonnegative sample times, and real evaluations Y equal almost
surely to the sampled process at each index, every next increment of Y is
independent of its entire sampled past through the current natural index.
The versions are arbitrary; neither measure completeness nor a
martingale assumption is required. -/
theorem brownian_sample_increment_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (Y : ℕ → Ω → ℝ)
    (he : ∀ n, Y n =ᵐ[μ] B (t n)) (n : ℕ) :
    IndepFun (fun ω ↦ Y (n + 1) ω - Y n ω)
      (fun ω (k : Set.Iic n) ↦ Y k ω) μ := by
  have hi : IndepFun (fun ω ↦ B (t (n + 1)) ω - B (t n) ω)
      (fun ω (k : Set.Iic n) ↦ B (t k) ω) μ := by
    have hh := (hB.indepFun_shift (t n)).comp
      (measurable_pi_apply (t (n + 1) - t n))
      (show Measurable (fun f : Set.Iic (t n) → ℝ ↦
        fun k : Set.Iic n ↦ f ⟨t k, ht k.2⟩) from by fun_prop)
    simpa only [Function.comp_def, add_tsub_cancel_of_le (ht (Nat.le_succ n))] using hh
  apply hi.congr
  · filter_upwards [he (n + 1), he n] with ω h1 h0
    simp only [h1, h0]
  · have hall := ae_all_iff.mpr he
    filter_upwards [hall] with ω hω
    funext k
    exact (hω k).symm

/-- 02.20 RP6. On a probability space with a supplied Brownian process,
any nondecreasing sequence of nonnegative times and measurable versions Y of
its evaluations produce the exponential martingale exp(z Y_n-z^2 t_n/2) in
Y's natural filtration, for every real z. Versions are specified only by
measurability and equality almost surely; the martingale property is derived
from Gaussian increment laws and independence. The amplitude is constant. -/
theorem brownian_sample_exponential_martingale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (he : ∀ n, Y n =ᵐ[μ] B (t n)) (z : ℝ) :
    Martingale (fun n ω ↦ Real.exp (z * Y n ω - z ^ 2 * t n / 2))
      (Filtration.natural Y (fun n ↦ (hY n).stronglyMeasurable)) μ := by
  let ℱ := Filtration.natural Y (fun n ↦ (hY n).stronglyMeasurable)
  let M := fun n ω ↦ Real.exp (z * Y n ω - z ^ 2 * t n / 2)
  have ha : StronglyAdapted ℱ M := by
    intro n
    have hyn : Measurable[ℱ n] (Y n) :=
      (Filtration.stronglyAdapted_natural (fun k ↦ (hY k).stronglyMeasurable) n).measurable
    exact (Real.measurable_exp.comp ((hyn.const_mul z).sub_const _)).stronglyMeasurable
  have hl n : HasLaw (Y n) (gaussianReal 0 (t n)) μ := (hB.hasLaw_eval (t n)).congr (he n)
  have hm n : Integrable (M n) μ := gaussian_exponential_integrable (hl n) z _
  apply martingale_nat ha hm
  intro n
  let Z := fun ω ↦ Real.exp (z * (Y (n + 1) ω - Y n ω) -
    z ^ 2 * ((t (n + 1) : ℝ) - t n) / 2)
  have hd : HasLaw (fun ω ↦ Y (n + 1) ω - Y n ω)
      (gaussianReal 0 (nndist (t (n + 1) : ℝ) (t n : ℝ))) μ := by
    apply (hB.hasLaw_sub (t (n + 1)) (t n)).congr
    filter_upwards [he (n + 1), he n] with ω h1 h0
    simp only [Pi.sub_apply, h1, h0]
  have hz : Integrable Z μ := gaussian_exponential_integrable hd z _
  have hez : ∫ ω, Z ω ∂μ = 1 := by
    rw [gaussian_exponential_mean hd]
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (show (t n : ℝ) ≤ t (n + 1) from ht (Nat.le_succ n)))]
    ring_nf
    exact Real.exp_zero
  have hip : IndepFun Z (fun ω (k : Set.Iic n) ↦ Y k ω) μ :=
    (brownian_sample_increment_independent hB t ht Y he n).comp
      (show Measurable (fun x : ℝ ↦ Real.exp (z * x -
        z ^ 2 * ((t (n + 1) : ℝ) - t n) / 2)) from by fun_prop) measurable_id
  have hzm : Measurable Z := by dsimp [Z]; fun_prop
  have hi : Indep (MeasurableSpace.comap Z inferInstance) (ℱ n) μ := by
    rw [show ℱ n = _ from Filtration.natural_eq_comap Y _ n]
    exact hip
  have hc : μ[Z | ℱ n] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hh := condExp_indep_eq hzm.comap_le (ℱ.le n)
      (comap_measurable Z).stronglyMeasurable hi
    simpa only [hez] using hh
  have hmul : M n * Z = M (n + 1) := by
    funext ω
    dsimp [M, Z]
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := condExp_mul_of_stronglyMeasurable_left (ha n)
    (hmul.symm ▸ hm (n + 1)) hz
  rw [hmul] at hp
  filter_upwards [hp, hc] with ω hpω hcω
  rw [hpω, Pi.mul_apply, hcω, mul_one]

/-- 02.20 RP6, discrete step. For any nonnegative real submartingale on a
finite measure space, any strictly positive real threshold e and any natural
terminal index n, e times the probability (real measure) of reaching e by n
is at most the terminal expectation. This is derived from Mathlib's audited
discrete maximal_ineq and does not assert a continuous-time maximum. -/
theorem discrete_maximal_mul_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Submartingale f ℱ μ) (hn : 0 ≤ f)
    {e : ℝ} (he : 0 < e) (n : ℕ) :
    e * μ.real {ω | ∃ k ≤ n, e ≤ f k ω} ≤ ∫ ω, f n ω ∂μ := by
  have hb := (maximal_ineq hf hn (ε := NNReal.mk e he.le) n).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.integrable n)
      (ae_of_all _ (hn n))))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hecoe : (↑(NNReal.mk e he.le) : ℝ≥0∞).toReal = e := rfl
  rw [ENNReal.toReal_mul, hecoe] at hr
  simpa [ENNReal.toReal_ofReal (integral_nonneg (hn n)), Finset.le_sup'_iff, Nat.lt_succ_iff,
    measureReal_def] using hr

/-- 02.20 RP6, finite-grid step for a constant amplitude. On a probability
space with a supplied Brownian process, any nondecreasing nonnegative sample
times t, horizon H bounding t through index n, arbitrary real level a and
positive exponential parameter z satisfy P(exists k<=n, a<=B(t_k)) <=
exp(-z a+z^2 H/2). Measurable versions are constructed internally; no complete
measure, maximum inequality or martingale property is assumed. -/
theorem brownian_sample_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (n : ℕ) (H : ℝ≥0) (hH : ∀ k ≤ n, t k ≤ H) (a z : ℝ) (hz : 0 < z) :
    μ.real {ω | ∃ k ≤ n, a ≤ B (t k) ω} ≤ Real.exp (-z * a + z ^ 2 * H / 2) := by
  let Y := fun k ↦ (hB.aemeasurable (t k)).mk (B (t k))
  have hY k : Measurable (Y k) := (hB.aemeasurable (t k)).measurable_mk
  have he k : Y k =ᵐ[μ] B (t k) := (hB.aemeasurable (t k)).ae_eq_mk.symm
  let M := fun k ω ↦ Real.exp (z * Y k ω - z ^ 2 * t k / 2)
  let e := Real.exp (z * a - z ^ 2 * H / 2)
  have hm := brownian_sample_exponential_martingale hB t ht Y hY he z
  have hn : 0 ≤ M := fun k ω ↦ (Real.exp_pos _).le
  have hE : ∫ ω, M n ω ∂μ = 1 := by
    rw [gaussian_exponential_mean ((hB.hasLaw_eval (t n)).congr (he n))]
    ring_nf
    exact Real.exp_zero
  have hb := discrete_maximal_mul_measure hm.submartingale hn
    (e := e) (Real.exp_pos _) n
  rw [hE] at hb
  have hsub : {ω | ∃ k ≤ n, a ≤ Y k ω} ⊆ {ω | ∃ k ≤ n, e ≤ M k ω} := by
    rintro ω ⟨k, hk, ha⟩
    refine ⟨k, hk, Real.exp_le_exp.mpr ?_⟩
    have htk : (t k : ℝ) ≤ H := hH k hk
    nlinarith [mul_le_mul_of_nonneg_left ha hz.le,
      mul_le_mul_of_nonneg_left htk (sq_nonneg z)]
  have hprob : μ.real {ω | ∃ k ≤ n, a ≤ Y k ω} =
      μ.real {ω | ∃ k ≤ n, a ≤ B (t k) ω} := by
    apply measureReal_congr
    have hall := ae_all_iff.mpr he
    filter_upwards [hall] with ω hω
    simp only [hω]
  rw [← hprob]
  have hmul : e * μ.real {ω | ∃ k ≤ n, a ≤ Y k ω} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hb
  have hdiv : μ.real {ω | ∃ k ≤ n, a ≤ Y k ω} ≤ 1 / e :=
    (le_div_iff₀ (Real.exp_pos (z * a - z ^ 2 * H / 2))).mpr
    (by simpa only [e, mul_comm] using hmul)
  refine hdiv.trans_eq ?_
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- 02.20 RP6, arbitrary finite grids. A supplied Brownian process on a
probability space, a finite set s of nonnegative times bounded by H, an
arbitrary real level a and a positive real z obey the exponential one-sided
maximum bound on s. The proof sorts s, extends the time list constantly, and
uses the proved sampled exponential martingale and discrete maximal bound. -/
theorem brownian_finset_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (s : Finset ℝ≥0) (H : ℝ≥0)
    (hH : ∀ t ∈ s, t ≤ H) (a z : ℝ) (hz : 0 < z) :
    μ.real {ω | ∃ t ∈ s, a ≤ B t ω} ≤ Real.exp (-z * a + z ^ 2 * H / 2) := by
  classical
  by_cases hs : s.Nonempty
  · have hc : 0 < s.card := Finset.card_pos.mpr hs
    let idx := fun n : ℕ ↦ (⟨min n (s.card - 1), by omega⟩ : Fin s.card)
    let t := fun n ↦ s.orderEmbOfFin rfl (idx n)
    have ht : Monotone t := by
      intro m n hmn
      apply (s.orderEmbOfFin rfl).monotone
      exact min_le_min_right _ hmn
    have hbound k (_ : k ≤ s.card - 1) : t k ≤ H :=
      hH _ (s.orderEmbOfFin_mem rfl (idx k))
    have hsub : {ω | ∃ u ∈ s, a ≤ B u ω} ⊆
        {ω | ∃ k ≤ s.card - 1, a ≤ B (t k) ω} := by
      rintro ω ⟨u, hu, hbu⟩
      let j := (s.orderIsoOfFin rfl).symm ⟨u, hu⟩
      have hj : j.val ≤ s.card - 1 := by have := j.isLt; omega
      refine ⟨j.val, hj, ?_⟩
      have htj : t j.val = u := by
        have hij : idx j.val = j := Fin.ext (min_eq_left hj)
        change s.orderEmbOfFin rfl (idx j.val) = u
        rw [hij]
        exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨u, hu⟩)
      simpa only [htj] using hbu
    exact (measureReal_mono hsub).trans (brownian_sample_maximal hB t ht
      (s.card - 1) H hbound a z hz)
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [he, Finset.notMem_empty, false_and, exists_false, Set.ofPred_false,
      measureReal_empty]
    exact (Real.exp_pos _).le

/-- 02.20 RP6, limit of grids. For a supplied Brownian process on a
probability space, any countable family d of nonnegative times bounded by H,
an arbitrary real level a and positive z obey the same one-sided exponential
bound. No independence between sampled times is assumed. Continuity of
measure over the directed union of finite subgrids proves this limit. -/
theorem brownian_countable_maximal {Ω C : Type*} [MeasurableSpace Ω] [Countable C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (d : C → ℝ≥0) (H : ℝ≥0)
    (hH : ∀ c, d c ≤ H) (a z : ℝ) (hz : 0 < z) :
    μ.real {ω | ∃ c, a ≤ B (d c) ω} ≤ Real.exp (-z * a + z ^ 2 * H / 2) := by
  classical
  let E := fun s : Finset C ↦ {ω | ∃ c ∈ s, a ≤ B (d c) ω}
  have hd : Directed (· ⊆ ·) E := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨c, hc, ha⟩
      exact ⟨c, Finset.mem_union_left t hc, ha⟩
    · rintro ω ⟨c, hc, ha⟩
      exact ⟨c, Finset.mem_union_right s hc, ha⟩
  have hu : {ω | ∃ c, a ≤ B (d c) ω} = ⋃ s, E s := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨{c}, c, Finset.mem_singleton_self c, hc⟩
    · rintro ⟨s, c, _, hc⟩
      exact ⟨c, hc⟩
  have hb : μ {ω | ∃ c, a ≤ B (d c) ω} ≤
      ENNReal.ofReal (Real.exp (-z * a + z ^ 2 * H / 2)) := by
    rw [hu, hd.measure_iUnion]
    apply iSup_le
    intro s
    have hr := brownian_finset_maximal hB (s.image d) H
      (by intro t ht; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht; exact hH c) a z hz
    have hset : {ω | ∃ t ∈ s.image d, a ≤ B t ω} = E s := by
      ext ω
      simp [E]
    rw [hset] at hr
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, measureReal_def] using hr
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, measureReal_def] using hr

/-- 02.20 RP6: rational sample times clipped to the finite horizon [0,H]. -/
def rationalGridTime (H : ℝ≥0) (q : ℚ) : ℝ≥0 := min (Real.toNNReal (q : ℝ)) H

/-- 02.20 RP6, density step. For a continuous real path on nonnegative
time, a nonnegative horizon H and any real level a, a strict crossing through
H occurs exactly when it occurs on a rational grid clipped at 0 and H.
No probabilistic premise or uniform continuity hypothesis is needed. -/
theorem continuous_crossing_rational_grid {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (H : ℝ≥0) (a : ℝ) :
    (∃ t ≤ H, a < f t) ↔ ∃ q : ℚ, a < f (rationalGridTime H q) := by
  constructor
  · rintro ⟨t, ht, hat⟩
    have hc : Continuous (fun x : ℝ ↦ f (min x.toNNReal H)) :=
      hf.comp (continuous_real_toNNReal.min continuous_const)
    have hopen : IsOpen {x : ℝ | a < f (min x.toNNReal H)} :=
      isOpen_lt continuous_const hc
    have hne : {x : ℝ | a < f (min x.toNNReal H)}.Nonempty := by
      refine ⟨t, ?_⟩
      change a < f (min (t : ℝ).toNNReal H)
      simpa only [Real.toNNReal_coe, min_eq_left ht] using hat
    exact Rat.denseRange_cast.exists_mem_open hopen hne
  · rintro ⟨q, hq⟩
    exact ⟨rationalGridTime H q, min_le_right _ _, hq⟩

/-- 02.20 RP6, continuous-time one-sided exponential estimate. On a
probability space with supplied IsBrownianReal data, for any nonnegative H,
real a and positive real z, P(exists t<=H, a<=B_t) <= exp(-z a+z^2 H/2).
The proof passes through finite rational grids, continuity of measure and
almost-sure path continuity; the closed threshold is obtained as levels
increase to a. No completeness or continuous-time maximal theorem is assumed. -/
theorem brownian_continuous_exponential_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (a z : ℝ) (hz : 0 < z) :
    μ.real {ω | ∃ t ≤ H, a ≤ B t ω} ≤ Real.exp (-z * a + z ^ 2 * H / 2) := by
  have hc : Continuous (fun b : ℝ ↦ Real.exp (-z * b + z ^ 2 * H / 2)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt.tendsto (s := Set.Iio a))
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hsub : {ω | ∃ t ≤ H, a ≤ B t ω} ≤ᵐ[μ]
      {ω | ∃ q : ℚ, b ≤ B (rationalGridTime H q) ω} := by
    filter_upwards [hB.cont] with ω hω
    rintro ⟨t, ht, hat⟩
    obtain ⟨q, hq⟩ := (continuous_crossing_rational_grid hω H b).mp
      ⟨t, ht, lt_of_lt_of_le hb hat⟩
    exact ⟨q, hq.le⟩
  have hm : μ.real {ω | ∃ t ≤ H, a ≤ B t ω} ≤
      μ.real {ω | ∃ q : ℚ, b ≤ B (rationalGridTime H q) ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hm.trans (brownian_countable_maximal hB (rationalGridTime H) H
    (fun _ ↦ min_le_right _ _) b z hz)

/-- 02.20 RP6. For a supplied Brownian process on a probability space,
positive horizon H and positive real level a, the probability of reaching a
before H is at most exp(-a^2/(2H)). Optimization of the proved continuous-time
exponential estimate supplies the bound; no passage probability is assumed. -/
theorem brownian_continuous_one_sided {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (hH : 0 < H) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ B t ω} ≤ Real.exp (-a ^ 2 / (2 * H)) := by
  have hHr : (0 : ℝ) < H := hH
  have hb := brownian_continuous_exponential_bound hB H a (a / H) (div_pos ha hHr)
  convert hb using 1
  congr 1
  field_simp
  ring

/-- 02.20 RP6. For a supplied Brownian process on a probability space,
positive horizon H and positive level a, P(exists t<=H, abs(B_t)>=a) is
at most 2 exp(-a^2/(2H)). The two signs use the proved one-sided bound and
the union bound, without an independence premise between them. -/
theorem brownian_continuous_absolute {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (hH : 0 < H) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ |B t ω|} ≤ 2 * Real.exp (-a ^ 2 / (2 * H)) := by
  have hs : {ω | ∃ t ≤ H, a ≤ |B t ω|} ⊆
      {ω | ∃ t ≤ H, a ≤ B t ω} ∪ {ω | ∃ t ≤ H, a ≤ (-B) t ω} := by
    rintro ω ⟨t, ht, hat⟩
    by_cases hbt : 0 ≤ B t ω
    · exact Or.inl ⟨t, ht, by simpa only [abs_of_nonneg hbt] using hat⟩
    · refine Or.inr ⟨t, ht, ?_⟩
      change a ≤ -B t ω
      simpa only [abs_of_neg (lt_of_not_ge hbt)] using hat
  calc
    _ ≤ μ.real ({ω | ∃ t ≤ H, a ≤ B t ω} ∪ {ω | ∃ t ≤ H, a ≤ (-B) t ω}) :=
      measureReal_mono hs
    _ ≤ μ.real {ω | ∃ t ≤ H, a ≤ B t ω} + μ.real {ω | ∃ t ≤ H, a ≤ (-B) t ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-a ^ 2 / (2 * H)) + Real.exp (-a ^ 2 / (2 * H)) :=
      add_le_add (brownian_continuous_one_sided hB H hH a ha)
        (brownian_continuous_one_sided hB.neg H hH a ha)
    _ = _ := by ring

/-- 02.20 RP6: supremum of a constantly loaded scalar path on [0,H]. -/
def pathSupAbs {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (G : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t ↦ |G * B t ω|) '' Set.Icc 0 H)

/-- 02.20 RP6, compact maximum. For any continuous real path on nonnegative
time, a nonnegative horizon H and real level a, the interval supremum reaches
a exactly when the path reaches a at some time through H. Continuity supplies
boundedness and attainment, including the zero horizon. -/
theorem continuous_sup_crossing_iff {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (H : ℝ≥0) (a : ℝ) :
    a ≤ sSup (f '' Set.Icc 0 H) ↔ ∃ t ≤ H, a ≤ f t := by
  have hh := isCompact_Icc.sSup_lt_iff_of_continuous
    (Set.nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ H from zero_le)) hf.continuousOn a
  simpa [not_forall] using not_congr hh

/-- 02.20 RP6, requested constant-loading bound. On a probability space
with a supplied continuous Brownian coordinate, positive horizon H, positive
constant loading G and positive level a, P(sup_[0,H] abs(G B)>=a) is at most
2 exp(-a^2/(2 G^2 H)). The supremum is over all nonnegative times through H.
No completeness, coordinate independence, or maximal estimate is assumed. -/
theorem brownian_maximal_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ≥0) (hH : 0 < H)
    (G a : ℝ) (hG : 0 < G) (ha : 0 < a) :
    μ.real {ω | a ≤ pathSupAbs B H G ω} ≤
      2 * Real.exp (-a ^ 2 / (2 * G ^ 2 * H)) := by
  have he : {ω | a ≤ pathSupAbs B H G ω} =ᵐ[μ]
      {ω | ∃ t ≤ H, a / G ≤ |B t ω|} := by
    filter_upwards [hB.cont] with ω hω
    apply propext
    change (a ≤ sSup ((fun t ↦ |G * B t ω|) '' Set.Icc 0 H)) ↔ _
    rw [continuous_sup_crossing_iff (hω.const_mul G).abs]
    simp only [abs_mul, abs_of_pos hG, div_le_iff₀ hG, mul_comm]
  rw [measureReal_congr he]
  have hb := brownian_continuous_absolute hB H hH (a / G) (div_pos ha hG)
  convert hb using 1
  congr 2
  field_simp

end
end MindFormal
