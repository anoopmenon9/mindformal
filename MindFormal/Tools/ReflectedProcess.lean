import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false

/-!
The reflected equation of `ReflectedLocal`, untruncated, solved as one process. The coefficients are
Lipschitz only on bounded sets and of linear growth (`EQUATIONS.md`, C1); at a state in the
integrand space they are in it too, so the free path, the reflected path and a solution are defined
as for Lipschitz coefficients. Integrands that agree up to a stopping time give drift paths and
integrals that agree up to it (`ItoStopping`), and the reflection at a time reads its input only up
to that time; so a solution solves each truncated equation up to its exit time from the truncation's
ball. The truncated solutions `Zₙ` agree up to their exit times and almost surely one of them never
exits by `T`; on every path where that holds and they agree, `Zₙ` settles, and its limit is one
continuous adapted process that solves the untruncated equation. Its squared running maximum has
mean at most the truncations' moment constant (Fatou). Two solutions whose coefficients agree along
the first up to a stopping time agree up to it, by `ReflectedLocality` on the truncations up to the
exit times; so the solution is unique, and coefficients switched at a stopping time continue it.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

/-! ### Pathwise facts -/

/-- **The reflection at a time reads its input only up to that time.** -/
theorem reflectPath_eq_of_eqOn {I : Type*} [Fintype I] (reflect : PathReflection I) (T : ℝ≥0)
    {p q : ℝ≥0 → I → ℝ} (hp : Continuous p) (hq : Continuous q) {t : ℝ≥0}
    (h : ∀ s ≤ t, p s = q s) : reflectPath reflect T p t = reflectPath reflect T q t := by
  have h0 := reflectPath_error reflect T hp hq t le_rfl fun s hs ↦ by simp [h s hs]
  rw [mul_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- A continuous path leaves the ball of radius `n` after any given time, for every large `n`. -/
theorem eventually_lt_exitTime {Ω I : Type*} [Fintype I] {Z : ℝ≥0 → Ω → I → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < exitTime Z n ω := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hc.continuousOn
  filter_upwards [eventually_gt_atTop ⌈C⌉₊] with n hn
  refine not_le.mp fun hle ↦ ?_
  obtain ⟨s, hs, hR⟩ := (exitTime_le_iff hc t).mp hle
  have h1 := hC s ⟨zero_le, hs⟩
  have h2 : C < (n : ℝ) := (Nat.le_ceil C).trans_lt (by exact_mod_cast hn)
  have h3 : ((n : ℝ≥0) : ℝ) = (n : ℝ) := NNReal.coe_natCast n
  linarith

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The integrand measure lives at positive times. -/
theorem ae_pos_predMeasure [SFinite μ] (T : ℝ≥0) : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 := by
  have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
  filter_upwards [hsupp] with z hz using hz.1.1

/-- A predictable property that holds almost everywhere for the integrand measure holds, on almost
every path, at almost every time of `(0,T]`. -/
theorem ae_ae_of_ae_predMeasure [SFinite μ] {T : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (hP : MeasurableSet[ℱ.predictable] {z | P z}) (h : ∀ᵐ z ∂(predMeasure ℱ μ T), P z) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), P (s, ω) := by
  classical
  set g : ℝ≥0 × Ω → ℝ≥0∞ := fun z ↦ if P z then 0 else 1
  have hg : Measurable[ℱ.predictable] g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Measurable.ite hP measurable_const measurable_const
  have hg' : Measurable g := hg.mono ℱ.predictable_le_prod le_rfl
  have h0 : ∫⁻ z in cutSet T, g z ∂(predMeasure ℱ μ T) = 0 := by
    refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans lintegral_zero
    filter_upwards [h] with z hz
    simp [g, hz]
  rw [lintegral_cutSet hg T, min_self] at h0
  have h1 := (lintegral_eq_zero_iff' hg'.lintegral_prod_left'.aemeasurable).mp h0
  filter_upwards [h1] with ω hω
  have h2 := (lintegral_eq_zero_iff (hg'.comp measurable_prodMk_right)).mp hω
  filter_upwards [h2] with s hs
  by_contra hPs
  simp [g, hPs] at hs

/-- The cut of a function by `[0, τ]` is where it agrees with another is predictable. -/
theorem measurableSet_stopSet_imp_eq {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {β β' : ℝ≥0 × Ω → E} (hβ : StronglyMeasurable[ℱ.predictable] β)
    (hβ' : StronglyMeasurable[ℱ.predictable] β') :
    MeasurableSet[ℱ.predictable] {z | z ∈ stopSet τ → β z = β' z} := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have h : {z | z ∈ stopSet τ → β z = β' z} = (stopSet τ)ᶜ ∪ {z | β z = β' z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [h]
  exact (measurableSet_stopSet hτ).compl.union (hβ.measurableSet_eq_fun hβ')

/-- **Integrands that agree up to a stopping time give drift paths and integrals that agree up to
it**, almost surely at all times up to it. -/
theorem driftPath_itoVec_eq_until [Fintype I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {β β' : ℝ≥0 × Ω → I → ℝ} (hβ : StronglyMeasurable[ℱ.predictable] β)
    (hβ' : StronglyMeasurable[ℱ.predictable] β') {f f' : I → J → Lp ℝ 2 (predMeasure ℱ μ T)}
    (hb : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ → β z = β' z)
    (hf : ∀ i k, ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ → f i k z = f' i k z) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      driftPath β T t ω = driftPath β' T t ω ∧
        ∀ i, itoVecCont B T (f i) t ω = itoVecCont B T (f' i) t ω := by
  have hS := measurableSet_stopSet hτ
  have hcut : ∀ i, (fun k ↦ restrictPred (stopSet τ) hS (f i k))
      = fun k ↦ restrictPred (stopSet τ) hS (f' i k) := by
    intro i
    funext k
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorCLM _ hS (f i k), coeFn_indicatorCLM _ hS (f' i k), hf i k]
      with z h1 h2 h3
    rw [h1, h2]
    by_cases hz : z ∈ stopSet τ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h3 hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hsec := ae_ae_of_ae_predMeasure (measurableSet_stopSet_imp_eq hτ hβ hβ') hb
  filter_upwards [hsec, ae_all_iff.mpr fun i ↦ itoVecCont_stopSet hB T (f i) hτ,
    ae_all_iff.mpr fun i ↦ itoVecCont_stopSet hB T (f' i) hτ] with ω hω h1 h2 t ht
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← stopTime_of_le ht, driftPath_stopTime, driftPath_stopTime]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hω] with s hs hsI
    have hsT : s ∈ Set.Ioc 0 T := ⟨hsI.1, hsI.2.trans (min_le_right _ _)⟩
    by_cases hz : (s, ω) ∈ stopSet τ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hs hsT hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  · have e := (h1 i t).symm.trans ((congrArg (fun g ↦ itoVecCont B T g t ω) (hcut i)).trans
      (h2 i t))
    change itoVecCont B T (f i) (stopTime (τ ω) t) ω = itoVecCont B T (f' i) (stopTime (τ ω) t) ω
      at e
    rwa [stopTime_of_le ht] at e

/-! ### Coefficients Lipschitz on bounded sets: integrands, free path, solution -/

namespace LocalCoeff

variable [Fintype I] [Fintype J] (c : LocalCoeff ℱ I J) {T : ℝ≥0}

/-- The ball of radius `‖x‖ + 1` is a neighbourhood of `x`. -/
theorem closedBall_mem_nhds (x : I → ℝ) :
    Metric.closedBall (0 : I → ℝ) ((‖x‖₊ + 1 : ℝ≥0) : ℝ) ∈ 𝓝 x := by
  refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
  rw [mem_ball_zero_iff]
  push_cast
  linarith [norm_nonneg x]

/-- The drift is continuous in the state. -/
theorem continuous_drift (z : ℝ≥0 × Ω) : Continuous (c.drift z) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (c.drift_lip (‖x‖₊ + 1) z).continuousOn.continuousAt (closedBall_mem_nhds x)

/-- The amplitude is continuous in the state. -/
theorem continuous_amp (z : ℝ≥0 × Ω) : Continuous (c.amp z) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (c.amp_lip (‖x‖₊ + 1) z).continuousOn.continuousAt (closedBall_mem_nhds x)

/-- The drift at a predictable state is predictable. -/
theorem stronglyMeasurable_drift {X : ℝ≥0 × Ω → I → ℝ} (hX : Measurable[ℱ.predictable] X) :
    StronglyMeasurable[ℱ.predictable] fun z ↦ c.drift z (X z) :=
  stronglyMeasurable_coeff_comp c.drift_meas c.continuous_drift hX

/-- Each coordinate of the amplitude at a predictable state is predictable. -/
theorem stronglyMeasurable_amp {X : ℝ≥0 × Ω → I → ℝ} (hX : Measurable[ℱ.predictable] X)
    (i : I) (k : J) : StronglyMeasurable[ℱ.predictable] fun z ↦ c.amp z (X z) i k := by
  have h := stronglyMeasurable_coeff_comp c.amp_meas c.continuous_amp hX
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (continuous_apply k |>.comp (continuous_apply i)).comp_stronglyMeasurable h

/-- Each coordinate of the amplitude grows at most linearly. -/
theorem abs_amp_le (z : ℝ≥0 × Ω) (x : I → ℝ) (i : I) (k : J) :
    |c.amp z x i k| ≤ c.K * (1 + ‖x‖) := by
  rw [← Real.norm_eq_abs]
  exact ((norm_le_pi_norm (c.amp z x i) k).trans (norm_le_pi_norm (c.amp z x) i)).trans
    (c.amp_growth z x)

/-- The drift at a state in the integrand space is in it. -/
theorem memLp_drift [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z ↦ c.drift z (X z)) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ (c.K : ℝ) + c.K * ‖X z‖)
    ((memLp_const (c.K : ℝ)).add ((Lp.memLp X).norm.const_mul (c.K : ℝ)))
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (c.drift_growth z (X z)).trans ((le_of_eq (by ring)).trans (le_abs_self _))

/-- Each coordinate of the amplitude at a state in the integrand space is in it. -/
theorem memLp_amp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    MemLp (fun z ↦ c.amp z (X z) i k) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ (c.K : ℝ) + c.K * ‖X z‖)
    ((memLp_const (c.K : ℝ)).add ((Lp.memLp X).norm.const_mul (c.K : ℝ)))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable i k).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (c.abs_amp_le z (X z) i k).trans ((le_of_eq (by ring)).trans (le_abs_self _))

/-- Coordinate `(i, k)` of the amplitude at a state, in the integrand space. -/
def ampLp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  (c.memLp_amp X i k).toLp _

theorem coeFn_ampLp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (k : J) :
    ⇑(c.ampLp X i k) =ᵐ[predMeasure ℱ μ T] fun z ↦ c.amp z (X z) i k :=
  (c.memLp_amp X i k).coeFn_toLp

/-- **The free path at a state** `X`: the start, plus the drift integral of `b(s, X_s)`, plus for
each coordinate `i` the integral `Σₖ ∫₀ᵗ σᵢₖ(s, X_s) dBᵏ`, on `[0,T]`. -/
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
/-- The free path is continuous, almost surely. -/
theorem continuous_freePath (x₀ : Ω → I → ℝ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ c.freePath B x₀ X t ω := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_all_iff.mpr fun i ↦ (itoVecCont_spec hB T (c.ampLp X i)).1] with ω h1 h2
  exact (continuous_const.add (continuous_driftPath T h1)).add (continuous_pi h2)

/-- A process solves the reflected equation on `[0,T]`: its paths are continuous, it is adapted, it
is in the integrand space, and almost surely at all times it is the reflection of
`x₀ + ∫₀ᵗ b(s, Z_s) ds + Σₖ ∫₀ᵗ σₖ(s, Z_s) dBᵏ`, the integrands read at its own class. -/
def IsSolution (B : J → ℝ≥0 → Ω → ℝ) (reflect : PathReflection I) (x₀ : Ω → I → ℝ)
    (Z : ℝ≥0 → Ω → I → ℝ) : Prop :=
  (∀ ω, Continuous fun t ↦ Z t ω) ∧ StronglyAdapted ℱ Z ∧
    ∃ hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T),
      ∀ᵐ ω ∂μ, ∀ t, Z t ω = c.solPath B reflect x₀ (hZ.toLp _) t ω

include hB in
/-- **A solution solves each truncated equation up to its exit time** from the truncation's ball,
and up to any earlier stopping time. -/
theorem isSolutionUntil_truncate {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z) (R : ℝ≥0) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime ℱ ρ) (hle : ∀ ω, ρ ω ≤ exitTime Z R ω) :
    (c.truncate R).IsSolutionUntil (μ := μ) (T := T) B reflect x₀ ρ Z := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  refine ⟨hc, ha, hm, ?_⟩
  set X := hm.toLp _
  have hXm := (Lp.stronglyMeasurable X).measurable
  have hin : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet ρ → ‖X z‖ ≤ R := by
    filter_upwards [hm.coeFn_toLp, ae_pos_predMeasure T] with z h1 h2 hz
    rw [h1]
    exact norm_le_of_le_exitTime (hc z.2) h2 (le_trans hz (hle z.2))
  have hfree := driftPath_itoVec_eq_until hB hρ (c.stronglyMeasurable_drift hXm)
    ((c.truncate R).stronglyMeasurable_drift hXm) (f := c.ampLp X) (f' := (c.truncate R).ampLp X)
    (by filter_upwards [hin] with z hz hzS using ((c.truncate_eq (hz hzS) z).1).symm)
    (fun i k ↦ by
      filter_upwards [hin, c.coeFn_ampLp X i k, (c.truncate R).coeFn_ampLp X i k]
        with z hz h1 h2 hzS
      rw [h1, h2, ((c.truncate_eq (hz hzS) z).2)])
  filter_upwards [heq, hfree, c.continuous_freePath hB x₀ X,
    (c.truncate R).continuous_freePath hB x₀ X] with ω h1 h2 h3 h4 t ht
  rw [h1 t]
  refine reflectPath_eq_of_eqOn reflect T h3 h4 fun s hs ↦ ?_
  obtain ⟨hd, hi⟩ := h2 s ((WithTop.coe_le_coe.mpr hs).trans ht)
  simp only [freePath, LipschitzCoeff.freePath, hd]
  funext i
  simp only [Pi.add_apply, hi i]

/-- A stopping time that is `⊤` everywhere. -/
theorem isStoppingTime_top : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun i ↦ by
  simp

include hB in
/-- **Agreement up to a stopping time.** Let `Z` solve the reflected equation with coefficients `c`
and `Z'` with coefficients `c'` (both Lipschitz on bounded sets, of linear growth), from one start,
on `[0,T]`, every null set being known at time `0`. If along `Z`, up to a stopping time `τ`, the two
drifts and the two amplitudes agree, then almost surely `Z` and `Z'` agree at every time up to
`τ`. -/
theorem eq_of_agree_until (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (c' : LocalCoeff ℱ I J)
    {Z Z' : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z)
    (hZ' : c'.IsSolution (μ := μ) (T := T) B reflect x₀ Z')
    (hagree : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
        c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω := by
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) (min (exitTime Z n ω) (exitTime Z' n ω))
  have hρ : ∀ n, IsStoppingTime ℱ (ρ n) := fun n ↦
    hτ.min ((isStoppingTime_exitTime hZ.2.1 hZ.1 n).min (isStoppingTime_exitTime hZ'.2.1 hZ'.1 n))
  have h : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ n ω → Z t ω = Z' t ω := by
    intro n
    refine LipschitzCoeff.eq_of_agree_until_of_until hB (hρ n) hnull reflect (c.truncate n)
      (c'.truncate n)
      (c.isSolutionUntil_truncate hB reflect hZ n (hρ n)
        fun ω ↦ (min_le_right _ _).trans (min_le_left _ _))
      (c'.isSolutionUntil_truncate hB reflect hZ' n (hρ n)
        fun ω ↦ (min_le_right _ _).trans (min_le_right _ _)) ?_
    filter_upwards [hagree] with ω hω s hs0 hs
    have hn := norm_le_of_le_exitTime (hZ.1 ω) hs0
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [(c.truncate_eq hn (s, ω)).1, (c'.truncate_eq hn (s, ω)).1, (c.truncate_eq hn (s, ω)).2,
      (c'.truncate_eq hn (s, ω)).2]
    exact hω s hs0 (hs.trans (min_le_left _ _))
  filter_upwards [ae_all_iff.mpr h] with ω hω t ht
  obtain ⟨n, hn, hn'⟩ := ((eventually_lt_exitTime (hZ.1 ω) t).and
    (eventually_lt_exitTime (hZ'.1 ω) t)).exists
  exact hω n t (le_min ht (le_min hn.le hn'.le))

include hB in
/-- **The reflected equation, untruncated, as one process.** For coefficients Lipschitz only on
bounded sets and of at most linear growth (C1), every null set known at time `0` and a start known
at time `0` and in `L²`, the reflected equation has a solution `X` on `[0,T]`, the truncated
solutions patched where they settle; every solution is almost surely equal to `X` at all times; and
the squared running maximum of `X` up to `T` has mean at most the moment constant
`(3 lip² E‖x₀‖² + 6 lip² K² (T + 4|I||J|) T) exp(6 lip² K² (T + 4|I||J|) T)`, `lip` the
reflection's constant. -/
theorem exists_unique_solution (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → I → ℝ, c.IsSolution (μ := μ) (T := T) B reflect x₀ X ∧
      (∀ X', c.IsSolution (μ := μ) (T := T) B reflect x₀ X' → ∀ᵐ ω ∂μ, ∀ t, X' t ω = X t ω) ∧
      ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ c.momentConst reflect μ T x₀ := by
  classical
  obtain ⟨Z, hZ, -, hstop, -, hcons, -, hfin, hsome⟩ :=
    c.localisation (T := T) hB reflect hnull hx₀ hx₀2
  -- the event where the truncations settle
  set G : Set Ω := {ω | (∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω) ∧
    (∀ n m : ℕ, n ≤ m → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω → Z n t ω = Z m t ω) ∧
    ∀ (n : ℕ) (t : ℝ≥0), Z n t ω = Z n (min t T) ω}
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    have hc' : ∀ n m : ℕ, ∀ᵐ ω ∂μ, n ≤ m → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
        Z n t ω = Z m t ω := fun n m ↦ by
      by_cases hnm : n ≤ m
      · filter_upwards [hcons n m hnm] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h ↦ absurd h hnm
    have hfr : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Z n t ω = Z n (min t T) ω := fun n ↦ by
      obtain ⟨-, -, hm, heq⟩ := hZ n
      filter_upwards [heq] with ω hω t
      rw [hω t, hω (min t T)]
      exact (reflectPath_min reflect T _ t).symm
    filter_upwards [hsome, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hc' n), ae_all_iff.mpr hfr]
      with ω h1 h2 h3
    exact ⟨h1, fun n m hnm ↦ h2 n m hnm, h3⟩
  have hG0 : MeasurableSet[ℱ 0] G := (hnull _ (ae_iff.mp hGae)).of_compl
  -- on `G`, the truncations settle from any radius whose solution does not exit by `T`
  have hstab : ∀ ω ∈ G, ∀ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω →
      ∀ m, n ≤ m → ∀ t, Z m t ω = Z n t ω := by
    intro ω hω n hn m hnm t
    rw [hω.2.2 m t, hω.2.2 n t]
    exact (hω.2.1 n m hnm _ ((WithTop.coe_le_coe.mpr (min_le_right t T)).trans hn.le)).symm
  set X : ℝ≥0 → Ω → I → ℝ := fun t ↦ G.indicator fun ω ↦ limUnder atTop fun n ↦ Z n t ω
  have hX : ∀ ω ∈ G, ∀ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω → ∀ t, X t ω = Z n t ω := by
    intro ω hω n hn t
    simp only [X, Set.indicator_of_mem hω]
    exact (tendsto_atTop_of_eventually_const fun m hm ↦ hstab ω hω n hn m hm t).limUnder_eq
  have hXn : ∀ ω ∈ G, ∀ (n : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
      X t ω = Z n t ω := by
    intro ω hω n t ht
    obtain ⟨n₀, hn₀⟩ := hω.1
    rw [hX ω hω n₀ hn₀ t]
    rcases le_total n n₀ with h | h
    · exact (hω.2.1 n n₀ h t ht).symm
    · exact (hstab ω hω n₀ hn₀ n h t).symm
  -- continuity and adaptedness
  have hXc : ∀ ω, Continuous fun t ↦ X t ω := by
    intro ω
    by_cases hω : ω ∈ G
    · obtain ⟨n₀, hn₀⟩ := hω.1
      have he : (fun t ↦ X t ω) = fun t ↦ Z n₀ t ω := funext (hX ω hω n₀ hn₀)
      rw [he]
      exact (hZ n₀).1 ω
    · have he : (fun t ↦ X t ω) = fun _ ↦ 0 := funext fun t ↦ by
        simp only [X, Set.indicator_of_notMem hω]
      rw [he]
      exact continuous_const
  have hXa : StronglyAdapted ℱ X := fun t ↦ by
    have h := fun n ↦ (hZ n).2.1 t
    have hG : MeasurableSet[ℱ t] G := ℱ.mono zero_le _ hG0
    let : MeasurableSpace Ω := ℱ t
    exact (StronglyMeasurable.limUnder h).indicator hG
  have hXp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ X z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hXa fun ω _ ↦ (hXc ω).continuousWithinAt
  -- the moment bound, by Fatou
  have hmom : ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ c.momentConst reflect μ T x₀ := by
    have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2) μ := fun n ↦
      (aemeasurable_iSup_le (fun t ↦ (((hZ n).2.1 t).mono (ℱ.le t)).measurable.enorm)
        (Eventually.of_forall (hZ n).1) T).pow_const 2
    calc ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ
        = ∫⁻ ω, liminf (fun n : ℕ ↦ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae] with ω hω
          obtain ⟨n₀, hn₀⟩ := hω.1
          refine (Tendsto.liminf_eq
            (tendsto_atTop_of_eventually_const (i₀ := n₀) fun m hm ↦ ?_)).symm
          simp only [hX ω hω n₀ hn₀, hstab ω hω n₀ hn₀ m hm]
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2 ∂μ) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ c.momentConst reflect μ T x₀ := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          exact (c.truncate n).moment_bound_growth hB reflect hx₀ hx₀2
            (c.truncate_drift_growth n) (c.truncate_amp_growth n) (hZ n)
  -- the state is in the integrand space
  have hXm : MemLp (fun z : ℝ≥0 × Ω ↦ X z.1 z.2) 2 (predMeasure ℱ μ T) := by
    have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ₑ ^ 2 := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hXp.measurable.enorm.pow_const 2
    refine memLp_two_of_lintegral hXp.aestronglyMeasurable ?_
    rw [lintegral_predMeasure_cutSet, lintegral_cutSet' hg]
    have hbound : ∀ u ∈ Set.Ioc 0 (min T T), ∫⁻ ω, ‖X u ω‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ := fun u hu ↦
      lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le
        (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖X t ω‖ₑ) u (hu.2.trans (min_le_left T T))) 2
    calc ∫⁻ u in Set.Ioc 0 (min T T), ∫⁻ ω, ‖X u ω‖ₑ ^ 2 ∂μ ∂timeMeasure
        ≤ ∫⁻ _ in Set.Ioc 0 (min T T), ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ∂timeMeasure :=
          setLIntegral_mono' measurableSet_Ioc hbound
      _ < ∞ := by
          rw [setLIntegral_const, timeMeasure_Ioc_zero]
          exact ENNReal.mul_lt_top (hmom.trans_lt hfin) ENNReal.coe_lt_top
  set Xc := hXm.toLp _
  -- where the radius-`n` solution does not exit by `T`, it is the reflected path at `X`
  have hsol : ∀ n : ℕ, ∀ᵐ ω ∂μ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω →
      ∀ t, Z n t ω = c.solPath B reflect x₀ Xc t ω := by
    intro n
    obtain ⟨hc, -, hm, heq⟩ := hZ n
    set Y := hm.toLp _
    have hYm := (Lp.stronglyMeasurable Y).measurable
    have hXYp : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet (exitTime (Z n) n) →
        X z.1 z.2 = Z n z.1 z.2 :=
      ae_predMeasure_of_ae_all hnull (by filter_upwards [hGae] with ω hω s hs using hXn ω hω n s hs)
    have hin : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet (exitTime (Z n) n) →
        Y z = Z n z.1 z.2 ∧ Xc z = Z n z.1 z.2 ∧ ‖Z n z.1 z.2‖ ≤ (n : ℝ≥0) := by
      filter_upwards [hm.coeFn_toLp, hXm.coeFn_toLp, hXYp, ae_pos_predMeasure T]
        with z h1 h2 h3 h4 hz
      exact ⟨h1, h2.trans (h3 hz), norm_le_of_le_exitTime (hc z.2) h4 hz⟩
    have hfree := driftPath_itoVec_eq_until hB (hstop n)
      ((c.truncate n).stronglyMeasurable_drift hYm)
      (c.stronglyMeasurable_drift (Lp.stronglyMeasurable Xc).measurable)
      (f := (c.truncate n).ampLp Y) (f' := c.ampLp Xc)
      (by
        filter_upwards [hin] with z hz hzS
        obtain ⟨h1, h2, h3⟩ := hz hzS
        rw [h1, h2, (c.truncate_eq h3 z).1])
      (fun i k ↦ by
        filter_upwards [hin, (c.truncate n).coeFn_ampLp Y i k, c.coeFn_ampLp Xc i k]
          with z hz h1 h2 hzS
        obtain ⟨h3, h4, h5⟩ := hz hzS
        rw [h1, h2, h3, h4, (c.truncate_eq h5 z).2])
    filter_upwards [heq, hfree, (c.truncate n).continuous_freePath hB x₀ Y,
      c.continuous_freePath hB x₀ Xc] with ω h1 h2 h3 h4 hT t
    rw [h1 t]
    simp only [LipschitzCoeff.solPath, solPath]
    rw [← reflectPath_min, ← reflectPath_min reflect T (fun s ↦ c.freePath B x₀ Xc s ω)]
    refine reflectPath_eq_of_eqOn reflect T h3 h4 fun s hs ↦ ?_
    obtain ⟨hd, hi⟩ := h2 s ((WithTop.coe_le_coe.mpr (hs.trans (min_le_right t T))).trans hT.le)
    simp only [LipschitzCoeff.freePath, freePath, hd]
    funext i
    simp only [Pi.add_apply, hi i]
  have hXs : c.IsSolution (μ := μ) (T := T) B reflect x₀ X := by
    refine ⟨hXc, hXa, hXm, ?_⟩
    filter_upwards [hGae, ae_all_iff.mpr hsol] with ω hω h t
    obtain ⟨n₀, hn₀⟩ := hω.1
    rw [hX ω hω n₀ hn₀ t]
    exact h n₀ hn₀ t
  refine ⟨X, hXs, fun X' hX' ↦ ?_, hmom⟩
  filter_upwards [c.eq_of_agree_until hB reflect hnull isStoppingTime_top c hX' hXs
    (Eventually.of_forall fun _ _ _ _ ↦ ⟨rfl, rfl⟩)] with ω hω t
  exact hω t le_top

/-! ### Restarts at a stopping time -/

variable {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure μ] in
open Classical in
/-- **Coefficients switched at a stopping time**: `c₀` on `[0, τ]` and `c₁` after `τ`. The
coefficients after `τ` may read what is known at `τ`, so long as they are predictable. -/
def switchAt (c₀ c₁ : LocalCoeff ℱ I J) (hτ : IsStoppingTime ℱ τ) : LocalCoeff ℱ I J where
  drift z x := if z ∈ stopSet τ then c₀.drift z x else c₁.drift z x
  amp z x := if z ∈ stopSet τ then c₀.amp z x else c₁.amp z x
  drift_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c₀.drift_meas x).piecewise (measurableSet_stopSet hτ) (c₁.drift_meas x)
  amp_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c₀.amp_meas x).piecewise (measurableSet_stopSet hτ) (c₁.amp_meas x)
  lip R := max (c₀.lip R) (c₁.lip R)
  drift_lip R z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.drift_lip R z).weaken (le_max_left _ _)
    · simpa [h] using (c₁.drift_lip R z).weaken (le_max_right _ _)
  amp_lip R z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.amp_lip R z).weaken (le_max_left _ _)
    · simpa [h] using (c₁.amp_lip R z).weaken (le_max_right _ _)
  K := max c₀.K c₁.K
  drift_growth z x := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.drift_growth z x).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_left c₀.K c₁.K)) (by positivity))
    · simpa [h] using (c₁.drift_growth z x).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right c₀.K c₁.K)) (by positivity))
  amp_growth z x := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.amp_growth z x).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_left c₀.K c₁.K)) (by positivity))
    · simpa [h] using (c₁.amp_growth z x).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right c₀.K c₁.K)) (by positivity))

include hB in
/-- **The solution continued from a stopping time.** With coefficients `c₀` up to a stopping time
`τ` and `c₁` after it (both Lipschitz on bounded sets, of linear growth), every null set known at
time `0` and a start known at time `0` and in `L²`, the reflected equation has a solution `X` on
`[0,T]`, unique almost surely at all times; and `X` agrees, almost surely at all times up to `τ`,
with any solution for `c₀` alone. Switching again at a later stopping time is the same statement
with `switchAt c₀ c₁ hτ` in place of `c₀`. -/
theorem exists_unique_solution_switchAt (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) (c₀ c₁ : LocalCoeff ℱ I J)
    (hτ : IsStoppingTime ℱ τ) :
    ∃ X : ℝ≥0 → Ω → I → ℝ, (c₀.switchAt c₁ hτ).IsSolution (μ := μ) (T := T) B reflect x₀ X ∧
      (∀ X', (c₀.switchAt c₁ hτ).IsSolution (μ := μ) (T := T) B reflect x₀ X' →
        ∀ᵐ ω ∂μ, ∀ t, X' t ω = X t ω) ∧
      ∀ X₀, c₀.IsSolution (μ := μ) (T := T) B reflect x₀ X₀ →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω = X₀ t ω := by
  obtain ⟨X, hX, huniq, -⟩ :=
    (c₀.switchAt c₁ hτ).exists_unique_solution (T := T) hB reflect hnull hx₀ hx₀2
  refine ⟨X, hX, huniq, fun X₀ hX₀ ↦ ?_⟩
  refine (c₀.switchAt c₁ hτ).eq_of_agree_until hB reflect hnull hτ c₀ hX hX₀
    (Eventually.of_forall fun ω s _ hs ↦ ?_)
  have hm : (s, ω) ∈ stopSet τ := hs
  simp [switchAt, hm]

end LocalCoeff

end ItoFiltration

end
end MindFormal
