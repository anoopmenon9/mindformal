import MindFormal.Tools.ReflectedProcess
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

/-!
Noise that depends on the state, as a case of the noise interface. Its data: one filtration
carrying finitely many Brownian sources, with every null set known at time `0`; a drift and an
amplitude that may read the time, the sample and the state, Lipschitz on bounded sets and of linear
growth (`EQUATIONS.md`, C1); a reflection (at the floor, or at declared floors and caps); a start
known at time `0` and in `L²`; a horizon `T`; a radius `R > 0`; and an allowance positive at
positive levels. The state is the unique solution of the reflected equation (`ReflectedProcess`),
and the driver is the noise it carries, `ξᵢ = Σₖ ∫₀^{t∧T} σᵢₖ(s, X_s) dBᵏ`; a row whose amplitude
is identically zero drives nothing, on every path. The driver meets `NoiseDriver`: its paths are
continuous almost surely and zero at time `0`, each coordinate is adapted, and it strays beyond its
allowance by time `H` with chance at most `M/R² + Σᵢ H |J| K² (1 + R)² / allow(a)ᵢ²`. Either the
state leaves the ball of radius `R` by `T`, with chance at most `M/R²` (`M` the moment constant),
or up to `T` the driver is the integral stopped at that exit, whose integrand is at most
`K (1 + R)` (the stray bound of `ItoBounds`). The failure is a function of the horizon and the
levels alone. Almost surely at all times the state is the reflection of the start plus its drift
integral plus the driver, so a run driven by this driver with this drift is the state; and the
native events read from the state are stopping times.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The continuous version of the vector integral of zero integrands is zero, almost surely at all
times. -/
theorem itoVecCont_eq_zero [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) {f : J → Lp ℝ 2 (predMeasure ℱ μ T)} (hf : ∀ k, f k = 0) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T f t ω = 0 := by
  refine ae_forall_eq_of_continuous (Y := fun _ _ ↦ (0 : ℝ)) (itoVecCont_spec hB T f).1
    (Eventually.of_forall fun _ ↦ continuous_const) fun t ↦ ?_
  filter_upwards [(itoVecCont_spec hB T f).2.2.2 t, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
  rw [h1]
  simp only [hf, map_zero, h2, Pi.zero_apply, Finset.sum_const_zero]

/-- The continuous version of the vector integral is frozen after the horizon. -/
theorem itoVecCont_min [Fintype J] [IsFiniteMeasure μ] (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (u : ℝ≥0) (ω : Ω) :
    itoVecCont B T f (min u T) ω = itoVecCont B T f u ω := by
  simp only [itoVecCont, itoCont_min]

omit mΩ in
/-- A time stopped after the horizon reads the horizon alike. -/
theorem min_stopTime {x : WithTop ℝ≥0} {T : ℝ≥0} (hx : (T : WithTop ℝ≥0) < x) (t : ℝ≥0) :
    min (stopTime x t) T = min t T := by
  induction x using WithTop.recTopCoe with
  | top => rw [stopTime_of_le le_top]
  | coe r =>
    have hr : T ≤ r := (WithTop.coe_lt_coe.mp hx).le
    rw [stopTime, ← WithTop.coe_min]
    change min (min t r) T = min t T
    rw [min_assoc, min_eq_right hr]

/-- **Noise that depends on the state**: the data of the case. -/
structure StateNoise (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I]
    [Fintype J] where
  probability : IsProbabilityMeasure μ
  /-- The Brownian sources. -/
  sources : J → ℝ≥0 → Ω → ℝ
  brownian : BrownianFiltration μ ℱ sources
  null : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s
  /-- The drift and the amplitude, Lipschitz on bounded sets and of linear growth. -/
  coeff : LocalCoeff ℱ I J
  /-- The reflection: at the floor, or at declared floors and caps. -/
  reflect : PathReflection I
  start : Ω → I → ℝ
  start_measurable : StronglyMeasurable[ℱ 0] start
  start_sq : MemLp start 2 μ
  /-- The horizon of the equation. -/
  horizon : ℝ≥0
  /-- The radius of the stray bound. -/
  radius : ℝ≥0
  radius_pos : 0 < radius
  /-- The allowance of each coordinate at given source levels. -/
  allow : (J → ℝ) → I → ℝ
  allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i

namespace StateNoise

variable {I : Type*} [Fintype I] [Fintype J] (S : StateNoise μ ℱ I J)

theorem exists_state :
    haveI := S.probability
    ∃ X : ℝ≥0 → Ω → I → ℝ,
      S.coeff.IsSolution (μ := μ) (T := S.horizon) S.sources S.reflect S.start X ∧
      (∀ X', S.coeff.IsSolution (μ := μ) (T := S.horizon) S.sources S.reflect S.start X' →
        ∀ᵐ ω ∂μ, ∀ t, X' t ω = X t ω) ∧
      ∫⁻ ω, (⨆ t ≤ S.horizon, ‖X t ω‖ₑ) ^ 2 ∂μ
        ≤ S.coeff.momentConst S.reflect μ S.horizon S.start :=
  haveI := S.probability
  S.coeff.exists_unique_solution S.brownian S.reflect S.null S.start_measurable S.start_sq

/-- **The state**: the unique solution of the reflected equation. -/
def state : ℝ≥0 → Ω → I → ℝ := S.exists_state.choose

/-- The state solves the reflected equation, every solution is almost surely the state at all
times, and its squared running maximum up to the horizon has mean at most the moment constant. -/
theorem state_spec [IsProbabilityMeasure μ] :
    S.coeff.IsSolution (μ := μ) (T := S.horizon) S.sources S.reflect S.start S.state ∧
      (∀ X', S.coeff.IsSolution (μ := μ) (T := S.horizon) S.sources S.reflect S.start X' →
        ∀ᵐ ω ∂μ, ∀ t, X' t ω = S.state t ω) ∧
      ∫⁻ ω, (⨆ t ≤ S.horizon, ‖S.state t ω‖ₑ) ^ 2 ∂μ
        ≤ S.coeff.momentConst S.reflect μ S.horizon S.start :=
  S.exists_state.choose_spec

theorem memLp_state :
    MemLp (fun z : ℝ≥0 × Ω ↦ S.state z.1 z.2) 2 (predMeasure ℱ μ S.horizon) :=
  haveI := S.probability
  S.state_spec.1.2.2.fst

/-- The state's class in the integrand space. -/
def stateLp : Lp (I → ℝ) 2 (predMeasure ℱ μ S.horizon) := S.memLp_state.toLp _

open Classical in
/-- **The driver**: coordinate `i` is the continuous version of `Σₖ ∫₀^{t∧T} σᵢₖ(s, X_s) dBᵏ`, the
amplitude read at the state; a row whose amplitude is identically zero drives nothing. -/
def driverPath (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  haveI := S.probability
  if ∀ z x k, S.coeff.amp z x i k = 0 then 0
  else itoVecCont S.sources S.horizon (S.coeff.ampLp S.stateLp i) t ω

/-- A row whose amplitude is identically zero drives nothing, on every path. -/
theorem driverPath_of_amp_zero {i : I} (hi : ∀ z x k, S.coeff.amp z x i k = 0) (t : ℝ≥0)
    (ω : Ω) : S.driverPath t ω i = 0 := by
  simp only [driverPath, hi, implies_true, ↓reduceIte]

/-- Almost surely at all times, the driver is the vector integral of the amplitude at the state. -/
theorem driverPath_ae [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ t i, S.driverPath t ω i
      = itoVecCont S.sources S.horizon (S.coeff.ampLp S.stateLp i) t ω := by
  have h : ∀ i, ∀ᵐ ω ∂μ, ∀ t, S.driverPath t ω i
      = itoVecCont S.sources S.horizon (S.coeff.ampLp S.stateLp i) t ω := by
    intro i
    by_cases hi : ∀ z x k, S.coeff.amp z x i k = 0
    · have hz : ∀ k, S.coeff.ampLp S.stateLp i k = 0 := fun k ↦ by
        refine Lp.ext ?_
        filter_upwards [S.coeff.coeFn_ampLp S.stateLp i k,
          Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ S.horizon)] with z h1 h2
        rw [h1, h2, hi]
        rfl
      filter_upwards [itoVecCont_eq_zero S.brownian S.horizon hz] with ω hω t
      rw [hω t, S.driverPath_of_amp_zero hi]
    · exact Eventually.of_forall fun ω t ↦ by simp only [driverPath, hi, ↓reduceIte]
  filter_upwards [ae_all_iff.mpr h] with ω hω t i using hω i t

/-- **The state is the reflection of its start, its drift integral and the driver**, almost surely
at all times: a run driven by this driver with this drift is the state. -/
theorem state_eq_reflectPath [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ t, S.state t ω = reflectPath S.reflect S.horizon (fun s ↦ S.start ω
      + driftPath (fun z ↦ S.coeff.drift z (S.state z.1 z.2)) S.horizon s ω
      + S.driverPath s ω) t := by
  obtain ⟨⟨hc, ha, hm, heq⟩, -, -⟩ := S.state_spec
  have heq' : ∀ᵐ ω ∂μ, ∀ t, S.state t ω
      = S.coeff.solPath S.sources S.reflect S.start S.stateLp t ω := heq
  have hXp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ S.state z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous ha fun ω _ ↦ (hc ω).continuousWithinAt
  have hβ := S.coeff.stronglyMeasurable_drift (Lp.stronglyMeasurable S.stateLp).measurable
  have hβ' := S.coeff.stronglyMeasurable_drift hXp.measurable
  have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
      S.coeff.drift z (S.stateLp z) = S.coeff.drift z (S.state z.1 z.2)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hβ.measurableSet_eq_fun hβ'
  have hsec := ae_ae_of_ae_predMeasure hP (by
    filter_upwards [S.memLp_state.coeFn_toLp] with z hz
    change S.coeff.drift z (S.memLp_state.toLp _ z) = _
    rw [hz])
  filter_upwards [heq', hsec, S.driverPath_ae] with ω h1 h2 h3 t
  rw [h1 t]
  have hd : ∀ s, driftPath (fun z ↦ S.coeff.drift z (S.stateLp z)) S.horizon s ω
      = driftPath (fun z ↦ S.coeff.drift z (S.state z.1 z.2)) S.horizon s ω := fun s ↦ by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h2] with u hu huI
    exact hu ⟨huI.1, huI.2.trans (min_le_right _ _)⟩
  simp only [LocalCoeff.solPath, LocalCoeff.freePath, hd]
  congr 2
  funext s
  congr 1
  funext i
  exact (h3 s i).symm

/-- The chance that the state leaves the ball of radius `R` by the horizon is at most `M/R²`. -/
theorem exit_le [IsProbabilityMeasure μ] :
    μ.real {ω | exitTime S.state S.radius ω ≤ S.horizon}
      ≤ (S.coeff.momentConst S.reflect μ S.horizon S.start).toReal / (S.radius : ℝ) ^ 2 := by
  obtain ⟨⟨hc, ha, -, -⟩, -, hmom⟩ := S.state_spec
  have hfin : S.coeff.momentConst S.reflect μ S.horizon S.start < ∞ :=
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lintegral_sq_lt_top S.start_sq), ENNReal.coe_lt_top⟩) ENNReal.ofReal_lt_top
  set E := {ω | (S.radius : ℝ≥0∞) ^ 2 ≤ (⨆ t ≤ S.horizon, ‖S.state t ω‖ₑ) ^ 2}
  have hsub : {ω | exitTime S.state S.radius ω ≤ S.horizon} ⊆ E := by
    intro ω hω
    obtain ⟨s, hs, hR⟩ := (exitTime_le_iff (hc ω) S.horizon).mp hω
    refine pow_le_pow_left₀ zero_le ((?_ : (S.radius : ℝ≥0∞) ≤ ‖S.state s ω‖ₑ).trans
      (le_iSup₂ (f := fun t (_ : t ≤ S.horizon) ↦ ‖S.state t ω‖ₑ) s hs)) 2
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hR
  have hae : AEMeasurable (fun ω ↦ (⨆ t ≤ S.horizon, ‖S.state t ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le (fun t ↦ ((ha t).mono (ℱ.le t)).measurable.enorm)
      (Eventually.of_forall hc) S.horizon).pow_const 2
  have hE : (S.radius : ℝ≥0∞) ^ 2 * μ E ≤ S.coeff.momentConst S.reflect μ S.horizon S.start :=
    (mul_meas_ge_le_lintegral₀ hae _).trans hmom
  have hEr : (S.radius : ℝ) ^ 2 * μ.real E
      ≤ (S.coeff.momentConst S.reflect μ S.horizon S.start).toReal := by
    have h := ENNReal.toReal_mono hfin.ne hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at h
  have hR : (0 : ℝ) < (S.radius : ℝ) ^ 2 := by
    have := S.radius_pos
    positivity
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [le_div_iff₀ hR, mul_comm]
  exact hEr

/-- **The stray bound for linear-growth amplitudes.** At positive levels `a`, the driver leaves its
allowance by time `H` with chance at most `M/R² + Σᵢ H |J| K² (1 + R)² / allow(a)ᵢ²`. -/
theorem stray [IsProbabilityMeasure μ] (H : ℝ≥0) (a : J → ℝ) (ha : ∀ j, 0 < a j) :
    μ.real {ω | ¬ ∀ t, t ≤ H → ∀ i, |S.driverPath t ω i| ≤ S.allow a i}
      ≤ (S.coeff.momentConst S.reflect μ S.horizon S.start).toReal / (S.radius : ℝ) ^ 2
        + ∑ i, H * (Fintype.card J * (S.coeff.K * (1 + S.radius)) ^ 2) / S.allow a i ^ 2 := by
  obtain ⟨⟨hc, hadp, -, -⟩, -, -⟩ := S.state_spec
  set T := S.horizon
  set R := S.radius
  set τ := exitTime S.state R
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTime hadp hc R
  have hS := measurableSet_stopSet hτ
  set f : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦
    restrictPred (stopSet τ) hS (S.coeff.ampLp S.stateLp i k)
  set σ : I → ℝ := fun _ ↦ Real.sqrt (Fintype.card J) * (S.coeff.K * (1 + R))
  have hKR : 0 ≤ (S.coeff.K : ℝ) * (1 + R) := by positivity
  have hσ : ∀ i, σ i ^ 2 = Fintype.card J * (S.coeff.K * (1 + R)) ^ 2 := fun i ↦ by
    simp only [σ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  -- the stopped integrand is at most `K (1 + R)`
  have hf : ∀ i, ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f i k z) ^ 2 ≤ σ i ^ 2 := by
    intro i
    filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS (S.coeff.ampLp S.stateLp i k),
      ae_all_iff.mpr fun k ↦ S.coeff.coeFn_ampLp S.stateLp i k,
      S.memLp_state.coeFn_toLp, ae_pos_predMeasure T] with z h1 h2 h3 h4
    have hk : ∀ k, (f i k z) ^ 2 ≤ ((S.coeff.K : ℝ) * (1 + R)) ^ 2 := by
      intro k
      change (indicatorCLM (stopSet τ) hS (S.coeff.ampLp S.stateLp i k) : _ → ℝ) z ^ 2 ≤ _
      rw [h1 k]
      by_cases hz : z ∈ stopSet τ
      · rw [Set.indicator_of_mem hz, h2 k]
        have hX : ‖S.stateLp z‖ ≤ R := by
          change ‖S.memLp_state.toLp _ z‖ ≤ R
          rw [h3]
          exact norm_le_of_le_exitTime (hc z.2) h4 hz
        have h1R : 1 + ‖S.stateLp z‖ ≤ 1 + (R : ℝ) := by linarith
        have hb := (S.coeff.abs_amp_le z (S.stateLp z) i k).trans
          (mul_le_mul_of_nonneg_left h1R S.coeff.K.coe_nonneg)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      · rw [Set.indicator_of_notMem hz, sq, mul_zero]
        positivity
    calc ∑ k, (f i k z) ^ 2 ≤ ∑ _k : J, ((S.coeff.K : ℝ) * (1 + R)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hk k
      _ = σ i ^ 2 := by
          rw [hσ i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := itoVecCont_stray_coords S.brownian T f hf H (S.allow_pos a ha)
  -- before the exit, the driver is the stopped integral
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ¬ ∀ t, t ≤ H → ∀ i, |S.driverPath t ω i| ≤ S.allow a i} →
      ω ∈ {ω | τ ω ≤ T} ∪
        {ω | ¬ ∀ t, t ≤ H → ∀ i, |itoVecCont S.sources T (f i) t ω| ≤ S.allow a i} := by
    filter_upwards [S.driverPath_ae, ae_all_iff.mpr fun i ↦
      itoVecCont_stopSet S.brownian T (S.coeff.ampLp S.stateLp i) hτ] with ω h1 h2 hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hcon hω
    obtain ⟨hT, hall⟩ := hcon
    refine hω fun t ht i ↦ ?_
    have e := h2 i t
    change itoVecCont S.sources T (f i) t ω
      = itoVecCont S.sources T (S.coeff.ampLp S.stateLp i) (stopTime (τ ω) t) ω at e
    rw [h1 t i, ← itoVecCont_min, ← min_stopTime hT t, itoVecCont_min, ← e]
    exact hall t ht i
  calc μ.real {ω | ¬ ∀ t, t ≤ H → ∀ i, |S.driverPath t ω i| ≤ S.allow a i}
      ≤ μ.real ({ω | τ ω ≤ T} ∪
          {ω | ¬ ∀ t, t ≤ H → ∀ i, |itoVecCont S.sources T (f i) t ω| ≤ S.allow a i}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real {ω | τ ω ≤ T} +
          μ.real {ω | ¬ ∀ t, t ≤ H → ∀ i, |itoVecCont S.sources T (f i) t ω| ≤ S.allow a i} :=
        measureReal_union_le _ _
    _ ≤ _ := by
        refine add_le_add S.exit_le (h1.trans (le_of_eq ?_))
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hσ i]

/-- **The state-dependent driver meets the noise interface**: continuous almost surely, zero at
time `0`, adapted in each coordinate, with the stray bound for linear-growth amplitudes, whose
failure is a function of the horizon and the levels alone. -/
def driver : NoiseDriver μ ℱ I J where
  path := S.driverPath
  continuous := by
    have := S.probability
    filter_upwards [S.driverPath_ae, ae_all_iff.mpr fun i ↦
      (itoVecCont_spec S.brownian S.horizon (S.coeff.ampLp S.stateLp i)).1] with ω h1 h2
    have he : (fun t ↦ S.driverPath t ω) = fun t i ↦
        itoVecCont S.sources S.horizon (S.coeff.ampLp S.stateLp i) t ω :=
      funext fun t ↦ funext fun i ↦ h1 t i
    rw [he]
    exact continuous_pi h2
  zero := Eventually.of_forall fun ω ↦ funext fun i ↦ by
    have := S.probability
    unfold driverPath
    split_ifs
    · rfl
    · exact (itoVecCont_spec S.brownian S.horizon (S.coeff.ampLp S.stateLp i)).2.1 ω
  adapted i t := by
    have := S.probability
    unfold driverPath
    split_ifs
    · exact stronglyMeasurable_const
    · exact (itoVecCont_spec S.brownian S.horizon (S.coeff.ampLp S.stateLp i)).2.2.1 t
  allow := S.allow
  failure H a := (S.coeff.momentConst S.reflect μ S.horizon S.start).toReal / (S.radius : ℝ) ^ 2
    + ∑ i, H * (Fintype.card J * (S.coeff.K * (1 + S.radius)) ^ 2) / S.allow a i ^ 2
  stray H a ha := S.stray H a ha

/-- **Native events of the state are stopping times**: for guards read from the state through
continuous maps, every event of the native schedule with any pause. -/
theorem isStoppingTime_nativeEvent [IsProbabilityMeasure μ] {ι : Type*} [Finite ι]
    {g : ι → (I → ℝ) → ℝ} (hg : ∀ i, Continuous (g i)) (pause : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ (nativeEvent (fun t ω i ↦ g i (S.state t ω)) pause n) := by
  obtain ⟨⟨hc, ha, -, -⟩, -, -⟩ := S.state_spec
  exact MindFormal.isStoppingTime_nativeEvent (fun i t ↦ (hg i).comp_stronglyMeasurable (ha t))
    (fun ω i ↦ (hg i).comp (hc ω)) pause n

end StateNoise

/-- **The state-dependent case of noise**: its data are `StateNoise`, its driver the noise the
state carries. -/
abbrev stateCase (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J] : NoiseCase Ω I J where
  Data μ ℱ := StateNoise μ ℱ I J
  driver S := S.driver

end ItoFiltration

end
end MindFormal
