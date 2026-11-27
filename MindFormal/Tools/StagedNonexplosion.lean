import MindFormal.Tools.StateNoise
import MindFormal.Tools.Corridor
import MindFormal.Tools.PredictableVersion
import MindFormal.Tools.IntervalReflection
set_option linter.style.header false

/-!
**Nonexplosion by stages**, for noise that depends on the state: 02.12's Claim route, with Doob's
inequality and Grönwall's in place of Itô's formula. The coordinates split into a base block (for
the mind, the activities and the traces) and the rest. The base block's drift grows at most
linearly in the base block alone and its amplitude is bounded; given a bound on the base block, the
whole drift and amplitude grow at most linearly. Then, for any family of state-dependent equations
reflected by one reflection that bounds each coordinate by `c` times its running maximum (declared
floors and caps, the zero floor among them, with `c = 4`), sharing a start and these constants (as
truncations of one coefficient at growing radii do), the chance that the state reaches the radius
`R` by the horizon tends to zero as `R` grows.

Stage one is pathwise: the reflection at most multiplies each coordinate's running maximum by `c`,
so the base block's running maximum `g` satisfies `g(t) ≤ c(|x₀| + K₁T + w) + cK₁ ∫₀ᵗ g`, where `w`
bounds the base block's noise, and Grönwall's inequality gives `g ≤ c(|x₀| + K₁T + w) e^{cK₁T}`; the
start and the noise (Doob, at the bounded base amplitude) are large only with small chance, whatever
the radius. Stage two clamps the base block at a level `A`: the clamped coefficients grow linearly
with a constant depending on `A` alone, so the clamped state's squared running maximum has a mean
bound independent of the radius, and it is the state until the base block reaches `A`.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-! ### The base block -/

section Base

variable {I B : Type*} [Fintype I] [Fintype B]

/-- The base block of a vector. -/
def baseOf (p : B → I) (x : I → ℝ) : B → ℝ := fun j ↦ x (p j)

theorem norm_baseOf_le (p : B → I) (x : I → ℝ) : ‖baseOf p x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ norm_le_pi_norm x (p j)

omit [Fintype I] in
theorem abs_baseOf_le (p : B → I) (x : I → ℝ) (j : B) : |x (p j)| ≤ ‖baseOf p x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (baseOf p x) j

open Classical in
/-- The base block clamped to `[-A, A]`; the other coordinates unchanged. -/
def baseClamp (p : B → I) (A : ℝ≥0) (x : I → ℝ) : I → ℝ :=
  fun i ↦ if i ∈ Set.range p then max (-(A : ℝ)) (min A (x i)) else x i

omit [Fintype I] in
theorem abs_baseClamp_le (p : B → I) (A : ℝ≥0) (x : I → ℝ) (i : I) :
    |baseClamp p A x i| ≤ |x i| := by
  classical
  unfold baseClamp
  split_ifs
  · rw [abs_le]
    have hA := A.coe_nonneg
    constructor
    · refine le_max_of_le_right (le_min ?_ ?_)
      · linarith [abs_nonneg (x i)]
      · linarith [neg_abs_le (x i)]
    · refine max_le ?_ ((min_le_right _ _).trans (le_abs_self _))
      linarith [abs_nonneg (x i)]
  · exact le_rfl

theorem norm_baseClamp_le (p : B → I) (A : ℝ≥0) (x : I → ℝ) : ‖baseClamp p A x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_baseClamp_le p A x i).trans ((Real.norm_eq_abs _).symm.le.trans
      (norm_le_pi_norm x i))

omit [Fintype I] in
theorem norm_baseOf_baseClamp (p : B → I) (A : ℝ≥0) (x : I → ℝ) :
    ‖baseOf p (baseClamp p A x)‖ ≤ A := by
  classical
  refine (pi_norm_le_iff_of_nonneg A.coe_nonneg).mpr fun j ↦ ?_
  simp only [baseOf, baseClamp, Set.mem_range_self, ite_true, Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [A.coe_nonneg]) (min_le_left _ _)

omit [Fintype I] in
theorem baseClamp_eq {p : B → I} {A : ℝ≥0} {x : I → ℝ} (hx : ‖baseOf p x‖ ≤ A) :
    baseClamp p A x = x := by
  classical
  funext i
  unfold baseClamp
  split_ifs with hi
  · obtain ⟨j, rfl⟩ := hi
    have h := (abs_baseOf_le p x j).trans hx
    rw [abs_le] at h
    rw [min_eq_right h.2, max_eq_right h.1]
  · rfl

theorem baseClamp_lipschitz (p : B → I) (A : ℝ≥0) : LipschitzWith 1 (baseClamp p A) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
  refine le_trans ?_ (dist_le_pi_dist x y i)
  unfold baseClamp
  split_ifs
  · rw [Real.dist_eq, Real.dist_eq, max_comm, max_comm (-(A : ℝ))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_comm, min_comm (A : ℝ)]
    exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  · exact le_rfl

end Base

/-! ### Reflection, coordinate by coordinate -/

section Reflect

variable {I : Type*} [Fintype I]

/-- **A reflection bounds each coordinate by `c` times that coordinate's running maximum**: if a
continuous input's coordinate `i` stays within `δ` up to `t`, the reflected path's coordinate `i` is
within `c·δ` at `t`. -/
def PathReflection.CoordBound (R : PathReflection I) (c : ℝ) : Prop :=
  ∀ (T : ℝ≥0) {p : ℝ≥0 → I → ℝ}, Continuous p → ∀ (t : ℝ≥0) (i : I) {δ : ℝ}, 0 ≤ δ →
    (∀ s ≤ t, |p s i| ≤ δ) → |reflectPath R T p t i| ≤ c * δ

/-- **Declared floors and caps bound each coordinate by four times its running maximum**: each
coordinate is reflected on its own, four-Lipschitz, and fixes the zero path. -/
theorem Boundary.coordBound (bd : Boundary I) : bd.pathReflection.CoordBound 4 := by
  intro T p hp t i δ hδ h
  rw [reflectPath_of_continuous _ _ hp]
  change |intervalReflection (bd.lower i) (bd.upper i) (pathCoordinate (toHorizon T p hp) i)
    (horizonPoint T t)| ≤ 4 * δ
  have he := intervalReflection_error (bd.lower i) (bd.upper i)
    (pathCoordinate (toHorizon T p hp) i) 0 (horizonPoint T t) hδ fun s hs ↦ by
      change |p (Real.toNNReal s) i - 0| ≤ δ
      rw [sub_zero]
      refine h _ ?_
      have hs' : (s : ℝ) ≤ ((min t T : ℝ≥0) : ℝ) := hs
      exact (Real.toNNReal_le_iff_le_coe.mpr hs').trans (min_le_left _ _)
  rw [intervalReflection_zero _ _ (bd.lower_nonpos i) (bd.upper_nonneg i)] at he
  simp only [ContinuousMap.zero_apply, sub_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  split_ifs <;> norm_num

end Reflect

/-! ### Stage one, pathwise -/

section Pathwise

variable {I B : Type*} [Fintype I] [Fintype B]

/-- **Stage one, pathwise.** A path reflected by a reflection that bounds each coordinate by `c`
times its running maximum, whose forcing is a start, the integral of a rate and a noise path: if
the rate's base block grows at most linearly in the path's base block and the noise's base block
stays within `a` up to `T`, the path's base block stays within `c(‖x₀‖ + K₁T + a) e^{cK₁T}` up to
`T`. -/
theorem base_gronwall {R : PathReflection I} {c : ℝ} (hc : 0 ≤ c) (hR : R.CoordBound c) (p : B → I)
    (T : ℝ≥0) {K₁ a : ℝ} (hK : 0 ≤ K₁) (ha : 0 ≤ a)
    {X : ℝ≥0 → I → ℝ} (hX : Continuous X) (x₀ : I → ℝ)
    {β : ℝ≥0 → I → ℝ} (hβi : IntegrableOn β (Ioc 0 T) timeMeasure)
    (hβ : ∀ u, ‖baseOf p (β u)‖ ≤ K₁ * (1 + ‖baseOf p (X u)‖))
    {W : ℝ≥0 → I → ℝ} (hW : Continuous W) (hWa : ∀ s ≤ T, ∀ j, |W s (p j)| ≤ a)
    (hrep : ∀ t, X t = reflectPath R T
      (fun s ↦ x₀ + (∫ u in Ioc 0 (min s T), β u ∂timeMeasure) + W s) t) :
    ∀ t ≤ T, ‖baseOf p (X t)‖ ≤ c * (‖baseOf p x₀‖ + K₁ * T + a) * Real.exp (c * K₁ * T) := by
  set P : ℝ≥0 → I → ℝ := fun s ↦ x₀ + (∫ u in Ioc 0 (min s T), β u ∂timeMeasure) + W s
  have hD : Continuous fun s : ℝ≥0 ↦ ∫ u in Ioc 0 (min s T), β u ∂timeMeasure :=
    continuous_driftPath (β := fun z : ℝ≥0 × Unit ↦ β z.1) T (ω := ()) hβi
  have hP : Continuous P := (continuous_const.add hD).add hW
  have hXb : Continuous fun s ↦ baseOf p (X s) :=
    continuous_pi fun j ↦ (continuous_apply (p j)).comp hX
  set xb := toHorizon T (fun s ↦ baseOf p (X s)) hXb
  set ρ := runningPathNorm xb
  set g : ℝ → ℝ := ⇑(ContinuousMap.IccExtend T.property ρ)
  have hg : Continuous g := (ContinuousMap.IccExtend T.property ρ).continuous
  have hgval : ∀ u (hu : u ∈ Icc (0 : ℝ) T), g u = ρ ⟨u, hu⟩ := fun u hu ↦
    Set.IccExtend_of_mem T.property ρ hu
  have hgnn : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ g u := fun u hu ↦ by
    rw [hgval u hu]
    exact (runningPathNorm_ge xb _ _ le_rfl).1
  have hgX : ∀ u ∈ Icc (0 : ℝ) T, ‖baseOf p (X u.toNNReal)‖ ≤ g u := fun u hu ↦ by
    rw [hgval u hu]
    exact (runningPathNorm_ge xb ⟨u, hu⟩ ⟨u, hu⟩ le_rfl).2
  have hgi : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦ hg.intervalIntegrable c d
  -- the forcing's base block, before `T`
  have hPj : ∀ s : ℝ≥0, s ≤ T → ∀ j, |P s (p j)| ≤
      ‖baseOf p x₀‖ + K₁ * T + a + K₁ * ∫ r in (0 : ℝ)..(s : ℝ), g r := by
    intro s hs j
    have hint : IntegrableOn β (Ioc 0 s) timeMeasure := hβi.mono_set (Ioc_subset_Ioc_right hs)
    have hcoord : (∫ u in Ioc 0 (min s T), β u ∂timeMeasure) (p j)
        = ∫ r in (0 : ℝ)..(s : ℝ), β r.toNNReal (p j) := by
      rw [min_eq_left hs, ← setIntegral_Ioc_timeMeasure (fun u ↦ β u (p j)) s]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (p j)).integral_comp_comm
        hint).symm
    have hbound : ‖∫ r in (0 : ℝ)..(s : ℝ), β r.toNNReal (p j)‖ ≤
        ∫ r in (0 : ℝ)..(s : ℝ), K₁ * (1 + g r) := by
      refine intervalIntegral.norm_integral_le_of_norm_le s.coe_nonneg
        (Eventually.of_forall fun r hr ↦ ?_) ((continuous_const.add hg).const_mul K₁
          |>.intervalIntegrable _ _)
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans (by exact_mod_cast hs)⟩
      rw [Real.norm_eq_abs]
      refine (abs_baseOf_le p (β r.toNNReal) j).trans ((hβ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hgX r hrT) 1) hK
    have heval : ∫ r in (0 : ℝ)..(s : ℝ), K₁ * (1 + g r)
        = K₁ * s + K₁ * ∫ r in (0 : ℝ)..(s : ℝ), g r := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const (hgi _ _), intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one]
      ring
    have hx := abs_baseOf_le p x₀ j
    have hw := hWa s hs j
    change |x₀ (p j) + (∫ u in Ioc 0 (min s T), β u ∂timeMeasure) (p j) + W s (p j)| ≤ _
    rw [hcoord]
    have hsT : K₁ * (s : ℝ) ≤ K₁ * T := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hK
    calc |x₀ (p j) + (∫ r in (0 : ℝ)..(s : ℝ), β r.toNNReal (p j)) + W s (p j)|
        ≤ |x₀ (p j)| + ‖∫ r in (0 : ℝ)..(s : ℝ), β r.toNNReal (p j)‖ + |W s (p j)| := by
          rw [Real.norm_eq_abs]
          exact abs_add_three _ _ _
      _ ≤ ‖baseOf p x₀‖ + (K₁ * s + K₁ * ∫ r in (0 : ℝ)..(s : ℝ), g r) + a := by
          rw [← heval]
          exact add_le_add (add_le_add hx hbound) hw
      _ ≤ _ := by linarith
  -- the running maximum satisfies the integral inequality
  have hineq : ∀ t ∈ Icc (0 : ℝ) T, g t ≤ c * (‖baseOf p x₀‖ + K₁ * T + a) +
      c * K₁ * ∫ r in (0 : ℝ)..t, g r := by
    intro t ht
    have hA : 0 ≤ ‖baseOf p x₀‖ + K₁ * T + a + K₁ * ∫ r in (0 : ℝ)..t, g r := by
      have := intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun r hr ↦ hgnn r ⟨hr.1, hr.2.trans ht.2⟩)
      positivity
    rw [hgval t ht]
    refine (runningPathNorm_le xb ⟨t, ht⟩
      (A := c * (‖baseOf p x₀‖ + K₁ * T + a + K₁ * ∫ r in (0 : ℝ)..t, g r)) (mul_nonneg hc hA)
      fun s hs ↦ ?_).trans (le_of_eq (by ring))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hA)).mpr fun j ↦ ?_
    change ‖X (Real.toNNReal s) (p j)‖ ≤ _
    rw [Real.norm_eq_abs, hrep]
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr s.property.2
    have hst : (s : ℝ) ≤ t := hs
    refine hR T hP _ (p j) hA fun r hr ↦ ?_
    refine (hPj r (hr.trans hsT) j).trans ?_
    have hrt : (r : ℝ) ≤ t := ((Real.le_toNNReal_iff_coe_le s.property.1).mp hr).trans hst
    have hmono : ∫ x in (0 : ℝ)..(r : ℝ), g x ≤ ∫ x in (0 : ℝ)..t, g x :=
      intervalIntegral.integral_mono_interval le_rfl r.coe_nonneg hrt
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦
          hgnn x ⟨hx.1.le, hx.2.trans ht.2⟩)) (hgi _ _)
    linarith [mul_le_mul_of_nonneg_left hmono hK]
  have hgr := pathwise_integral_gronwall (H := (T : ℝ))
    (mul_nonneg hc (by positivity : (0 : ℝ) ≤ ‖baseOf p x₀‖ + K₁ * T + a)) (mul_nonneg hc hK) g hg
    hgnn hineq
  intro t ht
  have htT : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have h1 := hgX t htT
  rw [Real.toNNReal_coe] at h1
  refine h1.trans ((hgr t htT).trans ?_)
  have hA : 0 ≤ c * (‖baseOf p x₀‖ + K₁ * T + a) := mul_nonneg hc (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (mul_nonneg hc hK)

end Pathwise

/-! ### Stage one, in probability -/

namespace ItoFiltration

variable {Ω I J B : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [Fintype I] [Fintype J] [Fintype B]

/-- **Stage one.** For noise that depends on the state, reflected by a reflection that bounds each
coordinate by `c` times its running maximum: if the base block's drift grows at most linearly in
the base block and its amplitude is bounded by `G`, then for every level `a > 0` the chance that the
base block exceeds `c(2a + K₁T) e^{cK₁T}` by the horizon is at most the chance the start exceeds
`a`, `E‖x₀‖²/a²`, plus the stray bound of the base noise at `a`. -/
theorem StateNoise.base_exit (S : StateNoise μ ℱ I J) {c : ℝ} (hc : 0 ≤ c)
    (hR : S.reflect.CoordBound c) (p : B → I) (K₁ G : ℝ≥0)
    (h1 : ∀ z x, ‖baseOf p (S.coeff.drift z x)‖ ≤ K₁ * (1 + ‖baseOf p x‖))
    (h2 : ∀ z x j k, |S.coeff.amp z x (p j) k| ≤ G) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ S.horizon, c * (2 * a + K₁ * S.horizon) * Real.exp (c * K₁ * S.horizon)
        < ‖baseOf p (S.state t ω)‖}
      ≤ (∫⁻ ω, ‖S.start ω‖ₑ ^ 2 ∂μ).toReal / a ^ 2
        + ∑ _j : B, S.horizon * (Fintype.card J * (G : ℝ) ^ 2) / a ^ 2 := by
  have := S.probability
  obtain ⟨⟨hX, hadp, -, -⟩, -, -⟩ := S.state_spec
  set T := S.horizon
  set X := S.state
  set f : B → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun j ↦ S.coeff.ampLp S.stateLp (p j)
  set E1 := {ω | a ≤ ‖S.start ω‖}
  set E2 := {ω | ¬ ∀ t, t ≤ T → ∀ j, |itoVecCont S.sources T (f j) t ω| ≤ a}
  -- the base noise
  have hσ : ∀ j, ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f j k z) ^ 2
      ≤ (Real.sqrt (Fintype.card J) * G) ^ 2 := by
    intro j
    filter_upwards [ae_all_iff.mpr fun k ↦ S.coeff.coeFn_ampLp S.stateLp (p j) k] with z hz
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ k, (f j k z) ^ 2 ≤ ∑ _k : J, (G : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          change (S.coeff.ampLp S.stateLp (p j) k z) ^ 2 ≤ _
          rw [hz k, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h2 _ _ j k) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE2 := itoVecCont_stray_coords S.brownian T f hσ T (c := fun _ ↦ a) fun _ ↦ ha
  -- the start
  have hE1 : μ.real E1 ≤ (∫⁻ ω, ‖S.start ω‖ₑ ^ 2 ∂μ).toReal / a ^ 2 := by
    have hfin : ∫⁻ ω, ‖S.start ω‖ₑ ^ 2 ∂μ < ∞ := lintegral_sq_lt_top S.start_sq
    have hsub : E1 ⊆ {ω | ENNReal.ofReal a ^ 2 ≤ ‖S.start ω‖ₑ ^ 2} := fun ω hω ↦ by
      have h : ENNReal.ofReal a ≤ ‖S.start ω‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hω
      exact pow_le_pow_left₀ zero_le h 2
    have hae : AEMeasurable (fun ω ↦ ‖S.start ω‖ₑ ^ 2) μ :=
      (S.start_measurable.mono (ℱ.le 0)).measurable.enorm.pow_const 2 |>.aemeasurable
    have hm := (mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal a ^ 2))
    have hmm : ENNReal.ofReal a ^ 2 * μ E1
        ≤ ENNReal.ofReal a ^ 2 * μ {ω | ENNReal.ofReal a ^ 2 ≤ ‖S.start ω‖ₑ ^ 2} := by
      gcongr
    have hmr := ENNReal.toReal_mono hfin.ne (hmm.trans hm)
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le] at hmr
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hmr
  -- off the two bad events, stage one bounds the base block
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ t ≤ T, c * (2 * a + K₁ * T) * Real.exp (c * K₁ * T)
      < ‖baseOf p (X t ω)‖} → ω ∈ E1 ∪ E2 := by
    filter_upwards [S.state_eq_reflectPath, S.driverPath_ae, S.driver.continuous]
      with ω hrep hdrv hWc hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, E1, E2, not_le, not_not] at hcon
    obtain ⟨hst, hall⟩ := hcon
    obtain ⟨t, ht, hlt⟩ := hω
    -- the rate along the path is integrable up to the horizon
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hX ω).continuousOn
    have hXp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ X z.1 z.2 :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous hadp
        fun ω _ ↦ (hX ω).continuousWithinAt
    have hb : Measurable fun z : ℝ≥0 × Ω ↦ S.coeff.drift z (X z.1 z.2) :=
      (S.coeff.stronglyMeasurable_drift hXp.measurable).measurable.mono ℱ.predictable_le_prod le_rfl
    have hβi : IntegrableOn (fun u ↦ S.coeff.drift (u, ω) (X u ω)) (Ioc 0 T) timeMeasure := by
      refine Measure.integrableOn_of_bounded (M := S.coeff.K * (1 + M)) ?_
        (hb.comp measurable_prodMk_right).aestronglyMeasurable ?_
      · rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_ne_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (S.coeff.drift_growth _ _).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (hM u ⟨zero_le, hu.2⟩) 1) S.coeff.K.coe_nonneg)
    have hbound := base_gronwall hc hR p T K₁.coe_nonneg ha.le (hX ω) (S.start ω) hβi
      (fun u ↦ h1 _ _) (W := fun s ↦ S.driverPath s ω) hWc
      (fun s hs j ↦ by rw [hdrv s (p j)]; exact hall s hs j) hrep t ht
    have hx0 : ‖baseOf p (S.start ω)‖ < a := (norm_baseOf_le p _).trans_lt hst
    have : c * (‖baseOf p (S.start ω)‖ + K₁ * T + a) * Real.exp (c * K₁ * T)
        ≤ c * (2 * a + K₁ * T) * Real.exp (c * K₁ * T) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (Real.exp_pos _).le
      linarith
    linarith
  calc μ.real {ω | ∃ t ≤ T, c * (2 * a + K₁ * T) * Real.exp (c * K₁ * T) < ‖baseOf p (X t ω)‖}
      ≤ μ.real (E1 ∪ E2) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real E1 + μ.real E2 := measureReal_union_le _ _
    _ ≤ _ := by
        refine add_le_add hE1 (hE2.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)))
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-! ### Stage two: the base block clamped -/

/-- **The coefficients with the base block clamped at `A`**: Lipschitz on bounded sets as before,
and of linear growth with the constant that bounds them while the base block is within `A`. -/
def LocalCoeff.clampBase (c : LocalCoeff ℱ I J) (p : B → I) (A L : ℝ≥0)
    (hL : ∀ z x, ‖baseOf p x‖ ≤ A → ‖c.drift z x‖ ≤ L * (1 + ‖x‖) ∧ ‖c.amp z x‖ ≤ L * (1 + ‖x‖)) :
    LocalCoeff ℱ I J where
  drift z x := c.drift z (baseClamp p A x)
  amp z x := c.amp z (baseClamp p A x)
  drift_meas x := c.drift_meas _
  amp_meas x := c.amp_meas _
  lip := c.lip
  drift_lip R z := by
    have h := (c.drift_lip R z).comp (baseClamp_lipschitz p A).lipschitzOnWith
      (s := Metric.closedBall 0 R) fun x hx ↦ by
        rw [mem_closedBall_zero_iff] at hx ⊢
        exact (norm_baseClamp_le p A x).trans hx
    simpa [Function.comp_def] using h
  amp_lip R z := by
    have h := (c.amp_lip R z).comp (baseClamp_lipschitz p A).lipschitzOnWith
      (s := Metric.closedBall 0 R) fun x hx ↦ by
        rw [mem_closedBall_zero_iff] at hx ⊢
        exact (norm_baseClamp_le p A x).trans hx
    simpa [Function.comp_def] using h
  K := L
  drift_growth z x := (hL z _ (norm_baseOf_baseClamp p A x)).1.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (norm_baseClamp_le p A x) 1) L.coe_nonneg)
  amp_growth z x := (hL z _ (norm_baseOf_baseClamp p A x)).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (norm_baseClamp_le p A x) 1) L.coe_nonneg)

/-- The state-dependent equation with its base block clamped at `A`, and the radius `r`. -/
def StateNoise.clampBase (S : StateNoise μ ℱ I J) (p : B → I) (A L : ℝ≥0)
    (hL : ∀ z x, ‖baseOf p x‖ ≤ A →
      ‖S.coeff.drift z x‖ ≤ L * (1 + ‖x‖) ∧ ‖S.coeff.amp z x‖ ≤ L * (1 + ‖x‖))
    (r : ℝ≥0) (hr : 0 < r) : StateNoise μ ℱ I J :=
  { S with coeff := S.coeff.clampBase p A L hL, radius := r, radius_pos := hr }

/-- **Nonexplosion by stages (02.12's Claim).** A family of state-dependent equations reflected by
one reflection that bounds each coordinate by `c` times its running maximum (the zero floor, or
declared floors and caps), with one start and horizon, whose base block's drift grows at most
linearly in the base block (constant `K₁`) and whose base amplitude is bounded (by `G`), and whose
whole drift and amplitude grow at most linearly once the base block is bounded (a constant for each
bound), all uniformly over the family: the chance that the `R`-th state reaches the radius `R` by
the horizon tends to zero. -/
theorem staged_nonexplosion (S : ℕ → StateNoise μ ℱ I J) {R₀ : PathReflection I} {c : ℝ}
    (hc0 : 0 ≤ c) (hRc : R₀.CoordBound c) {x₀ : Ω → I → ℝ}
    {T : ℝ≥0} (hR : ∀ R, (S R).reflect = R₀) (hs : ∀ R, (S R).start = x₀)
    (hT : ∀ R, (S R).horizon = T) (p : B → I) (K₁ G : ℝ≥0)
    (h1 : ∀ R z x, ‖baseOf p ((S R).coeff.drift z x)‖ ≤ K₁ * (1 + ‖baseOf p x‖))
    (h2 : ∀ R z x j k, |(S R).coeff.amp z x (p j) k| ≤ G)
    (h3 : ∀ A : ℝ≥0, ∃ L : ℝ≥0, ∀ R z x, ‖baseOf p x‖ ≤ A →
      ‖(S R).coeff.drift z x‖ ≤ L * (1 + ‖x‖) ∧ ‖(S R).coeff.amp z x‖ ≤ L * (1 + ‖x‖)) :
    Tendsto (fun R : ℕ ↦ μ {ω | exitTime (S R).state R ω ≤ T}) atTop (𝓝 0) := by
  have := (S 0).probability
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun R ↦ hεt ▸ le_top
  set δ := ε.toReal / 2
  have hδ : 0 < δ := by
    have := ENNReal.toReal_pos hε.ne' hεt
    positivity
  -- stage one: a level for the base block, whatever the radius
  set C₀ : ℝ := (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ).toReal
    + Fintype.card B * (T * (Fintype.card J * (G : ℝ) ^ 2))
  have hC₀ : 0 ≤ C₀ := by positivity
  set a : ℝ := max 1 (Real.sqrt (C₀ / δ))
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have haC : C₀ / a ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1' : C₀ / δ ≤ a ^ 2 := by
      have := Real.sq_sqrt (div_nonneg hC₀ hδ.le)
      calc C₀ / δ = Real.sqrt (C₀ / δ) ^ 2 := this.symm
        _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ hδ] at h1'
    linarith
  set Ab : ℝ := c * (2 * a + K₁ * T) * Real.exp (c * K₁ * T)
  have hAb : 0 ≤ Ab := mul_nonneg (mul_nonneg hc0 (by positivity)) (Real.exp_pos _).le
  set A : ℝ≥0 := ⟨Ab + 1, by linarith⟩
  have hbase : ∀ R, μ.real {ω | ∃ t ≤ T, Ab < ‖baseOf p ((S R).state t ω)‖} ≤ δ := by
    intro R
    have h := (S R).base_exit hc0 ((hR R) ▸ hRc) p K₁ G (h1 R) (h2 R) ha
    rw [hT R, hs R] at h
    refine h.trans (le_trans (le_of_eq ?_) haC)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  -- stage two: the clamped states' mean bound does not depend on the radius
  obtain ⟨L, hL⟩ := h3 A
  set Mc : ℝ≥0∞ := (((3 * R₀.lip ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
      + ((6 * R₀.lip ^ 2 * L ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) * T
        : ℝ≥0) : ℝ≥0∞))
    * ENNReal.ofReal (Real.exp
      ((6 * R₀.lip ^ 2 * L ^ 2 * (T + 4 * (Fintype.card I * Fintype.card J)) : ℝ≥0) * T))
  have hMc : Mc < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    ENNReal.coe_lt_top (lintegral_sq_lt_top ((hs 0) ▸ (S 0).start_sq)), ENNReal.coe_lt_top⟩)
    ENNReal.ofReal_lt_top
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, Mc.toReal / (R₀ : ℝ) ^ 2 ≤ δ ∧ 1 ≤ R₀ := by
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.sqrt (Mc.toReal / δ))
    refine ⟨n + 1, ?_, by omega⟩
    rw [div_le_iff₀ (by positivity)]
    have hsq : Mc.toReal / δ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have := Real.sq_sqrt (div_nonneg (ENNReal.toReal_nonneg (a := Mc)) hδ.le)
      calc Mc.toReal / δ = Real.sqrt (Mc.toReal / δ) ^ 2 := this.symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (hn.trans (by push_cast; linarith)) 2
    rw [div_le_iff₀ hδ] at hsq
    linarith
  filter_upwards [eventually_ge_atTop R₀] with R hRR
  have hRpos : (0 : ℝ≥0) < R := by
    have : (1 : ℝ≥0) ≤ R := by exact_mod_cast hR₀.2.trans hRR
    exact lt_of_lt_of_le one_pos this
  set S' := (S R).clampBase p A L (hL R) R hRpos
  have hS'm : S'.coeff.momentConst S'.reflect μ S'.horizon S'.start = Mc := by
    change ((S R).coeff.clampBase p A L (hL R)).momentConst (S R).reflect μ (S R).horizon
      (S R).start = Mc
    rw [hR R, hT R, hs R]
    rfl
  have hexit' := S'.exit_le
  rw [hS'm] at hexit'
  change μ.real {ω | exitTime S'.state R ω ≤ (S R).horizon} ≤ Mc.toReal / (R : ℝ) ^ 2 at hexit'
  rw [hT R] at hexit'
  -- before the base block reaches `A`, the clamped state is the state
  obtain ⟨⟨hc, hadp, -, -⟩, -, -⟩ := (S R).state_spec
  set X := (S R).state
  set Zb : ℝ≥0 → Ω → B → ℝ := fun t ω ↦ baseOf p (X t ω)
  have hZbc : ∀ ω, Continuous fun t ↦ Zb t ω := fun ω ↦
    continuous_pi fun j ↦ (continuous_apply (p j)).comp (hc ω)
  have hZba : StronglyAdapted ℱ Zb := fun t ↦
    (continuous_pi fun j ↦ continuous_apply (p j)).comp_stronglyMeasurable (hadp t)
  have hτ := isStoppingTime_exitTime hZba hZbc A
  have hagree := (S R).coeff.eq_of_agree_until (S R).brownian (S R).reflect (S R).null hτ
    S'.coeff (S R).state_spec.1 S'.state_spec.1 (Eventually.of_forall fun ω s hs0 hs ↦ by
      have hb := norm_le_of_le_exitTime (hZbc ω) hs0 hs
      change (S R).coeff.drift (s, ω) (X s ω) = (S R).coeff.drift (s, ω) (baseClamp p A (X s ω)) ∧
        (S R).coeff.amp (s, ω) (X s ω) = (S R).coeff.amp (s, ω) (baseClamp p A (X s ω))
      rw [baseClamp_eq hb]
      exact ⟨rfl, rfl⟩)
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | exitTime X R ω ≤ T} →
      ω ∈ {ω | ∃ t ≤ T, Ab < ‖baseOf p (X t ω)‖} ∪ {ω | exitTime S'.state R ω ≤ T} := by
    filter_upwards [hagree] with ω hω hexit
    obtain ⟨s, hsT, hRs⟩ := (exitTime_le_iff (hc ω) T).mp hexit
    by_cases hτT : exitTime Zb A ω ≤ T
    · left
      obtain ⟨t, htT, hAt⟩ := (exitTime_le_iff (hZbc ω) T).mp hτT
      exact ⟨t, htT, by change (Ab + 1 : ℝ) ≤ _ at hAt; linarith⟩
    · right
      have hsτ : (s : WithTop ℝ≥0) ≤ exitTime Zb A ω :=
        (WithTop.coe_le_coe.mpr hsT).trans (not_le.mp hτT).le
      refine (exitTime_le_iff (S'.state_spec.1.1 ω) T).mpr ⟨s, hsT, ?_⟩
      rw [← hω s hsτ]
      exact hRs
  have hreal : μ.real {ω | exitTime X R ω ≤ T} ≤ ε.toReal := by
    calc μ.real {ω | exitTime X R ω ≤ T}
        ≤ μ.real ({ω | ∃ t ≤ T, Ab < ‖baseOf p (X t ω)‖} ∪ {ω | exitTime S'.state R ω ≤ T}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ μ.real {ω | ∃ t ≤ T, Ab < ‖baseOf p (X t ω)‖} + μ.real {ω | exitTime S'.state R ω ≤ T} :=
          measureReal_union_le _ _
      _ ≤ δ + δ := by
          refine add_le_add (hbase R) (hexit'.trans ?_)
          refine le_trans ?_ hR₀.1
          refine div_le_div_of_nonneg_left ENNReal.toReal_nonneg
            (pow_pos (by exact_mod_cast (show 0 < R₀ by omega)) 2) ?_
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hRR) 2
      _ = ε.toReal := by ring
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal hεt]
  exact ENNReal.ofReal_le_ofReal hreal

end ItoFiltration

end
end MindFormal
