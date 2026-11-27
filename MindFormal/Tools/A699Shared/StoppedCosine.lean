import MindFormal.Tools.A699Shared.TimedScalarIto
import MindFormal.Tools.A699Shared.FloorTest
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

def cosineTest (k x : ℝ) : ℝ := Real.cos (k * x)
def exponentialClock (a t : ℝ) : ℝ := Real.exp (a * t)

theorem cosineTest_deriv (k : ℝ) : deriv (cosineTest k) = fun x ↦ -k * Real.sin (k * x) := by
  funext x
  convert (((hasDerivAt_id x).const_mul k).cos).deriv using 1
  · rfl
  · simp only [id_eq]
    ring

theorem cosineTest_second (k : ℝ) :
    deriv (deriv (cosineTest k)) = fun x ↦ -k ^ 2 * cosineTest k x := by
  rw [cosineTest_deriv]
  funext x
  convert ((((hasDerivAt_id x).const_mul k).sin).const_mul (-k)).deriv using 1
  · rfl
  · simp only [id_eq, cosineTest]
    ring

theorem exponentialClock_deriv (a : ℝ) :
    deriv (exponentialClock a) = fun t ↦ a * exponentialClock a t := by
  funext t
  convert (((hasDerivAt_id t).const_mul a).exp).deriv using 1
  · rfl
  · simp only [id_eq, exponentialClock]
    ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Killed Neumann cosine moment derived from the primitive reflected
equation. Takes a unit-energy original row stopped at an absorbing time,
the continuous increasing physical-floor push, and absorption at a zero
of the test after that time. Provides the explicit heat eigenvalue moment.
The stochastic term and its zero expectation are proved by Itô, not supplied.
Sol consumers instantiate the row with the stopped original Brownian source
and prove absorption using first-hit contact. -/
theorem stopped_cosine_moment (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (r : OriginalRow ℱ μ H J) (z k : ℝ) (K X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = z + K s ω + rowCont hB H r s ω)
    (hK : ∀ s, Measurable (K s)) (hp : IsStronglyPredictable ℱ X)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = z)
    (hKc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ K s ω) (Icc 0 H))
    (hKm : ∀ᵐ ω ∂μ, MonotoneOn (fun s ↦ K s ω) (Icc 0 H))
    (hKf : ∀ᵐ ω ∂μ, ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ s ∈ Icc a b, 0 < X s ω) → K a ω = K b ω)
    (hXp : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 H, 0 ≤ X s ω)
    (henergy : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity r (s, ω) = if (s : WithTop ℝ≥0) ≤ τ ω then 1 else 0)
    (hkill : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 H,
      τ ω < (s : WithTop ℝ≥0) → cosineTest k (X s ω) = 0) :
    (∫ ω, cosineTest k (X H ω) ∂μ) = Real.exp (-(k ^ 2 / 2) * H) * cosineTest k z := by
  let a := k ^ 2 / 2
  let E := Real.exp (a * H)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hf : ContDiff ℝ 2 (cosineTest k) := by unfold cosineTest; fun_prop
  have hg : ContDiff ℝ 2 (exponentialClock a) := by unfold exponentialClock; fun_prop
  have hbound (s : ℝ≥0) : exponentialClock a (min s H) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right s H) ha)
  have hCt (s : ℝ≥0) (ω : Ω) :
      |deriv (exponentialClock a) (min s H : ℝ≥0) * cosineTest k (X s ω)| ≤ (a + |k|) * E := by
    rw [exponentialClock_deriv]
    simp only [cosineTest, abs_mul, abs_of_nonneg ha, exponentialClock, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ a * Real.exp (a * (min s H : ℝ≥0)) :=
        mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ ≤ a * E := mul_le_mul_of_nonneg_left (hbound s) ha
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg k) hE]
  have hCx (s : ℝ≥0) (ω : Ω) :
      |exponentialClock a (min s H : ℝ≥0) * deriv (cosineTest k) (X s ω)| ≤ (a + |k|) * E := by
    rw [cosineTest_deriv]
    simp only [abs_mul, abs_neg, exponentialClock, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (a * (min s H : ℝ≥0)) * |k| :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
      _ ≤ E * |k| := mul_le_mul_of_nonneg_right (hbound s) (abs_nonneg k)
      _ ≤ _ := by nlinarith [mul_nonneg ha hE]
  have hKv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ K s ω) (Icc 0 H) := by
    filter_upwards [hKc, hKm] with ω hc hm
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact hm.boundedVariationOn fun s hs ↦ by simpa only [Real.norm_eq_abs] using hD s hs
  obtain ⟨M, hMi, hM0, hi⟩ := timed_scalar_ito hB H r (fun _ ↦ z) K X hX
    measurable_const hK hKc hKv hp hXc hg hf hCt hCx
  have he : ∀ᵐ ω ∂μ, E * cosineTest k (X H ω) - cosineTest k z = M ω := by
    filter_upwards [hi, hXc, hX0, hKc, hKm, hKf, hXp, henergy, hkill]
      with ω hi hx hx0 hkc hkm hkf hxp hene hkill
    have hgcont : Continuous (fun s : ℝ≥0 ↦ exponentialClock a (min s H : ℝ≥0)) := by
      unfold exponentialClock
      fun_prop
    have hzero : StieltjesParts.localIntegral H (fun s ↦ K s ω)
        (fun s ↦ exponentialClock a (min s H : ℝ≥0) * deriv (cosineTest k) (X s ω)) = 0 := by
      apply floor_stieltjes_zero H _ (fun s ↦ X s ω) _ hkm hkc
        ((hgcont.mul (hf.differentiable_deriv_two.continuous.comp hx)).continuousOn) hxp
      · intro s _ hs
        simp [hs, cosineTest_deriv]
      · exact hkf
    have hcancel : (∫ s in Ioc 0 H, exponentialClock a (min s H : ℝ≥0) *
        deriv (deriv (cosineTest k)) (X s ω) * rowEnergyDensity r (s, ω) ∂timeMeasure) =
        -2 * ∫ s in Ioc 0 H, deriv (exponentialClock a) (min s H : ℝ≥0) *
          cosineTest k (X s ω) ∂timeMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hene, ae_restrict_mem measurableSet_Ioc] with s hs hsH
      rw [cosineTest_second, exponentialClock_deriv, hs]
      by_cases ht : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left ht]
        dsimp [a]
        ring
      · rw [ite_eq_right ht, hkill s ⟨hsH.1.le, hsH.2⟩ (lt_of_not_ge ht)]
        ring
    rw [hzero, hcancel, hx0] at hi
    simp only [exponentialClock, mul_zero, Real.exp_zero, one_mul, add_zero] at hi
    dsimp only [E]
    linarith
  have hxm : Measurable (X H) := ((hp.stronglyAdapted H).mono (ℱ.le H)).measurable
  have hfi : Integrable (fun ω ↦ cosineTest k (X H ω)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (hf.continuous.measurable.comp hxm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, cosineTest] using (Real.abs_cos_le_one (k * X H ω)))
  have hi := integral_congr_ae he
  rw [integral_sub (hfi.const_mul E) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hM0] at hi
  have hEq : (∫ ω, cosineTest k (X H ω) ∂μ) = cosineTest k z / E := by
    apply (eq_div_iff (Real.exp_ne_zero (a * H))).2
    nlinarith [hi]
  rw [hEq]
  dsimp [E, a]
  rw [show -(k ^ 2 / 2) * (H : ℝ) = -(k ^ 2 / 2 * H) by ring, Real.exp_neg]
  ring

end
end MindFormal.A699Shared
