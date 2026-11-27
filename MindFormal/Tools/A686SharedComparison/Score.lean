import MindFormal.Tools.A640Standards.KernelError
import MindFormal.Tools.VaryingProbability
import MindFormal.Tools.KernelResponse

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

/-- The actual oscillation of the declared score, in its fixed task units. -/
def scoreOscillation {Y : Type*} (score : Y → ℝ) : ℝ :=
  sSup (range score) - sInf (range score)

/-- A supplied uniform bound gives the exact infimum/supremum range,
without selecting an offset or scaling after observing the scored law. -/
theorem score_range {Y : Type*} [Nonempty Y] (score : Y → ℝ) {C : ℝ}
    (bound : ∀ y, ‖score y‖ ≤ C) :
    0 ≤ scoreOscillation score ∧
      ∀ y, sInf (range score) ≤ score y ∧
        score y ≤ sInf (range score) + scoreOscillation score := by
  have lower : BddBelow (range score) := ⟨-C, by
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using bound y)).1⟩
  have upper : BddAbove (range score) := ⟨C, by
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using bound y)).2⟩
  have bounds (y : Y) := And.intro (csInf_le lower (mem_range_self y))
    (le_csSup upper (mem_range_self y))
  constructor
  · obtain ⟨y⟩ := ‹Nonempty Y›
    exact sub_nonneg.mpr ((bounds y).1.trans (bounds y).2)
  · intro y
    simpa only [scoreOscillation, add_sub_cancel] using bounds y

/-- Supplied complete-state bounded-read convergence, without minorization,
passes through the free numerator and denominator whenever the limiting
free mass is positive. This is the general convergence branch. -/
theorem freeRatio_limit {X : Type*} [MeasurableSpace X]
    (ζ : ℕ → Measure X) (π : Measure X)
    (converges : VaryingProbability.ReadsTendsto ζ π atTop)
    (G w : X → ℝ) (hG : Measurable G) (hw : Measurable w)
    {CG Cw : ℝ} (bG : ∀ x, ‖G x‖ ≤ CG) (bw : ∀ x, ‖w x‖ ≤ Cw)
    (positive : 0 < ∫ x, w x ∂π) :
    Tendsto (fun n ↦ KernelPoisson.freeRatio (ζ n) G w) atTop
      (nhds (KernelPoisson.freeRatio π G w)) :=
  (converges G hG ⟨CG, bG⟩).div (converges w hw ⟨Cw, bw⟩) positive.ne'

/-- Printed TV convergence of the complete retained state entails the
bounded-read convergence used in the general score limit. No minorization
or finite state representation is added. -/
theorem reads_of_tv {X : Type*} [MeasurableSpace X]
    (ζ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ζ n)]
    (π : Measure X) [IsProbabilityMeasure π]
    (converges : Tendsto (fun n ↦ Page.totalVariation (ζ n) π) atTop (nhds 0)) :
    VaryingProbability.ReadsTendsto ζ π atTop := by
  intro f hf ⟨C, bound⟩
  have : Nonempty X := nonempty_of_isProbabilityMeasure π
  obtain ⟨x⟩ := ‹Nonempty X›
  have hC : 0 ≤ C := (norm_nonneg (f x)).trans (bound x)
  have bounds (y : X) : -C ≤ f y ∧ f y ≤ -C + 2 * C := by
    have h := abs_le.mp (by simpa only [Real.norm_eq_abs] using bound y)
    constructor
    · exact h.1
    · linarith [h.2]
  have limit : Tendsto (fun n ↦ 2 * C * Page.totalVariation (ζ n) π) atTop (nhds 0) := by
    simpa only [mul_zero] using converges.const_mul (2 * C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n ↦ norm_nonneg _) _ limit
  intro n
  simpa only [Real.norm_eq_abs] using
    A640Standards.KernelError.oscillation (ζ n) π f hf (by positivity : 0 ≤ 2 * C) bounds

end
end MindFormal.A686SharedComparison
