import MindFormal.Tools.A699Shared.LiftMeasurable
import MindFormal.Tools.A617Judgment.Reflected
set_option linter.style.header false

/-! The distribution-free comparison of 11.11's SE7, pathwise. A reflected comparison with a
nonnegative target from a nonnegative start stays within twice the supremum of its driver's
integrating-factor transform of the deterministic reference `x̄(t) = e^{-νt}(x₀ + ν∫₀ᵗ e^{νs}c)`,
which needs no floor push. Hence a hit is forced when the reference's maximum exceeds the level by
more than twice that supremum, and excluded when the level exceeds the maximum by more than it. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory MindFormal.A699Shared MindFormal.ReflectedOU
open scoped NNReal

/-- The deterministic reference `x̄(t) = e^{-νt}(x₀ + ν∫₀ᵗ e^{νs}c(s)ds)` as a continuous path. -/
def refPath {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (-(ν : ℝ) * t) * A617Judgment.weightedTarget hH ν x0 c hc t, by fun_prop⟩

theorem refPath_apply {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (t : HorizonTime H) :
    refPath hH ν x0 c hc t = expConv ν x0 c t := by
  change Real.exp (-(ν : ℝ) * t) * A617Judgment.weightedTarget hH ν x0 c hc t = _
  rw [A617Judgment.weightedTarget_eq]
  rfl

theorem weightedTarget_nonneg {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s)
    (t : HorizonTime H) : 0 ≤ A617Judgment.weightedTarget hH ν x0 c hc t := by
  rw [A617Judgment.weightedTarget_eq]
  refine add_nonneg hx0 (mul_nonneg ν.coe_nonneg (intervalIntegral.integral_nonneg t.2.1
    fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hcn s ⟨hs.1, hs.2.trans t.2.2⟩)))

/-- 11.11 SE7, pathwise: the comparison stays within twice the driver transform's supremum of the
deterministic reference. -/
theorem movingScalar_deviation {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ}
    (hx0 : 0 ≤ x0) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) (t : HorizonTime H) :
    |movingScalar hH ν c hc x0 w t - refPath hH ν x0 c hc t| ≤ 2 * ‖lift hH ν w‖ := by
  let WT := A617Judgment.weightedTarget hH ν x0 c hc
  have hWT (s : HorizonTime H) : 0 ≤ WT s := weightedTarget_nonneg hH ν hx0 c hc hcn s
  have hreg : floorRegulator WT t = 0 :=
    le_antisymm (floorRegulator_le WT t le_rfl fun s _ ↦ by linarith [hWT s])
      (floorReflection_nonnegative WT t).1
  have hfix : floorReflection WT t = WT t := by
    change WT t + floorRegulator WT t = _
    rw [hreg, add_zero]
  have herr := floorReflection_error (WT + lift hH ν w) WT t (norm_nonneg _) fun s _ ↦ by
    simp only [ContinuousMap.add_apply, add_sub_cancel_left]
    exact (Real.norm_eq_abs _).symm.le.trans (ContinuousMap.norm_coe_le_norm _ s)
  rw [movingScalar_reflected hH ν c hc hx0 w hw t]
  change |Real.exp (-(ν : ℝ) * t) * floorReflection (WT + lift hH ν w) t -
    Real.exp (-(ν : ℝ) * t) * WT t| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(ν : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ν.coe_nonneg, t.2.1])
  rw [hfix] at herr
  calc Real.exp (-(ν : ℝ) * t) * |floorReflection (WT + lift hH ν w) t - WT t|
      ≤ 1 * (2 * ‖lift hH ν w‖) :=
        mul_le_mul he herr (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The reference's maximum over the probe. -/
def refMax {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) : ℝ :=
  sSup (Set.range (refPath hH ν x0 c hc))

theorem refMax_eq {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) :
    refMax hH ν x0 c hc = sSup ((fun t ↦ expConv ν x0 c t) '' Icc 0 H) := by
  unfold refMax
  congr 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, (refPath_apply hH ν x0 c hc t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, refPath_apply hH ν x0 c hc _⟩

theorem refPath_le_refMax {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (t : HorizonTime H) :
    refPath hH ν x0 c hc t ≤ refMax hH ν x0 c hc :=
  le_csSup (isCompact_range (refPath hH ν x0 c hc).continuous).bddAbove ⟨t, rfl⟩

theorem refMax_attained {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) :
    ∃ t, refPath hH ν x0 c hc t = refMax hH ν x0 c hc := by
  have hne : (Set.range (refPath hH ν x0 c hc)).Nonempty := ⟨_, ⟨⟨0, le_rfl, hH⟩, rfl⟩⟩
  exact (isCompact_range (refPath hH ν x0 c hc).continuous).sSup_mem hne

/-- The maximum of a continuous path is one-Lipschitz in the path. -/
theorem sSup_range_le_add {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f g : C(X, ℝ)) : sSup (Set.range f) ≤ sSup (Set.range g) + dist f g := by
  refine csSup_le (Set.range_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  have h1 : f x - g x ≤ dist f g := by
    have := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this
  have h2 : g x ≤ sSup (Set.range g) :=
    le_csSup (isCompact_range g.continuous).bddAbove ⟨x, rfl⟩
  linarith

theorem continuous_sSup_range {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    Continuous (fun f : C(X, ℝ) ↦ sSup (Set.range f)) :=
  (LipschitzWith.of_le_add fun f g ↦ sSup_range_le_add f g).continuous

/-- No hit forces a large driver transform: at least half the reference's excess over the level. -/
theorem miss_threshold {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ}
    (hx0 : 0 ≤ x0) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) (α : ℝ)
    (hmiss : ¬ ∃ t, α ≤ movingScalar hH ν c hc x0 w t) :
    max 0 ((refMax hH ν x0 c hc - α) / 2) ≤ ‖lift hH ν w‖ := by
  refine max_le (norm_nonneg _) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := refMax_attained hH ν x0 c hc
  have hd := abs_le.mp (movingScalar_deviation hH ν c hc hcn hx0 w hw t)
  exact hmiss ⟨t, by linarith [hd.1]⟩

/-- A hit forces a large driver transform: at least half the level's excess over the reference. -/
theorem hit_threshold {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ}
    (hx0 : 0 ≤ x0) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) (α : ℝ)
    (hhit : ∃ t, α ≤ movingScalar hH ν c hc x0 w t) :
    max 0 ((α - refMax hH ν x0 c hc) / 2) ≤ ‖lift hH ν w‖ := by
  refine max_le (norm_nonneg _) ?_
  obtain ⟨t, ht⟩ := hhit
  have hd := abs_le.mp (movingScalar_deviation hH ν c hc hcn hx0 w hw t)
  have hm := refPath_le_refMax hH ν x0 c hc t
  linarith [hd.2]

end
end MindFormal.A760RecallComparison
