import MindFormal.Tools.BrownianOccupation.Basic
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

/-! Measurability of the truncated zero-neighbourhood occupation. The
uncountable zero search is reduced to the existing countable native grid;
the random path is evaluated jointly at the grid's variable time. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A truncated real-time zero search is exactly a nonnegative-time
native search for the guard `-abs x`, with negative horizons excluded. -/
theorem zeroWindow_iff_search (x : ℝ≥0 → ℝ) (θ t : ℝ) :
    zeroWindow (fun u ↦ x u.toNNReal) θ t ↔ 0 ≤ t ∧
      ∃ u : ℝ≥0, u ≤ t.toNNReal ∧ (t - θ).toNNReal ≤ u ∧ 0 ≤ -|x u| := by
  constructor
  · rintro ⟨u, hu, hz⟩
    have hu0 : 0 ≤ u := (le_max_left _ _).trans hu.1
    refine ⟨hu0.trans hu.2, u.toNNReal, Real.toNNReal_le_toNNReal hu.2,
      Real.toNNReal_le_toNNReal ((le_max_right _ _).trans hu.1), ?_⟩
    simp [hz]
  · rintro ⟨ht, u, hus, hsu, hu⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · exact max_le u.2 ((Real.le_coe_toNNReal _).trans (show
        ((t - θ).toNNReal : ℝ) ≤ u from hsu))
    · have hh : (u : ℝ) ≤ t.toNNReal := hus
      rw [Real.coe_toNNReal _ ht] at hh
      exact hh
    · simpa only [Real.toNNReal_coe] using
        abs_eq_zero.mp (le_antisymm (neg_nonneg.mp hu) (abs_nonneg _))

/-- Countable-grid description of the preceding-zero event. The
release/horizon comparison is retained, so this is valid for any real
pause parameter, including an empty reversed interval. -/
theorem zeroWindow_iff_grid {x : ℝ≥0 → ℝ} (hc : Continuous x) (θ t : ℝ) :
    zeroWindow (fun u ↦ x u.toNNReal) θ t ↔ 0 ≤ t ∧
      (t - θ).toNNReal ≤ t.toNNReal ∧ ∀ k : ℕ, ∃ q : ℚ,
        (t - θ).toNNReal ≤ rationalGridTime t.toNNReal q ∧
        -(1 / ((k : ℝ) + 1)) < -|x (rationalGridTime t.toNNReal q)| := by
  rw [zeroWindow_iff_search]
  have hg := exists_native_iff_grid (φ := fun u ↦ -|x u|) hc.abs.neg
    (((t - θ).toNNReal : ℝ≥0) : WithTop ℝ≥0) t.toNNReal
  simpa only [WithTop.coe_le_coe] using and_congr_right (fun _ ↦ hg)

/-- For a process with measurable coordinates and continuous paths,
the preceding-zero event is jointly measurable in sample and real time.
No Brownian law, filtration or independence is needed. -/
theorem measurableSet_zeroWindow {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (θ : ℝ) :
    MeasurableSet {p : Ω × ℝ | zeroWindow (fun u ↦ X u.toNNReal p.1) θ p.2} := by
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  have he : {p : Ω × ℝ | zeroWindow (fun u ↦ X u.toNNReal p.1) θ p.2} =
      {p : Ω × ℝ | 0 ≤ p.2} ∩
      {p : Ω × ℝ | (p.2 - θ).toNNReal ≤ p.2.toNNReal} ∩
      ⋂ k : ℕ, ⋃ q : ℚ,
        ({p : Ω × ℝ | (p.2 - θ).toNNReal ≤ rationalGridTime p.2.toNNReal q} ∩
         {p : Ω × ℝ | -(1 / ((k : ℝ) + 1)) <
           -|X (rationalGridTime p.2.toNNReal q) p.1|}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    rw [zeroWindow_iff_grid (hc p.1)]
    exact and_assoc.symm
  rw [he]
  refine ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le (by fun_prop) (by fun_prop))).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_)
  have hgrid : Measurable (fun p : Ω × ℝ ↦ rationalGridTime p.2.toNNReal q) := by
    exact measurable_const.min (measurable_snd.real_toNNReal)
  have hX : Measurable (fun p : Ω × ℝ ↦ X (rationalGridTime p.2.toNNReal q) p.1) :=
    hj.comp (hgrid.prodMk measurable_fst)
  exact (measurableSet_le (by fun_prop) hgrid).inter
    (measurableSet_lt measurable_const (by fun_prop))

/-- Zero-neighbourhood occupation over a fixed closed window is a
measurable real random variable, with no unspecified search selector. -/
theorem measurable_zeroTime {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (θ H : ℝ) :
    Measurable (fun ω ↦ zeroTime (fun u ↦ X u.toNNReal ω) θ H) :=
  measurable_duration (measurableSet_zeroWindow hm hc θ) H

end
end MindFormal.BrownianOccupation
