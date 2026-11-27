import MindFormal.Tools.MinorizedInvariant

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

def setTVTests (μ ν : Measure X) : Set ℝ :=
  {r | ∃ s : Set X, MeasurableSet s ∧ r = |μ.real s - ν.real s|}

/-- The usual event convention for probability total variation. -/
def setTV (μ ν : Measure X) : ℝ := sSup (setTVTests μ ν)

theorem setTVTests_nonempty (μ ν : Measure X) : (setTVTests μ ν).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp [measureReal_def]⟩

theorem setTV_le (μ ν : Measure X) (C : ℝ)
    (bound : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ C) :
    setTV μ ν ≤ C := by
  apply csSup_le (setTVTests_nonempty μ ν)
  rintro _ ⟨s, hs, rfl⟩
  exact bound s hs

theorem setTV_nonneg (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ setTV μ ν := by
  have hb : BddAbove (setTVTests μ ν) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hm : μ.real s ≤ 1 := by simp
    have hn : ν.real s ≤ 1 := by simp
    exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ ν.real s from ENNReal.toReal_nonneg],
      by linarith [show 0 ≤ μ.real s from ENNReal.toReal_nonneg]⟩
  exact le_csSup hb ⟨∅, MeasurableSet.empty, by simp [measureReal_def]⟩

/-- Positive uniform minorization on the actual homogeneous complete-state
kernel constructs its unique invariant probability and a uniform geometric
total-variation rate for every initial probability. -/
theorem minorized_unique_and_rate (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positive : ε ≠ 0) (minor : ∀ x, ε • ν ≤ κ x) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧ κ ∘ₘ π = π ∧
      (∀ ζ : Measure X, IsProbabilityMeasure ζ → κ ∘ₘ ζ = ζ → ζ = π) ∧
      ∀ μ : Measure X, ∀ [IsProbabilityMeasure μ],
        (∀ n, setTV (MinorizedInvariant.iterate κ μ n) π ≤ (1 - ε).toReal ^ n) ∧
        Tendsto (fun n ↦ setTV (MinorizedInvariant.iterate κ μ n) π) atTop (𝓝 0) := by
  obtain ⟨π, hp, hi⟩ := MinorizedInvariant.exists_invariant κ ν ε hε minor positive
  have : IsProbabilityMeasure π := hp
  refine ⟨π, hp, hi, ?_, ?_⟩
  · intro ζ hz hzI
    have : IsProbabilityMeasure ζ := hz
    exact MinorizedInvariant.invariant_unique κ ν ε hε minor positive ζ π hzI hi
  · intro μ _
    have hb (n : ℕ) : setTV (MinorizedInvariant.iterate κ μ n) π ≤
        (1 - ε).toReal ^ n := by
      apply setTV_le
      intro s _
      simpa only [measureReal_def, MinorizedInvariant.iterate_invariant κ π hi] using
        MinorizedInvariant.iterate_tv κ ν ε hε minor μ π n s
    refine ⟨hb, ?_⟩
    have hefin : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
    have hlt : (1 - ε).toReal < 1 := by
      rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith [ENNReal.toReal_pos positive hefin]
    exact squeeze_zero (fun n ↦ setTV_nonneg _ _) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hlt)

end
end MindFormal.CompanionSocial
