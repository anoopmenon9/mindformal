import MindFormal.Tools.BoxNoise
set_option linter.style.header false

/-!
Noise that depends on the state, with bounded amplitude rows, as a case of the noise interface whose
failure is the exponential one. When row `i` of the amplitude has squared size at most `Gᵢ²` at
every argument, the state's own driver (`StateNoise.driverPath`, unchanged) strays beyond its
allowance by `H` with chance at most `Σᵢ 2 exp(-allow(a)ᵢ²/(2Gᵢ²H))`, a row whose amplitude is
identically zero contributing nothing: the exponential bound for a bounded integrand (`BoxNoise`),
row by row, and a union over the rows.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Noise that depends on the state, with bounded amplitude rows**: the data of `StateNoise` and,
for each row of the amplitude, a bound `Gᵢ > 0` on its squared size at every argument. -/
structure BoundedStateNoise (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I]
    [Fintype J] extends StateNoise μ ℱ I J where
  /-- The bound on each row of the amplitude. -/
  bound : I → ℝ
  bound_pos : ∀ i, 0 < bound i
  amp_le : ∀ z x i, ∑ k, (coeff.amp z x i k) ^ 2 ≤ bound i ^ 2

namespace BoundedStateNoise

variable {I : Type*} [Fintype I] [Fintype J] (N : BoundedStateNoise μ ℱ I J)

open Classical in
/-- The exponential failure: `Σᵢ 2 exp(-allow(a)ᵢ²/(2Gᵢ²H))` over the rows whose amplitude is not
identically zero. -/
def failure (H : ℝ≥0) (a : J → ℝ) : ℝ :=
  ∑ i, if ∀ z x k, N.coeff.amp z x i k = 0 then 0
    else 2 * Real.exp (-(N.allow a i) ^ 2 / (2 * (N.bound i ^ 2 * H)))

/-- **The state's own driver strays with the exponential chance.** -/
theorem stray [IsProbabilityMeasure μ] (H : ℝ≥0) (a : J → ℝ) (ha : ∀ j, 0 < a j) :
    μ.real {ω | ¬ ∀ t, t ≤ H → ∀ i, |N.driverPath t ω i| ≤ N.allow a i} ≤ N.failure H a := by
  classical
  have hsub : {ω | ¬ ∀ t, t ≤ H → ∀ i, |N.driverPath t ω i| ≤ N.allow a i}
      ⊆ ⋃ i, {ω | ∃ t ≤ H, N.allow a i ≤ |N.driverPath t ω i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨t, ht, i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, t, ht, hi.le⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_))
  split_ifs with hz
  · have hempty : {ω | ∃ t ≤ H, N.allow a i ≤ |N.driverPath t ω i|} = ∅ := by
      ext ω
      simp only [N.driverPath_of_amp_zero hz, abs_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      exact fun _ _ ↦ N.allow_pos a ha i
    rw [hempty, measureReal_empty]
  · have he : ∀ t ω, N.driverPath t ω i =
        itoVecCont N.sources N.horizon (N.coeff.ampLp N.stateLp i) t ω := by
      intro t ω
      simp only [StateNoise.driverPath, hz, ↓reduceIte]
    simp_rw [he]
    refine itoVecCont_exp_bounded N.brownian _ (N.bound_pos i) ?_ H (N.allow_pos a ha i)
    filter_upwards [ae_all_iff.mpr fun k ↦ N.coeff.coeFn_ampLp N.stateLp i k] with z hz
    simp only [hz]
    exact N.amp_le _ _ i

/-- **The state's own driver meets the noise interface with the exponential failure.** -/
def driver : NoiseDriver μ ℱ I J :=
  { N.toStateNoise.driver with
    failure := N.failure
    stray := fun H a ha ↦ N.stray H a ha }

end BoundedStateNoise

/-- **The case of state-dependent noise with bounded rows**: its data are `BoundedStateNoise`, its
driver the state's own noise with the exponential failure. -/
abbrev boundedStateCase (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J] :
    NoiseCase Ω I J where
  Data μ ℱ := BoundedStateNoise μ ℱ I J
  driver N := N.driver

end ItoFiltration

end
end MindFormal
