import MindFormal.Tools.A699Shared.UnitBrownian
import MindFormal.Tools.A617Settling.ProgressiveChange
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open A617Settling
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}
  {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
  (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U)

def progressiveRow (T : ℝ≥0) : OriginalRow ℱ μ T J :=
  finiteRow T (progressiveLp (μ := μ) hu U hU T)

theorem progressiveRow_ae (T : ℝ≥0) (j : J) :
    (progressiveRow (μ := μ) hu U hU T j : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ T]
      fun p ↦ boundedPredVersion U u p j :=
  (progressiveCoordinate_memLp (μ := μ) hu U hU T j).coeFn_toLp

theorem progressiveRow_horizon {S T : ℝ≥0} (hST : S ≤ T) :
    horizonRow hST (progressiveRow (μ := μ) hu U hU T) =
      progressiveRow (μ := μ) hu U hU S := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  change (horizonRestrict hST (progressiveRow hu U hU T j) : ℝ≥0 × Ω → ℝ) =ᵐ[_] _
  have ht : (progressiveRow (μ := μ) hu U hU T j : ℝ≥0 × Ω → ℝ)
      =ᵐ[predMeasure ℱ μ S] fun p ↦ boundedPredVersion U u p j :=
    ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hST)
      (progressiveRow_ae (μ := μ) hu U hU T j)
  exact (horizonRestrict_ae hST (progressiveRow hu U hU T j)).trans
    (ht.trans (progressiveRow_ae (μ := μ) hu U hU S j).symm)

/-- The original integral, assembled from deterministic integer horizons.
Predictable representative and finite-source integral are the existing
ones; consistency is proved by horizon restriction. -/
def progressiveIntegral (hB : BrownianFiltration μ ℱ B) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rowCont hB ⌈t⌉₊ (progressiveRow hu U hU ⌈t⌉₊) t ω

theorem progressiveIntegral_integer (hB : BrownianFiltration μ ℱ B) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ n →
      progressiveIntegral hu U hU hB t ω =
        rowCont hB n (progressiveRow hu U hU n) t ω := by
  have he (m n : ℕ) : ∀ᵐ ω ∂μ, (h : (m : ℝ≥0) ≤ n) → ∀ t,
      rowCont hB m (progressiveRow hu U hU m) t ω =
        rowCont hB n (progressiveRow hu U hU n) (min t m) ω := by
    by_cases h : (m : ℝ≥0) ≤ n
    · simpa only [progressiveRow_horizon hu U hU h] using
        (rowCont_horizon hB h (progressiveRow hu U hU n)).mono fun ω hω _ ↦ hω
    · exact .of_forall fun _ hh ↦ (h hh).elim
  filter_upwards [ae_all_iff.mpr (fun m ↦ ae_all_iff.mpr (he m))]
    with ω hω n t ht
  have hn : (⌈t⌉₊ : ℝ≥0) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr ht : ⌈t⌉₊ ≤ n)
  simpa only [progressiveIntegral, min_eq_left (Nat.le_ceil t)] using hω ⌈t⌉₊ n hn t

theorem progressiveIntegral_horizon (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      progressiveIntegral hu U hU hB t ω =
        rowCont hB T (progressiveRow hu U hU T) t ω := by
  obtain ⟨n, hn⟩ := exists_nat_ge T
  filter_upwards [progressiveIntegral_integer hu U hU hB,
    rowCont_horizon hB hn (progressiveRow hu U hU n)] with ω hi hh t ht
  rw [progressiveRow_horizon hu U hU hn] at hh
  exact (hi n t (ht.trans hn)).trans (by simpa only [min_eq_left ht] using (hh t).symm)

theorem progressiveIntegral_measurable (hB : BrownianFiltration μ ℱ B) (t : ℝ≥0) :
    Measurable (progressiveIntegral hu U hU hB t) :=
  ((rowCont_adapted hB _ _ t).mono (ℱ.le t)).measurable

theorem progressiveIntegral_continuous (hB : BrownianFiltration μ ℱ B) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ progressiveIntegral hu U hU hB t ω) := by
  filter_upwards [progressiveIntegral_integer hu U hU hB,
    ae_all_iff.mpr (fun n : ℕ ↦ rowCont_continuous hB n (progressiveRow hu U hU n))]
    with ω hi hc
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  apply (hc n).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact hi n s hs.le

/-- A bounded progressive row of unit predictable energy produces a
Brownian motion on its original ground. This construction supplies the
process and all finite-horizon integral identities; the caller supplies
only the primitive row and its unit-norm identity. -/
theorem progressiveIntegral_isBrownian (hB : BrownianFiltration μ ℱ B)
    (henergy : ∀ T, rowEnergyDensity (progressiveRow (μ := μ) hu U hU T)
      =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1) :
    IsBrownianReal (progressiveIntegral hu U hU hB) μ := by
  apply isBrownian_of_unit_rows hB _ (progressiveIntegral_continuous hu U hU hB)
  intro T
  refine ⟨progressiveRow hu U hU T, henergy T, fun t ht ↦ ?_⟩
  exact (progressiveIntegral_horizon hu U hU hB T).mono fun ω hω ↦ hω t ht

end
end MindFormal.A699Shared
