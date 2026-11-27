import MindFormal.Run.CountableScopeRepair.WindowEstimates
import MindFormal.Tools.GroupsWorld.RowEnergy
import MindFormal.Tools.CompanionFoundations.DriftCovariance
set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open CountableScopeRepair CountableScopeRepair.OriginalWindows
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 × Ω → J → ℝ}

/-- The printed full-horizon second moment is imposed on the actual loading,
not on a uniform coefficient envelope or a stopped solution. -/
def fullRow (hσ : ∀ j, MemLp (fun z ↦ σ z j) 2 (predMeasure ℱ μ H)) :
    OriginalRow ℱ μ H J :=
  rowOfMemLp H (fun j z ↦ σ z j) hσ (HasSum.summable (hasSum_fintype _))

theorem fullRow_native
    (hσ : ∀ j, MemLp (fun z ↦ σ z j) 2 (predMeasure ℱ μ H)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∀ j, fullRow hσ j (t, ω) = σ (t, ω) j :=
  ae_time_of_pred (ae_all_iff.mpr fun j ↦
    rowOfMemLp_ae H (fun j z ↦ σ z j) hσ (HasSum.summable (hasSum_fintype _)) j)

/-- A native window is exactly the stopping restriction of the full L² row.
Both sides are predictable representatives; the native coefficient is used
only to prove their equality, not assumed to identify their integrals. -/
theorem window_eq_restriction (w : Window hB H X σ)
    (hσ : ∀ j, MemLp (fun z ↦ σ z j) 2 (predMeasure ℱ μ H)) :
    w.row = restrictRow H (stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet w.stopping) (fullRow hσ) := by
  let f := restrictRow H (stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)))
    (measurableSet_stopSet w.stopping) (fullRow hσ)
  have he : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∀ j, w.row j (t, ω) = f j (t, ω) := by
    filter_upwards [w.row_native, fullRow_native hσ,
      ae_time_of_pred (ae_all_iff.mpr fun j ↦
        coeFn_indicatorCLM (stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)))
          (measurableSet_stopSet w.stopping) (fullRow hσ j))] with ω hw hf hi
    filter_upwards [hw, hf, hi] with t hw hf hi j
    change w.row j (t, ω) = restrictPred _ _ (fullRow hσ j) (t, ω)
    rw [hi j, hw j]
    have hm : (t, ω) ∈ stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)) ↔
        t ≤ w.time ω := WithTop.coe_le_coe
    by_cases ht : t ≤ w.time ω
    · rw [ite_eq_left ht, indicator_of_mem (hm.mpr ht), hf j]
    · rw [ite_eq_right ht, indicator_of_notMem (hm.not.mpr ht)]
  have hp := ae_pred_of_time (ℱ := ℱ) (H := H)
    (P := fun z ↦ ∀ j, w.row j z = f j z) (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        (Lp.stronglyMeasurable (w.row j)).measurableSet_eq_fun
          (Lp.stronglyMeasurable (f j))) he
  apply Subtype.ext
  funext j
  exact Lp.ext (hp.mono fun _ h ↦ h j)

/-- Localization identifies the genuine full process with its full L²
integral. No limit of covariances at random window indices is taken. -/
theorem windows_identify_full (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H)
    (hσ : ∀ j, MemLp (fun z ↦ σ z j) 2 (predMeasure ℱ μ H)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, X t ω = rowCont hB H (fullRow hσ) t ω := by
  have hs (k : ℕ) := rowCont_stopSet hB H (fullRow hσ) (w k).stopping
  have hi (k : ℕ) := (w k).path_native
  filter_upwards [cover, ae_all_iff.mpr hs, ae_all_iff.mpr hi] with ω ⟨k, hk⟩ hs hi t ht
  have h := hs k t
  rw [← window_eq_restriction (w k) hσ, hi k t ht] at h
  have hstop : stopTime ((w k).time ω : WithTop ℝ≥0) t = min t ((w k).time ω) := by
    apply WithTop.coe_injective
    simp only [coe_stopTime, WithTop.coe_min]
  change X (min t ((w k).time ω)) ω =
    rowCont hB H (fullRow hσ) (stopTime ((w k).time ω : WithTop ℝ≥0) t) ω at h
  rw [hstop] at h
  simpa only [hk, min_eq_left ht] using h

theorem full_covariance_path
    {δ : ℝ≥0 × Ω → J → ℝ}
    (hσ : ∀ j, MemLp (fun z ↦ σ z j) 2 (predMeasure ℱ μ H))
    (hδ : ∀ j, MemLp (fun z ↦ δ z j) 2 (predMeasure ℱ μ H))
    {t : ℝ≥0} (ht : t ≤ H) :
    rowCovPath (fullRow hσ) (fullRow hδ) t =ᵐ[μ]
      fun ω ↦ ∫ s in Ioc 0 t, ∑' j, σ (s, ω) j * δ (s, ω) j ∂timeMeasure := by
  filter_upwards [fullRow_native hσ, fullRow_native hδ] with ω hf hg
  change (∫ s in Ioc 0 (min t H), rowCovDensity (fullRow hσ) (fullRow hδ) (s, ω)
    ∂timeMeasure) = _
  rw [min_eq_left ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht) hf,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht) hg] with s hf hg
  exact tsum_congr fun j ↦ by rw [hf j, hg j]

end
end MindFormal.A876FoundationsRepair
