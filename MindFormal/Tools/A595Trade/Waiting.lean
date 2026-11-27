import MindFormal.Tools.A595Trade.Blocks
import MindFormal.Tools.GroupsWorld.CertifiedWaiting
import MindFormal.Tools.SparseAgreement.Waiting
set_option linter.style.header false

/-! Whole-run completion cost is the integral of the unfinished indicators.
A telescoping rank budget proves the bound for dependent encounters. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem progress_probability (past : MeasurableSpace Ω) (hsub : past ≤ mΩ)
    {unfinished progress : Set Ω} (hu : MeasurableSet[past] unfinished)
    (hp : MeasurableSet[mΩ] progress) {p : ℝ}
    (hl : ∀ᵐ ω ∂μ, ω ∈ unfinished → p ≤
      μ[progress.indicator (1 : Ω → ℝ) | past] ω) :
    p * μ.real unfinished ≤ μ.real progress := by
  have h := GroupsWorld.certified_survival_step (mΩ := mΩ) hsub hu hp
    (Subset.refl (unfinished \ progress)) hl
  have hd := measureReal_inter_add_sdiff (μ := μ) (s := unfinished) hp
  have hm := measureReal_mono (μ := μ) (inter_subset_right : unfinished ∩ progress ⊆ progress)
  linarith

theorem expected_completion_blocks {N K L : ℕ} (h : ℕ → Ω → Finset ℕ)
    (hr : ∀ᵐ ω ∂μ, RankRoute N K (fun m ↦ h m ω))
    (hL : ∀ᵐ ω ∂μ, deficit N K (h 0 ω) = L)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ m, past m ≤ mΩ)
    (hu : ∀ m, MeasurableSet[past m] {ω | h m ω ≠ top N K})
    (hm : ∀ m, MeasurableSet {ω | h (m+1) ω ≠ h m ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ m, ∀ᵐ ω ∂μ, h m ω ≠ top N K → p ≤
      μ[({ω | h (m+1) ω ≠ h m ω}).indicator (1 : Ω → ℝ) | past m] ω) :
    (∫⁻ ω, SparseAgreement.extendedWait (fun m ↦ {ω | h m ω ≠ top N K}) ω ∂μ) ≤
      ENNReal.ofReal ((L : ℝ) / p) := by
  let E := fun m ↦ {ω | h m ω ≠ top N K}
  let P := fun m ↦ {ω | h (m+1) ω ≠ h m ω}
  have hi (m : ℕ) : Integrable ((P m).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hm m)
  have hbudget (m : ℕ) : (∑ j ∈ Finset.range m, μ.real (P j)) ≤ (L : ℝ) := by
    have he : (∫ ω, ∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω ∂μ) =
        ∑ j ∈ Finset.range m, μ.real (P j) := by
      rw [integral_finsetSum _ (fun j _ ↦ hi j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_indicator (hm j)]
      simp [P]
    rw [← he]
    have hb : (∫ ω, ∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω ∂μ) ≤
        ∫ _ : Ω, (L : ℝ) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ hi j)) (integrable_const _)
      filter_upwards [hr, hL] with ω hrω hLω
      have hb := rankRoute_accounting hrω m
      have hn : progressCount (fun m ↦ h m ω) m ≤ L := by omega
      have hc : (∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω) =
          (progressCount (fun m ↦ h m ω) m : ℝ) := by
        simp only [progressCount, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hh : h (j+1) ω = h j ω <;> simp [P, hh]
      rw [hc]
      exact_mod_cast hn
    simpa using hb
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, μ.real (E j)) ≤ (L : ℝ) / p := by
    rw [le_div_iff₀ hp]
    calc
      _ = ∑ j ∈ Finset.range m, p * μ.real (E j) := by rw [mul_comm, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range m, μ.real (P j) := Finset.sum_le_sum
        (fun j _ ↦ progress_probability (mΩ := mΩ) (past j) (hsub j) (hu j) (hm j) (hl j))
      _ ≤ _ := hbudget m
  rw [SparseAgreement.lintegral_extendedWait (fun m ↦ hsub m _ (hu m))]
  apply ENNReal.tsum_le_of_sum_range_le
  intro m
  change (∑ j ∈ Finset.range m, μ (E j)) ≤ _
  calc
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal (μ.real (E j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (ofReal_measureReal).symm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m, μ.real (E j)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ measureReal_nonneg (μ := μ) (s := E j))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hsum m)

end
end MindFormal.A595Trade
