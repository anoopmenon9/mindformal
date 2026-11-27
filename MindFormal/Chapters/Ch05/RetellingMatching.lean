import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The complete forcing and original-innovation contributions at the
realized clock, including the terminal factor inside the noise expression. -/
def historyRemainder (μ F ξ : ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0 : ℝ)..t, doseKernel μ t s*F s)+
    (ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s)

/-- Exact mismatch of losses on two full native histories. The initial
contrasts, all other-column forcing, and both original innovations remain. -/
theorem detail_change_difference (G K : PhysicalGlobalData N n T Λ)
    (d b c d' b' c' : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (detail G d b c t-detail G d b c 0)-(detail K d' b' c' t-detail K d' b' c' 0) =
      (doseRetention (detailLoss G d c) t-1)*detail G d b c 0-
        (doseRetention (detailLoss K d' c') t-1)*detail K d' b' c' 0+
      (historyRemainder (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c) t-
        historyRemainder (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t) := by
  have hG := detail_history G d b c ht
  have hK := detail_history K d' b' c' ht
  unfold historyRemainder
  linear_combination hG-hK

/-- The corresponding source mismatch explicitly keeps each receiver's
own clock. Being equally old or equally valued has not equated these clocks. -/
theorem source_change_difference (G K : PhysicalGlobalData N n T Λ)
    (i j l i' j' l' : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (source G i j l t-source G i j l 0)-(source K i' j' l' t-source K i' j' l' 0) =
      (doseRetention (ProjectedHistory.loss G i) t-1)*source G i j l 0-
        (doseRetention (ProjectedHistory.loss K i') t-1)*source K i' j' l' 0+
      (historyRemainder (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l) t-
        historyRemainder (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t) := by
  have hG := source_history G i j l ht
  have hK := source_history K i' j' l' ht
  unfold historyRemainder
  linear_combination hG-hK

/-- Matching means matching the complete coefficients and original
innovation paths on the interval, not supplying matched loss or a V report. -/
def matchedHistory (μ F ξ ν Q ζ : ℝ → ℝ) (t : ℝ) : Prop :=
  EqOn μ ν (Icc 0 t) ∧ EqOn F Q (Icc 0 t) ∧ EqOn ξ ζ (Icc 0 t)

private theorem matched_integral {μ ν : ℝ → ℝ} {t : ℝ}
    (h : EqOn μ ν (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (∫ u in (0 : ℝ)..s, μ u) = ∫ u in (0 : ℝ)..s, ν u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hs.1] at hu
  exact h ⟨hu.1,hu.2.trans hs.2⟩

private theorem matched_retention {μ ν : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : EqOn μ ν (Icc 0 t)) : doseRetention μ t = doseRetention ν t := by
  unfold doseRetention
  rw [matched_integral h ⟨ht,le_rfl⟩]

private theorem matched_kernel {μ ν : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : EqOn μ ν (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    doseKernel μ t s = doseKernel ν t s := by
  unfold doseKernel
  rw [matched_integral h ⟨ht,le_rfl⟩,matched_integral h hs]

private theorem matched_remainder {μ F ξ ν Q ζ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : matchedHistory μ F ξ ν Q ζ t) :
    historyRemainder μ F ξ t = historyRemainder ν Q ζ t := by
  unfold historyRemainder
  have hF : (∫ s in (0 : ℝ)..t, doseKernel μ t s*F s) =
      ∫ s in (0 : ℝ)..t, doseKernel ν t s*Q s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [matched_kernel ht h.1 hs,h.2.1 hs]
  have hN : (∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s) =
      ∫ s in (0 : ℝ)..t, doseKernel ν t s*ν s*ζ s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [matched_kernel ht h.1 hs,h.1 hs,h.2.2 hs]
  rw [hF,hN,h.2.2 ⟨ht,le_rfl⟩]

/-- Sufficient exact matching for detail loss. Full forcing includes all
later alternative support and every other column through the actual run. -/
theorem matched_detail_loss (G K : PhysicalGlobalData N n T Λ)
    (d b c d' b' c' : Fin N) {t : ℝ} (ht : 0 ≤ t)
    (h0 : detail G d b c 0 = detail K d' b' c' 0)
    (h : matchedHistory (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c)
      (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t) :
    detail G d b c t-detail G d b c 0 = detail K d' b' c' t-detail K d' b' c' 0 := by
  have he := detail_change_difference G K d b c d' b' c' ht
  rw [matched_retention ht h.1,matched_remainder ht h,h0] at he
  linear_combination he-h0

/-- Sufficient exact matching for the source distinction, allowing two
different receivers. Equal source-link loss alone makes no V-report claim. -/
theorem matched_source_loss (G K : PhysicalGlobalData N n T Λ)
    (i j l i' j' l' : Fin N) {t : ℝ} (ht : 0 ≤ t)
    (h0 : source G i j l 0 = source K i' j' l' 0)
    (h : matchedHistory (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l)
      (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t) :
    source G i j l t-source G i j l 0 = source K i' j' l' t-source K i' j' l' 0 := by
  have he := source_change_difference G K i j l i' j' l' ht
  rw [matched_retention ht h.1,matched_remainder ht h,h0] at he
  linear_combination he-h0
/-- The exact history criterion for any declared tolerance on loss.
The criterion reads complete coefficients and original innovations, not the
unknown final loss or a reported-consistency outcome. -/
theorem detail_loss_tolerance (G K : PhysicalGlobalData N n T Λ)
    (d b c d' b' c' : Fin N) {t : ℝ} (ht : 0 ≤ t) (tolerance : ℝ) :
    |(detail G d b c t-detail G d b c 0)-(detail K d' b' c' t-detail K d' b' c' 0)| ≤ tolerance ↔
    |(doseRetention (detailLoss G d c) t-1)*detail G d b c 0-
        (doseRetention (detailLoss K d' c') t-1)*detail K d' b' c' 0+
      (historyRemainder (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c) t-
        historyRemainder (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t)| ≤ tolerance := by
  rw [detail_change_difference G K d b c d' b' c' ht]

theorem source_loss_tolerance (G K : PhysicalGlobalData N n T Λ)
    (i j l i' j' l' : Fin N) {t : ℝ} (ht : 0 ≤ t) (tolerance : ℝ) :
    |(source G i j l t-source G i j l 0)-(source K i' j' l' t-source K i' j' l' 0)| ≤ tolerance ↔
    |(doseRetention (ProjectedHistory.loss G i) t-1)*source G i j l 0-
        (doseRetention (ProjectedHistory.loss K i') t-1)*source K i' j' l' 0+
      (historyRemainder (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l) t-
        historyRemainder (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t)| ≤ tolerance := by
  rw [source_change_difference G K i j l i' j' l' ht]

end
end MindFormal.Retelling
