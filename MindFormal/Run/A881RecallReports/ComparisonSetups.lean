import MindFormal.Run.A881RecallReports.RecallComparison
import MindFormal.Run.A881RecallReports.ConfidenceComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The source coefficient, clock, calibration and error premises, with no supplied action or mean comparison. -/
structure RecallSetup (aH aL : A) (G : Set Ω) where
  iH : Fin (N aH)
  iL : Fin (N aL)
  H : ℝ≥0
  kH : ℕ
  kL : ℕ
  s : ℝ
  zH : ℝ
  zL : ℝ
  Jlo : ℝ
  Splus : ℝ
  Jhi : ℝ
  Sminus : ℝ
  bH : ℝ
  bL : ℝ
  hHlo : (E.normal.range aH).lower (.inr (.inl iH)) = some 0
  hHup : (E.normal.range aH).upper (.inr (.inl iH)) = none
  hLlo : (E.normal.range aL).lower (.inr (.inl iL)) = some 0
  hLup : (E.normal.range aL).upper (.inr (.inl iL)) = none
  hs : 0 ≤ s
  hsH : s ≤ H
  hbH : 0 ≤ bH
  hbL : 0 ≤ bL
  hHbelow : zH < (E.observed.member aH).reads.actionBar + 4 * bH
  hHabove : (E.observed.member aH).reads.actionBar + 4 * bH < lowerShare E aH Jlo Splus
  hLbelow : zL < (E.observed.member aL).reads.actionBar - 4 * bL
  hhorizon : s + latestRecall E aH zH Jlo Splus bH ≤ H
  hgap : 0 < earliestRecall E aL zL Jhi Sminus bL ((H : ℝ) - s) -
        latestRecall E aH zH Jlo Splus bH
  hgood : ∀ ω ∈ G,
        HighRecallPremises E aH iH H kH s zH Jlo Splus bH ω ∧
        LowRecallPremises E aL iL H kL s zL Jhi Sminus bL ω

theorem RecallSetup.comparison (aH aL : A) (G : Set Ω) (R : RecallSetup E aH aL G)
    (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      (∃ t ∈ Icc R.s (R.s + latestRecall E aH R.zH R.Jlo R.Splus R.bH),
        ((nativeClock E aH R.H ω false).search R.kH).event = some (t, R.iH)) ∧
      earliestRecall E aL R.zL R.Jhi R.Sminus R.bL ((R.H : ℝ) - R.s) ≤
        nativeDeadline E aL R.H R.kL R.s ω ∧
      (upperShare E aL R.Jhi R.Sminus ≤ (E.observed.member aL).reads.actionBar - 4 * R.bL →
        ((nativeClock E aL R.H ω false).search R.kL).event = none)) ∧
    (earliestRecall E aL R.zL R.Jhi R.Sminus R.bL ((R.H : ℝ) - R.s) -
      latestRecall E aH R.zH R.Jlo R.Splus R.bH) * (1 - ε) - ((R.H : ℝ) - R.s) * ε ≤
      ∫ ω, nativeFirstDeadline E aL R.iL R.H R.s ω - nativeFirstDeadline E aH R.iH R.H R.s ω ∂μ :=
  native_recall_comparison E aH aL R.iH R.iL R.H R.kH R.kL R.s R.zH R.zL R.Jlo R.Splus R.Jhi R.Sminus R.bH R.bL ε R.hHlo R.hHup R.hLlo R.hLup R.hs R.hsH R.hbH R.hbL R.hHbelow R.hHabove R.hLbelow R.hhorizon R.hgap G hG hprob R.hgood

/-- The source coefficient, clock, calibration and error premises, with no supplied action or mean comparison. -/
structure ConfidenceSetup (aH aL : A) (G : Set Ω) where
  oH : Fin (N aH)
  oL : Fin (N aL)
  QH : Finset (Fin (N aH))
  QL : Finset (Fin (N aL))
  hnH : QH.Nonempty
  hnL : QL.Nonempty
  H : ℝ≥0
  kH : ℕ
  kL : ℕ
  sH : ℝ
  sL : ℝ
  h : ℝ
  yH : Fin (N aH) → ℝ
  θH : Fin (N aH) → ℝ
  eH : Fin (N aH) → ℝ
  dH : Fin (N aH) → ℝ
  bH : Fin (N aH) → ℝ
  yL : Fin (N aL) → ℝ
  θL : Fin (N aL) → ℝ
  eL : Fin (N aL) → ℝ
  dL : Fin (N aL) → ℝ
  bL : Fin (N aL) → ℝ
  F : ℝ → ℝ
  hF : Monotone F
  decodeH : Fin (N aH) → ℝ
  decodeL : Fin (N aL) → ℝ
  hdH : ∀ i, decodeH i ∈ Icc (0 : ℝ) 1
  hdL : ∀ i, decodeL i ∈ Icc (0 : ℝ) 1
  labelH : Ω → Fin (N aH)
  labelL : Ω → Fin (N aL)
  hHlo : ∀ i, (E.normal.range aH).lower (.inr (.inl i)) = some 0
  hHup : ∀ i, (E.normal.range aH).upper (.inr (.inl i)) = none
  hLlo : ∀ i, (E.normal.range aL).lower (.inr (.inl i)) = some 0
  hLup : ∀ i, (E.normal.range aL).upper (.inr (.inl i)) = none
  hsH : 0 ≤ sH
  hsL : 0 ≤ sL
  hh : 0 < h
  hhorH : sH + h ≤ H
  hhorL : sL + h ≤ H
  hgap : 0 < F (confidenceLower E aH oH QH hnH h yH θH eH dH bH) -
        F (confidenceUpper E aL oL QL hnL h yL θL eL dL bL)
  hgood : ∀ ω ∈ G,
        RatingReportPremises E aH oH QH hnH H kH sH h F decodeH (labelH ω) yH θH eH dH bH ω ∧
        RatingReportPremises E aL oL QL hnL H kL sL h F decodeL (labelL ω) yL θL eL dL bL ω

theorem ConfidenceSetup.comparison (aH aL : A) (G : Set Ω) (R : ConfidenceSetup E aH aL G)
    (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH R.H ω false).search R.kH).event = some (R.sH + R.h, R.labelH ω) ∧
      ((nativeClock E aL R.H ω false).search R.kL).event = some (R.sL + R.h, R.labelL ω) ∧
      R.F (confidenceLower E aH R.oH R.QH R.hnH R.h R.yH R.θH R.eH R.dH R.bH) -
        R.F (confidenceUpper E aL R.oL R.QL R.hnL R.h R.yL R.θL R.eL R.dL R.bL) ≤
          nativeRating E aH R.H R.kH R.decodeH ω - nativeRating E aL R.H R.kL R.decodeL ω) ∧
    (R.F (confidenceLower E aH R.oH R.QH R.hnH R.h R.yH R.θH R.eH R.dH R.bH) -
      R.F (confidenceUpper E aL R.oL R.QL R.hnL R.h R.yL R.θL R.eL R.dL R.bL)) * (1 - ε) - ε ≤
      ∫ ω, nativeRating E aH R.H R.kH R.decodeH ω - nativeRating E aL R.H R.kL R.decodeL ω ∂μ :=
  native_confidence_comparison E aH aL R.oH R.oL R.QH R.QL R.hnH R.hnL R.H R.kH R.kL R.sH R.sL R.h R.yH R.θH R.eH R.dH R.bH R.yL R.θL R.eL R.dL R.bL R.F R.hF R.decodeH R.decodeL R.hdH R.hdL R.labelH R.labelL R.hHlo R.hHup R.hLlo R.hLup R.hsH R.hsL R.hh R.hhorH R.hhorL R.hgap G hG ε hprob R.hgood

end
end MindFormal.A881RecallReports
