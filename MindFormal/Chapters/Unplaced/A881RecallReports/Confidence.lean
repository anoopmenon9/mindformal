import MindFormal.Run.A881RecallReports.ConfidenceComparison
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The declared same-question competitor sets are nonempty and exclude the recalled account. Every competitor has its own full target and original-innovation error, so the strongest account can change. The fixed monotone scale has a strict category gap; printed learned-scale calibration and score margins at the actual release yield literal V rating records and their bounded-error mean comparison. Unrelated contents remain in the dynamics and full pools. -/
@[clause "05.22" 2]
theorem result_05_22_2_L886
    (aH aL : A) (oH : Fin (N aH)) (oL : Fin (N aL))
    (QH : Finset (Fin (N aH))) (QL : Finset (Fin (N aL)))
    (hnH : QH.Nonempty) (hnL : QL.Nonempty)
    (H : ℝ≥0) (kH kL : ℕ) (sH sL h : ℝ)
    (yH θH eH dH bH : Fin (N aH) → ℝ) (yL θL eL dL bL : Fin (N aL) → ℝ)
    (F : ℝ → ℝ) (hF : Monotone F)
    (decodeH : Fin (N aH) → ℝ) (decodeL : Fin (N aL) → ℝ)
    (hdH : ∀ i, decodeH i ∈ Icc (0 : ℝ) 1) (hdL : ∀ i, decodeL i ∈ Icc (0 : ℝ) 1)
    (labelH : Ω → Fin (N aH)) (labelL : Ω → Fin (N aL))
    (hHlo : ∀ i, (E.normal.range aH).lower (.inr (.inl i)) = some 0)
    (hHup : ∀ i, (E.normal.range aH).upper (.inr (.inl i)) = none)
    (hLlo : ∀ i, (E.normal.range aL).lower (.inr (.inl i)) = some 0)
    (hLup : ∀ i, (E.normal.range aL).upper (.inr (.inl i)) = none)
    (hsH : 0 ≤ sH) (hsL : 0 ≤ sL) (hh : 0 < h)
    (hhorH : sH + h ≤ H) (hhorL : sL + h ≤ H)
    (hgap : 0 < F (confidenceLower E aH oH QH hnH h yH θH eH dH bH) -
      F (confidenceUpper E aL oL QL hnL h yL θL eL dL bL))
    (G : Set Ω) (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G)
    (hgood : ∀ ω ∈ G,
      RatingReportPremises E aH oH QH hnH H kH sH h F decodeH (labelH ω) yH θH eH dH bH ω ∧
      RatingReportPremises E aL oL QL hnL H kL sL h F decodeL (labelL ω) yL θL eL dL bL ω) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search kH).event = some (sH + h, labelH ω) ∧
      ((nativeClock E aL H ω false).search kL).event = some (sL + h, labelL ω) ∧
      F (confidenceLower E aH oH QH hnH h yH θH eH dH bH) -
        F (confidenceUpper E aL oL QL hnL h yL θL eL dL bL) ≤
          nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω) ∧
    (F (confidenceLower E aH oH QH hnH h yH θH eH dH bH) -
      F (confidenceUpper E aL oL QL hnL h yL θL eL dL bL)) * (1 - ε) - ε ≤
      ∫ ω, nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω ∂μ := by
  exact native_confidence_comparison E aH aL oH oL QH QL hnH hnL H kH kL sH sL h yH θH eH dH bH yL θL eL dL bL F hF decodeH decodeL hdH hdL labelH labelL hHlo hHup hLlo hLup hsH hsL hh hhorH hhorL hgap G hG ε hprob hgood

end
end MindFormal.A881RecallReports
