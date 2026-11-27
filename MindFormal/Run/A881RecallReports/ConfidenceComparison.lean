import MindFormal.Run.A881RecallReports.Confidence

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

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

/-- Calibration is the source's permitted learned scale condition. The
native action itself is proved from scores and the actual later release. -/
structure RatingReportPremises (a : A) (o : Fin (N a)) (Q : Finset (Fin (N a)))
    (hne : Q.Nonempty) (H : ℝ≥0) (k : ℕ) (s h : ℝ) (F : ℝ → ℝ)
    (decode : Fin (N a) → ℝ) (label : Fin (N a))
    (y θ e d b : Fin (N a) → ℝ) (ω : Ω) : Prop
    extends AccountPremises E a o Q s h y θ e d b ω where
  release : (nativeClock E a H ω false).release k = s + h
  carried_release : E.observed.release a ω false ≤ s + h
  enabled : (E.observed.member a).reads.outputs label = true
  qualified : (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω label (s + h).toNNReal
  other_scores : ∀ j, j ≠ label →
    (E.observed.member a).reads.outputs j = true →
    (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω j (s + h).toNNReal →
    nativeOutput E a ω j (s + h).toNNReal < nativeOutput E a ω label (s + h).toNNReal
  calibration : decode label = F (nativeAccountMargin E a o Q hne ω (s + h))

theorem native_confidence_comparison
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
  have hpath : ∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search kH).event = some (sH + h, labelH ω) ∧
      ((nativeClock E aL H ω false).search kL).event = some (sL + h, labelL ω) ∧
      F (confidenceLower E aH oH QH hnH h yH θH eH dH bH) -
        F (confidenceUpper E aL oL QL hnL h yL θL eL dL bL) ≤
          nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω := by
    filter_upwards [native_confidence_interval E aH oH QH hnH H hHlo hHup,
      native_confidence_interval E aL oL QL hnL H hLlo hLup] with ω hH hL hω
    obtain ⟨pH, pL⟩ := hgood ω hω
    have hiH := hH sH h yH θH eH dH bH hsH hh.le hhorH pH.toAccountPremises
    have hiL := hL sL h yL θL eL dL bL hsL hh.le hhorL pL.toAccountPremises
    have evH := native_action_at_release_qualified E aH H ω kH (sH + h) (labelH ω) pH.release
      (by linarith) hhorH pH.carried_release pH.enabled pH.qualified pH.other_scores
    have evL := native_action_at_release_qualified E aL H ω kL (sL + h) (labelL ω) pL.release
      (by linarith) hhorL pL.carried_release pL.enabled pL.qualified pL.other_scores
    refine ⟨evH, evL, ?_⟩
    rw [nativeRating_event E aH H kH decodeH ω _ _ evH,
      nativeRating_event E aL H kL decodeL ω _ _ evL, pH.calibration, pL.calibration]
    exact confidence_category_gap F hF hiH.1 hiL.2
  refine ⟨hpath, ?_⟩
  have hm := bounded_failure_mean hG
    ((nativeRating_integrable E aH H kH decodeH hdH).sub
      (nativeRating_integrable E aL H kL decodeL hdL)) (by linarith : 0 ≤ _ + (1 : ℝ))
    (.of_forall fun ω ↦ by
      have hH := nativeRating_bounds E aH H kH decodeH hdH ω
      have hL := nativeRating_bounds E aL H kL decodeL hdL ω
      change -(1 : ℝ) ≤ nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω
      linarith [hH.1, hL.2])
    (hpath.mono fun _ hω hmem ↦ (hω hmem).2.2) hprob
  simpa only [one_mul, Pi.sub_apply] using hm

end
end MindFormal.A881RecallReports
