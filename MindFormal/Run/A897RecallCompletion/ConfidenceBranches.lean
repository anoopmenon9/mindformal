import MindFormal.Tools.A897RecallCompletion.RatingCoordinate
import MindFormal.Run.A881RecallReports.ConfidenceComparison
import MindFormal.Run.A674GeneralNoise.Continuation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881RecallReports
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def ratingValue (a : A) (o : Fin (N a)) (Z : RatingCoordinate (Fin (N a)))
    (ω : Ω) (t : ℝ) : ℝ :=
  match Z with
  | .activity => activityPath E a o ω t
  | .margin Q hne => nativeAccountMargin E a o Q hne ω t

def ratingLower (a : A) (o : Fin (N a)) (Z : RatingCoordinate (Fin (N a)))
    (h : ℝ) (y θ e d b : Fin (N a) → ℝ) : ℝ :=
  match Z with
  | .activity => max (comparisonActivity E a h (y o) (θ o) -
      comparisonError E a h (e o) (d o) (b o)) 0
  | .margin Q hne => confidenceLower E a o Q hne h y θ e d b

def ratingUpper (a : A) (o : Fin (N a)) (Z : RatingCoordinate (Fin (N a)))
    (h : ℝ) (y θ e d b : Fin (N a) → ℝ) : ℝ :=
  match Z with
  | .activity => comparisonActivity E a h (y o) (θ o) +
      comparisonError E a h (e o) (d o) (b o)
  | .margin Q hne => confidenceUpper E a o Q hne h y θ e d b

/-- Activity uses only the recalled coordinate's complete initial, target
and original-innovation budgets. The margin branch reuses the complete
competitor calculation, including a changing strongest competitor. -/
theorem native_rating_interval (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (o : Fin (N a)) (Z : RatingCoordinate (Fin (N a))) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ (s h : ℝ) (y θ e d b : Fin (N a) → ℝ),
      0 ≤ s → 0 ≤ h → s + h ≤ H →
      AccountPremises E a o Z.competitors s h y θ e d b ω →
      ratingValue E a o Z ω (s + h) ∈
        Icc (ratingLower E a o Z h y θ e d b) (ratingUpper E a o Z h y θ e d b) := by
  cases Z with
  | margin Q hne =>
    exact native_confidence_interval E a o Q hne H (floor.activity a)
      (fun i ↦ floor.upper a (.inr (.inl i)))
  | activity =>
    filter_upwards [A881NativeBudgets.native_interval_tracking E a o H (floor.activity a o)
      (floor.upper a (.inr (.inl o))), E.observed.physical]
      with ω ht hp s h y θ e d b hs hh hH p
    have ho : o ∈ insert o (RatingCoordinate.activity (C := Fin (N a))).competitors :=
      Finset.mem_insert_self _ _
    have hb := ht s (s + h) hs (by linarith) hH (fun _ ↦ θ o) (y o) (e o) (d o) (b o)
      intervalIntegrable_const (p.noise_nonnegative o ho) (p.start o ho)
      (p.target o ho) (p.noise o ho)
    have hb' : |activityPath E a o ω (s + h) - comparisonActivity E a h (y o) (θ o)| ≤
        comparisonError E a h (e o) (d o) (b o) := by
      simpa only [add_sub_cancel_left, A640SharedReports.expConv_constant
        (E.observed.member a).activity.ν_pos, comparisonActivity, comparisonError] using hb
    have h0 : 0 ≤ activityPath E a o ω (s + h) := (hp a (s + h).toNNReal).1 o
    change activityPath E a o ω (s + h) ∈
      Icc (max (comparisonActivity E a h (y o) (θ o) -
        comparisonError E a h (e o) (d o) (b o)) 0)
        (comparisonActivity E a h (y o) (θ o) + comparisonError E a h (e o) (d o) (b o))
    exact ⟨max_le (by linarith [(abs_le.mp hb').1]) h0,
      by linarith [(abs_le.mp hb').2]⟩

/-- The source's calibration is to the selected coordinate. Native V
selection still requires the actual release, eligibility and rival guards. -/
structure CoordinateReportPremises (a : A) (o : Fin (N a))
    (Z : RatingCoordinate (Fin (N a))) (H : ℝ≥0) (k : ℕ) (s h : ℝ) (F : ℝ → ℝ)
    (decode : Fin (N a) → ℝ) (label : Fin (N a))
    (y θ e d b : Fin (N a) → ℝ) (ω : Ω) : Prop
    extends AccountPremises E a o Z.competitors s h y θ e d b ω where
  release : (nativeClock E a H ω false).release k = s + h
  carried_release : E.observed.release a ω false ≤ s + h
  enabled : (E.observed.member a).reads.outputs label = true
  qualified : (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω label (s + h).toNNReal
  other_scores : ∀ j, j ≠ label →
    (E.observed.member a).reads.outputs j = true →
    (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω j (s + h).toNNReal →
    nativeOutput E a ω j (s + h).toNNReal < nativeOutput E a ω label (s + h).toNNReal
  calibration : decode label = F (ratingValue E a o Z ω (s + h))

/-- Both source-declared confidence readings, with their own bounds and
fixed scale. In the activity branch no competitor, positive competing
margin or margin calibration is imposed. Missing/unrelated native reports
remain in the bounded mean and its full failure bill. -/
theorem native_confidence_branches (floor : A674GeneralNoise.FloorOnly E)
    (aH aL : A) (oH : Fin (N aH)) (oL : Fin (N aL))
    (ZH : RatingCoordinate (Fin (N aH))) (ZL : RatingCoordinate (Fin (N aL)))
    (H : ℝ≥0) (kH kL : ℕ) (sH sL h : ℝ)
    (yH θH eH dH bH : Fin (N aH) → ℝ) (yL θL eL dL bL : Fin (N aL) → ℝ)
    (F : ℝ → ℝ) (hF : Monotone F)
    (decodeH : Fin (N aH) → ℝ) (decodeL : Fin (N aL) → ℝ)
    (hdH : ∀ i, decodeH i ∈ Icc (0 : ℝ) 1) (hdL : ∀ i, decodeL i ∈ Icc (0 : ℝ) 1)
    (labelH : Ω → Fin (N aH)) (labelL : Ω → Fin (N aL))
    (hsH : 0 ≤ sH) (hsL : 0 ≤ sL) (hh : 0 < h)
    (hhorH : sH + h ≤ H) (hhorL : sL + h ≤ H)
    (hgap : 0 < F (ratingLower E aH oH ZH h yH θH eH dH bH) -
      F (ratingUpper E aL oL ZL h yL θL eL dL bL))
    (G : Set Ω) (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G)
    (hgood : ∀ ω ∈ G,
      CoordinateReportPremises E aH oH ZH H kH sH h F decodeH (labelH ω) yH θH eH dH bH ω ∧
      CoordinateReportPremises E aL oL ZL H kL sL h F decodeL (labelL ω) yL θL eL dL bL ω) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search kH).event = some (sH + h, labelH ω) ∧
      ((nativeClock E aL H ω false).search kL).event = some (sL + h, labelL ω) ∧
      F (ratingLower E aH oH ZH h yH θH eH dH bH) -
        F (ratingUpper E aL oL ZL h yL θL eL dL bL) ≤
          nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω) ∧
    (F (ratingLower E aH oH ZH h yH θH eH dH bH) -
      F (ratingUpper E aL oL ZL h yL θL eL dL bL)) * (1 - ε) - ε ≤
      ∫ ω, nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω ∂μ := by
  have hpath : ∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search kH).event = some (sH + h, labelH ω) ∧
      ((nativeClock E aL H ω false).search kL).event = some (sL + h, labelL ω) ∧
      F (ratingLower E aH oH ZH h yH θH eH dH bH) -
        F (ratingUpper E aL oL ZL h yL θL eL dL bL) ≤
          nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω := by
    filter_upwards [native_rating_interval E floor aH oH ZH H,
      native_rating_interval E floor aL oL ZL H] with ω hH hL hω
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
end MindFormal.A897RecallCompletion
