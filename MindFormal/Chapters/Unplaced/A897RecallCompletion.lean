import MindFormal.Example.A897RecallCompletion.HiddenDetail
import MindFormal.Run.A897RecallCompletion.Replacement
import MindFormal.Run.A897RecallCompletion.ConfidenceBranches
import MindTag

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

/-- 05.22.3, ORDER L898. P: a complete admitted native experiment with
activity reflected only at zero and signed uncapped links/values. H: the
independent detail setup (22.1)/(22.4), including the full signed II writing
and gap/noise bill, complete self-including pool, actual later V release,
qualification and all rival outputs. C: the internally active alternative
with zero event input is the literal wrong detail answer, with the native
activity-difference error and original-source noise. Setting fluency and
confidence setups are absent: flat confidence and erased speed remain
allowed. The inherited joint dissociation is retained at its extra gaps.
All clock histories, causal inputs, II/III/D4 and original Brownian sources
remain those of E. Supplied proof steps: none. -/
@[clause "05.22" 3]
theorem result_05_22_3_L898 (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H) :
    ∀ᵐ ω ∂μ, LearnedDetailPremises E a e d c H D ω →
      ((nativeClock E a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e) ∧
      D.toDetailData.approximation E a e d c H ω ∧
      ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes →
        E.observed.input u.toNNReal ω a e = 0 ∧ 0 < activityPath E a e ω u :=
  native_replacement E floor a e d c H D

/-- 05.22.2, ORDER L898. P: any complete admitted native experiment,
full self-including pool, II/III/D4, original noise and both native clocks.
H: a predeclared coordinate and fixed monotone rating scale, each procedure's
complete initial/target/noise bounds, actual response release, eligibility,
rival guards and learned calibration, and a paid common good-event bound.
C: native rating actions differ by at least the fixed scale-category gap
on that event; their whole bounded mean includes every failure, nonreport
and unrelated response. The coordinate is either the recalled account's
activity or its lead over the maximum of all declared competitors. Only
the margin branch requires nonempty competitors and their complete budgets;
the activity branch needs no competitor or competing-margin gap, even
when the latter is flat. A flat scale or a common freely crossed activity
threshold can remove the printed positive gap. Supplied proof steps: none. -/
@[clause "05.22" 2]
theorem result_05_22_2_L898 (floor : A674GeneralNoise.FloorOnly E)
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
      ∫ ω, nativeRating E aH H kH decodeH ω - nativeRating E aL H kL decodeL ω ∂μ :=
  native_confidence_branches E floor aH aL oH oL ZH ZL H kH kL sH sL h
    yH θH eH dH bH yL θL eL dL bL F hF decodeH decodeL hdH hdL labelH labelL
    hsH hsL hh hhorH hhorL hgap G hG ε hprob hgood

/-- 05.22.5, ORDER L898. P: any admitted complete native experiment with
finitely many original Brownian sources and general state-dependent loading,
zero-floor-only activity reflection and signed uncapped W/v. H: the independent
full-II learned-detail preparation and a positive-probability complete noise
bill; no supplied product experiment, solver, posterior or success event.
C: construction of the native experiment on original ground times a fair
unobserved bit, with comapped filtration, transported predictable stopped
Itô equations, Normal/FloorOnly reflection, causal receipts, inherited
releases, pulse debt and BOTH pointwise native record identities. The whole
offer record is bit-independent, the actual learned detail has positive
binary report mass, and its exact conditional factual accuracy is one half.
All nonreports and unrelated outputs are retained. Supplied proof steps: none. -/
@[clause "05.22" 5]
theorem result_05_22_5_L898 [Finite J] (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H)
    (G : Set Ω) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G) (heps : ε < 1)
    (hprep : ∀ ω ∈ G, LearnedDetailPremises E a e d c H D ω) :
    let P := completeExperiment_pullback_fst E
    A674GeneralNoise.FloorOnly P ∧
    (∀ T ω a, P.observed.records T ω a = E.observed.records T ω.1 a) ∧
    (∀ t ω a, P.observed.release a ω = E.observed.release a ω.1 ∧
      P.observed.pulseRemaining a ω = E.observed.pulseRemaining a ω.1 ∧
      P.observed.rawMode t ω a = E.observed.rawMode t ω.1 a) ∧
    (∀ ω, recallRecord P H ω = recallRecord E H ω.1) ∧
    IndepFun (recallRecord P H) Prod.snd (hiddenLaw μ) ∧
    (∀ᵐ ω ∂hiddenLaw μ, LearnedDetailPremises E a e d c H D ω.1 →
      ((nativeClock P a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e)) ∧
    0 < (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω ≠ none} ∧
    (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω = some ω.2} /
      (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω ≠ none} = 1 / 2 :=
  native_hidden_detail E floor a e d c H D G ε hprob heps hprep

end
end MindFormal.A897RecallCompletion
