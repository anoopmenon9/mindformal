import MindFormal.Run.A881RecallReports.Joint
import MindTag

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

/-- Native II acquisition and retention, followed on the same run by the
sharp two-coordinate 22.4 bound, produce the first permitted wrong-detail
V answer. The alternative remains externally absent during recall while
internally active. Both detail outputs qualify; the printed probe
premises suppress every other enabled output. The joint good event also
supports the actual recall and learned-confidence means in 22.5. -/
@[clause "05.22" 3]
theorem result_05_22_3_L886 (floor : A674GeneralNoise.FloorOnly E)
    (aH aL : A) (eH dH cH : Fin (N aH)) (eL dL cL : Fin (N aL))
    (H : ℝ≥0) (DH : DetailLearningData E aH eH dH cH H) (DL : DetailData E aL eL dL cL H)
    (G : Set Ω) (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G)
    (R : RecallSetup E aH aL G) (C : ConfidenceSetup E aH aL G)
    (hH : ∀ ω ∈ G, LearnedDetailPremises E aH eH dH cH H DH ω)
    (hL : ∀ ω ∈ G,
      DetailProbePremises E aL eL dL cL H DL.k DL.s DL.h DL.eb DL.dT DL.b DL.J₀ DL.Xc (DL.Jcmp ω) ω ∧
      DL.signal E aL eL dL cL H ω < -detailError E aL DL.h DL.eb DL.dT DL.b) :
    let dF := earliestRecall E aL R.zL R.Jhi R.Sminus R.bL ((R.H : ℝ) - R.s) -
      latestRecall E aH R.zH R.Jlo R.Splus R.bH
    let dC := C.F (confidenceLower E aH C.oH C.QH C.hnH C.h C.yH C.θH C.eH C.dH C.bH) -
      C.F (confidenceUpper E aL C.oL C.QL C.hnL C.h C.yL C.θL C.eL C.dL C.bL)
    let ΔT := ∫ ω, nativeFirstDeadline E aL R.iL R.H R.s ω -
      nativeFirstDeadline E aH R.iH R.H R.s ω ∂μ
    let ΔC := ∫ ω, nativeRating E aH C.H C.kH C.decodeH ω - nativeRating E aL C.H C.kL C.decodeL ω ∂μ
    (∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search DH.k).event = some ((DH.s : ℝ) + DH.h, eH) ∧
      ((nativeClock E aL H ω false).search DL.k).event = some ((DL.s : ℝ) + DL.h, dL)) ∧
    dF * (1 - ε) - ((R.H : ℝ) - R.s) * ε ≤ ΔT ∧
    dC * (1 - ε) - ε ≤ ΔC ∧
    μ.real (nativeDetailCorrect E aH dH H DH.k) ≤ ε ∧
    1 - ε ≤ μ.real (nativeDetailCorrect E aL dL H DL.k) ∧
    (0 < dF * (1 - ε) - ((R.H : ℝ) - R.s) * ε ∧ 0 < dC * (1 - ε) - ε ∧ ε < 1 / 2 →
      0 < ΔT ∧ 0 < ΔC ∧
      μ.real (nativeDetailCorrect E aH dH H DH.k) < μ.real (nativeDetailCorrect E aL dL H DL.k)) ∧
    (∀ᵐ ω ∂μ, ω ∈ G →
      DH.toDetailData.approximation E aH eH dH cH H ω ∧
      DL.approximation E aL eL dL cL H ω ∧
      ∀ u ∈ Icc (0 : ℝ) DH.s, u ∈ DH.episodes →
        E.observed.input u.toNNReal ω aH eH = 0 ∧ 0 < activityPath E aH eH ω u) := by
  exact native_recall_dissociation E floor aH aL eH dH cH eL dL cL H DH DL G hG ε hprob R C hH hL

end
end MindFormal.A881RecallReports
