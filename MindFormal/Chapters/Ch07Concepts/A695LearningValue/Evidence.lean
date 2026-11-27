import MindFormal.Tools.A695LearningValue.Revealing
import MindFormal.Chapters.Ch07Concepts.Counts
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- P: 10.17.14 / CC9.9. H: an alternative-independent initial complete
history, the two complete-past conditional kernels, and their common joint
noninformative subkernel with mass at least 1-p after every history,
including histories of native acts. C: every measurable randomized reader
of the entire received history and innovations has error at least
(1-p)^K/2. A mind reader is included by measurable composition. The common
history mass is derived by iteration, so separate matching marginals are
not substituted for the printed joint premise. The explicit independent
mark experiment records all mark positions and the perfectly revealed
label; its error attains the lower bound, proving the minimum rounded
opportunity count, the necessary count for every bounded-hazard reader,
and the p=0 and p=1 endpoints. No native learning optimality is asserted. -/
@[clause "10.17" 14]
theorem result_10_17_14_L698 {H : Type*} [MeasurableSpace H]
    (initial : Measure H) [IsProbabilityMeasure initial]
    (K0 K1 Q : ℕ → Kernel H H) [∀ n, IsMarkovKernel (K0 n)]
    [∀ n, IsMarkovKernel (K1 n)] (p : unitInterval)
    (common0 : ∀ n h, Q n h ≤ K0 n h) (common1 : ∀ n h, Q n h ≤ K1 n h)
    (hazard : ∀ n h, ENNReal.ofReal (1 - (p : ℝ)) ≤ Q n h univ) :
    (∀ (K : ℕ) (reader : H → ℝ≥0∞), Measurable reader →
      (∀ h, reader h ≤ 1) → (1 - (p : ℝ)) ^ K / 2 ≤ evidenceError
        (historyDistribution initial K0 K) (historyDistribution initial K1 K) reader) ∧
    (∀ K, evidenceError (revealingLaw K p false) (revealingLaw K p true)
      (revealingReader K) = (1 - (p : ℝ)) ^ K / 2) ∧
    (0 < (p : ℝ) → (p : ℝ) < 1 → ∀ ε, 0 < ε → ε < 1 / 2 → ∀ K,
      ((∃ reader : RevealingHistory K → ℝ≥0∞, Measurable reader ∧
        (∀ h, reader h ≤ 1) ∧ evidenceError (revealingLaw K p false)
          (revealingLaw K p true) reader ≤ ε) ↔
        ⌈Real.log (2 * ε) / Real.log (1 - (p : ℝ))⌉₊ ≤ K)) ∧
    (0 < (p : ℝ) → (p : ℝ) < 1 → ∀ ε, 0 < ε → ∀ K (reader : H → ℝ≥0∞),
      Measurable reader → (∀ h, reader h ≤ 1) → evidenceError
        (historyDistribution initial K0 K) (historyDistribution initial K1 K) reader ≤ ε →
          ⌈Real.log (2 * ε) / Real.log (1 - (p : ℝ))⌉₊ ≤ K) ∧
    (p = 0 → ∀ K, evidenceError (revealingLaw K p false) (revealingLaw K p true)
      (revealingReader K) = 1 / 2) ∧
    (p = 1 → evidenceError (revealingLaw 1 p false) (revealingLaw 1 p true)
      (revealingReader 1) = 0) := by
  have lower := conditional_history_evidence initial K0 K1 Q p.2 common0 common1 hazard
  refine ⟨lower, fun K ↦ revealing_optimal_error K p, ?_, ?_, ?_, ?_⟩
  · intro hp0 hp1 ε hε _ K
    rw [revealing_achieves]
    exact MindFormal.evidence_count hp0 hp1 hε K
  · intro hp0 hp1 ε hε K reader hr hb he
    exact (MindFormal.evidence_count hp0 hp1 hε K).mp ((lower K reader hr hb).trans he)
  · rintro rfl K
    simp [revealing_optimal_error]
  · rintro rfl
    simp [revealing_optimal_error]

end
end MindFormal.A695LearningValue
