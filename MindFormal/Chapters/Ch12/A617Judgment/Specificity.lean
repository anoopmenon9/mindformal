import MindFormal.Example.A617Judgment.EpisodeSpecificity
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory Episodes EpisodeFamily
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 15.9.41; L620. P: the original completed finite Brownian experiment
and its balanced binary physical episode clock. H: the two exponential
holds have rates one; the physical reporting policy always reports a true
description and chooses the specific description on exactly the first
outcome episodes. C: a finite plain-start native acquisition, blank and
query with both writers, strictly positive independent activity/relation/
value innovations, full pool and no reset. One measurable event has any
prescribed positive failure allowance, all-prefix N3 matrix control and
the N5 activity cap; on it both fixed-unit reads have error below 1/8,
and the specific read exceeds the general read by more than 1/4, although
the interpreted physical probabilities are 3/4 and one and C is a subset
of H. Neither successful acquisition nor a desired read is a premise.
This is the stated selective-reporting counterexample; changing coverage
changes its physical world. The unit is declared before this query. -/
@[clause "15.9" 41]
theorem result_15_9_41_L620
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Specificity.Q.markLaw 1 (by norm_num) Specificity.cap))
    {qfail : ℝ} (hqfail : 0 < qfail) :
    (∀ h, h ∈ Specificity.report h) ∧
      (Specificity.specific ⊆ Specificity.general ∧
        Specificity.physicalProbability {0} = 3/4 ∧
        Specificity.physicalProbability Finset.univ = 1) ∧
      Specificity.NativeCertificate B hB clock qfail :=
  ⟨Specificity.truthful,Specificity.interpretation,Specificity.native_specificity B hB clock hqfail⟩

end
end MindFormal.A617Judgment
