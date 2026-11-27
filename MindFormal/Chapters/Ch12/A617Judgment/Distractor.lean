import MindFormal.Example.A617Judgment.EpisodeDistractorNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory Episodes EpisodeFamily Distractor
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 15.9.54; L620. PN2's native existential deficit witness, supplementing
the retained general E1--E4 algebra. A balanced single-atom curriculum is
installed on two exposed ports, with a third port never presented during
training. The full three-port NC1 equations start at zero. Finite acquisition,
blank and query parameters are constructed, including positive original
activity/relation/value innovations, both II writers and continuing III.
The two fresh presentations share these parameters and the same fixed A3
unit; only the query of the unrelated third port changes. No denominator is
re-fitted to a trial. One measurable event of probability at least .98
certifies the full acquired matrix and both actual reads: the named outcome
is within .01 of 1 before load and 4/9 after load, hence has a strict deficit.
All three ports enter the pool, row/cap estimates and noise price. No inverse
of the zero training occupancy of the added port is formed; its complete
binding loss remains in the native dynamics. The primitive clock is admitted
on the original Brownian ground; no successful path or read is a premise. -/
@[clause "15.9" 54]
theorem result_15_9_54_L620
    (B : EquationGround Ω (Coord 3)) (hB : CompletedEquationGround B)
    (clock : SingleClock B) :
    ∃ C : PaddedTrainingRead singleQ singleOccupancy,
      QuietMargins C ∧ 0 < fixedUnit C ∧ NativeNamedDeficit C B hB clock := by
  obtain ⟨C,V⟩ := finite_quiet_certificate
  have hs : 0 < fixedUnit C := lt_of_lt_of_le (by norm_num) (quiet_score V).1
  exact ⟨C,V,hs,native_named_deficit V B hB clock⟩

end
end MindFormal.A617Judgment
