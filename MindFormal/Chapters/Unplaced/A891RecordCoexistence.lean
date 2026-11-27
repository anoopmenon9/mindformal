import MindFormal.Chapters.Unplaced.A891RecordCoexistence.Scope
import MindTag

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630NativeMargins
open scoped NNReal
universe v

variable {Ω A J X I R S : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [MeasurableSpace X] [Finite X] [Countable R] [Countable S]

/-- 19.14.1, ORDER L894. P: any complete admitted OM1 continuation and
its declared finite record instrument; full II/III/D4, self pool, causal
returns and both native clock histories remain in that continuation.
H: connectedness is on the actual positive record vertices only. The
binary numerical comparison supplies its fair-source reception reference
and complete joint source/report TV bill, including missing reports, with
the printed strict nonvacuity condition. No factorization of actual reports
is assumed. C: discard exactly zero-mass atoms; common information and
knowledge retain their finite component contracts. Every actual common
variable is constant on supported vertices and AE; null labels are free.
The agreement and correct-coordination bounds use exactly the printed bill.
For the compatible existence case, construct a native group and regulator
from fixed physical preparation, a declared fresh F0 reception primitive
and the original finite Brownian ground. III acquires timed act reports;
both focus and output races are native, and the complete total-read bill
is proved zero. Actual gain changes on a positive original-source tube;
the full report law is not restricted to that tube. Signed W/v stay
uncapped; only activity has the zero floor. The bounded causal world is
chosen only in this existence part; the general connected channel stays
arbitrary. The old conditional-independence tag and CM5 corner are retained
as inherited scoped results. Supplied proof steps: none. -/
@[clause "19.14" 1]
theorem result_19_14_1_L894
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := X) (I := I) E.observed) (K : Type v) :
    Clause (R := R) (S := S) E D K :=
  full_scope E D K

end
end MindFormal.A891RecordCoexistence
