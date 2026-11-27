import MindFormal.Example.A641Practice.SymmetricFinite
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- RD2's finite native pair: every fixed four-test evaluation of the
baseline measured law agrees, while the later answer probabilities differ.
Semantic names and the probe (d,m1,o) stay fixed; the second mind transports
its complete state, loading and priority through Symmetric.encoding. -/
@[clause "24.6" 2]
theorem result_24_6_2_L646 {Ω V : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Symmetric.Coord) (hB : CompletedEquationGround B)
    (test : Fin 4 → Measure Symmetric.BaselineRecordType → V) {upper : ℝ} (hu : 0 < upper) :
    ∃ noise,∃ hn : 0 < noise,noise < upper ∧
      (∀ H : ℝ≥0,
        (fun k ↦ test k (Symmetric.baselineLaw B hB noise hn H true))=
          (fun k ↦ test k (Symmetric.baselineLaw B hB noise hn H false))) ∧
      B.μ.real (Readiness.answeredFrom (Symmetric.experiment B hB noise hn true Preparation.horizon)
        (Symmetric.codedProbe false) (1/10) (Symmetric.duration/100) (fun _ ↦ 0) Symmetric.horizon) <
      B.μ.real (Readiness.answeredFrom (Symmetric.experiment B hB noise hn true Preparation.horizon)
        (Symmetric.codedProbe true) (1/10) (Symmetric.duration/100) (fun _ ↦ 0) Symmetric.horizon) := by
  obtain ⟨noise,hn,hupper,_,hsep⟩ := Symmetric.separated_pair B hB hu
  exact ⟨noise,hn,hupper,fun H ↦ Symmetric.four_tests_equal B hB noise hn H test,hsep⟩

/-- RD2.1 with all 54 original nonzero innovations positive and arbitrarily
small, canonical actual answer/co-awareness reads, positive clearance,
zero/deadline V events, every IV pulse and delayed actual-act primary returns.
Baseline equality is exact on every path and every calendar horizon. -/
@[clause "24.6" 3]
theorem result_24_6_3_L646 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Symmetric.Coord) (hB : CompletedEquationGround B)
    {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) : Symmetric.Claim B hB upper p :=
  Symmetric.finite_pair B hB hu hp

end
end MindFormal.A641Practice
