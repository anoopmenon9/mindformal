import MindFormal.Example.A666Repairs.NativeBounds
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice A641Practice.Symmetric
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- P: RD2's two physical native preparations.
H: A completed original finite Brownian ground and a
positive upper bound for the positive noise amplitude.
C: Construct both different entering arrays, admitted
coefficients, original drivers, zero-floor solutions and
native calendars with transported physical priorities.
Their inputs read their own strict-past action returns
at every horizon, with the positive delay retained.
Their baseline records and laws agree exactly at every
horizon, off all enclosure events, hence all four fixed
law tests agree. One fixed physical probe has different
native response probabilities. No baseline test is
asserted to pass, and no invariant law is asserted. -/
@[clause "24.6" 2]
theorem result_24_6_2_L667 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    {upper : ℝ} (hu : 0 < upper) :
    ∃ noise, ∃ hn : 0 < noise, noise < upper ∧
      (∀ changed first H, (nativePreparation B hB noise hn changed first H).Valid H) ∧
      (∀ changed H, (nativePreparation B hB noise hn changed true H).entering ≠
        (nativePreparation B hB noise hn changed false H).entering) ∧
      (∀ H K ω, (nativePreparation B hB noise hn false true H).baselineAt K ω=
        (nativePreparation B hB noise hn false false H).baselineAt K ω) ∧
      (∀ H K, (nativePreparation B hB noise hn false true H).baselineLaw K=
        (nativePreparation B hB noise hn false false H).baselineLaw K) ∧
      (∀ {Values : Type*} (tests : Fin 4 → Measure BaselineRecordType → Values), ∀ H K j,
        tests j ((nativePreparation B hB noise hn false true H).baselineLaw K)=
          tests j ((nativePreparation B hB noise hn false false H).baselineLaw K)) ∧
      (∀ changed first H, PhysicalReturns
        (nativePreparation B hB noise hn changed first H) changed H) ∧
      B.μ.real ((nativePreparation B hB noise hn true false Preparation.horizon).answered
        semanticProbe (1/10) (duration/100) horizon) <
        B.μ.real ((nativePreparation B hB noise hn true true Preparation.horizon).answered
          semanticProbe (1/10) (duration/100) horizon) := by
  let := B.probability
  obtain ⟨noise,hn,hu,hv,hd,hr,hl,hhi,hlo,_,_,_⟩ :=
    finite_native_pair B hB hu (by norm_num : (0:ℝ)<1/4)
  refine ⟨noise,hn,hu,hv,hd,hr,hl,?_,physical_returns_at B hB noise hn,?_⟩
  · intro Values tests H K j
    rw [hl H K]
  · have hs : (nativePreparation B hB noise hn true false Preparation.horizon).answered
        semanticProbe (1/10) (duration/100) horizon ⊆
      (nativePreparation B hB noise hn true false Preparation.horizon).understood
        semanticProbe (1/10) (duration/100) horizon := by
      rintro ω ⟨t,ht,q,hq,hc,hi,_⟩
      exact ⟨t,ht,q,hq,hc,hi⟩
    have hm := measureReal_mono (μ:=B.μ) hs
    linarith

/-- P: RD2.1's finite selective physical pair.
H: A completed finite original Brownian ground, a
positive noise upper bound and any positive epsilon.
C: Construct two admitted, distinct physical entering
preparations with full II/III, moving gain, D4 and the
sole zero activity floor. Native priorities, clocks,
records, pulses, original loadings and strict-past
actual-act returns are transported and verified.
One fixed physical instrument has high changed-probe
response in the first preparation, low understanding
in the second, and low controls in both. All bounds
hold for the prescribed epsilon on constructed native
events; baseline equality is exact off those events.
These are initialized meanings, with no acquisition
or stationary-law assertion. -/
@[clause "24.6" 3]
theorem result_24_6_3_L667 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) : PairClaim B hB upper p :=
  finite_native_pair B hB hu hp

end
end MindFormal.A666Repairs
