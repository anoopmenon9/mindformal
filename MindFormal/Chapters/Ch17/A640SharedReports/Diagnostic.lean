import MindTag
import MindFormal.Example.A640SharedReports.DiagnosticFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Diagnostic
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]

/-- L642 common acquired diagnostic. P: the common original Brownian
ground and its completeness. H: the same printed positive perturbation
range. Steps: none. C: after the same zero-start preparation a separately
constructed common p=q=.1 query, with no h input, succeeds with probability
at least 255/256 in A and at most 1/256 in B. The native majority logical
bits are respectively true and false. Any defined remaining three bits
therefore give distinct full patterns. No other standard is inferred and
this separate world contributes no information to the scored pair channel. -/
@[clause "19.28" 56]
theorem result_diagnostic_L642 {epsilon:ℝ} (he:0<epsilon)
    (hemax:epsilon ≤ Pair.perturbation) (B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ)
    (hB:BrownianFiltration μ ℱ B) (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    ∃ hn:0<Pair.amplitude,∃ F:Family he hn hB,
      255/256 ≤ μ.real {ω | useBit (r:=F.run) ω 0=true} ∧
      μ.real {ω | useBit (r:=F.run) ω 1=true} ≤ 1/256 ∧
      logicalBit F 0=true ∧ logicalBit F 1=false ∧ logicalBit F 0≠logicalBit F 1 ∧
      ∀ otherA otherB:Bool×Bool×Bool,(logicalBit F 0,otherA)≠(logicalBit F 1,otherB):=by
  obtain ⟨hn,⟨F⟩⟩:=family he hemax hB hnull
  have h:=logical_bits F
  refine ⟨hn,F,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  intro otherA otherB heq
  exact h.2.2.2.2 (congrArg Prod.fst heq)

end
end MindFormal.A640SharedReports.Source.Diagnostic
