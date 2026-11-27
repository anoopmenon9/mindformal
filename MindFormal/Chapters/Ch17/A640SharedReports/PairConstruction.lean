import MindTag
import MindFormal.Example.A640SharedReports.PairAcquired

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]

/-- KM1.7--KM1.8 / L642. P: either floor at each of two positions, either
fresh input bit, the common original Brownian ground and its completeness.
H: only the printed positive perturbation interval. Steps: none. C: all
36 positive original scalar noises, zero-start II acquisition, actual
strict-past quench/export reports and the carried learned conjunction are
constructed internally. One measurable event pays the full-state corridor,
both native report races and the h read. The A/B banks below are actual
native banks, not supplied links; the decoder consumes only the two actual
selected labels. Wrong or absent labels remain in the world off the event.
The same constructor covers AA, AB, BA and BB without changing the bars,
rates, clocks, functions or innovation distribution. -/
@[clause "19.28" 25]
theorem result_pair_construction_L642 (floors:Fin 2→Bool) (P Q:Bool)
    {epsilon:ℝ} (he:0<epsilon) (hemax:epsilon ≤ perturbation)
    (B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    0<perturbation ∧ Fintype.card (Fin 2×Sources)=36 ∧
    ∃ hn:0<amplitude,∃ F:Family floors P Q he hn hB,
      255/256 ≤ μ.real F.good ∧
      (∀ ω∈F.good,∀ a,
        sentP (r:=F.run) ω a=(if floors a then false else P) ∧
        sentQ (r:=F.run) ω a=(if floors a then Q else true)) ∧
      (∀ ω∈F.good,∀ a,
        (floors a=false → ∀ i j,
          |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-1/100000| ≤ 11/1000000000) ∧
        (floors a=true → ∀ i j,
          |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j| ≤ 807/1000000000)) ∧
      (∀ ω∈F.good,Certified F.regulator ω ∧ useBit (r:=F.run) ω=ideal floors P Q) ∧
      (floors 0=false → ∀ ω∈F.good,
        ((sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)=true →
          114/100000000 < mindActivity (F.run.path 0 deadline ω) 2) ∧
        ((sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)=false →
          mindActivity (F.run.path 0 deadline ω) 2<87/100000000) ∧
        useBit (r:=F.run) ω=(sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)) ∧
      (floors 0=true → ∀ ω∈F.good,
        mindActivity (F.run.path 0 deadline ω) 2<87/100000000 ∧ useBit (r:=F.run) ω=false):=by
  obtain ⟨hn,⟨F⟩⟩:=family floors P Q he hemax hB hnull
  refine ⟨perturbation_pos,by norm_num [Sources,Fintype.card_prod,Fintype.card_sum],
    hn,F,F.probability,F.reports,?_,?_,?_,?_⟩
  · intro ω hw a
    exact F.acquired hw a
  · intro ω hw
    exact ⟨F.certificate ω hw,F.read ω hw⟩
  · intro ha ω hw
    exact (F.certificate ω hw).native_readA (hemax.trans (min_le_left _ _)) ha
  · intro ha ω hw
    exact (F.certificate ω hw).native_readB ha

/-- KM1.7--KM1.8 / L642. P: either floor at each of two positions, either
fresh input bit, the common original Brownian ground and its completeness.
H: only the printed positive perturbation interval. Steps: none. C: all
36 positive original scalar noises, zero-start II acquisition, actual
strict-past quench/export reports and the carried learned conjunction are
constructed internally. One measurable event pays the full-state corridor,
both native report races and the h read. The A/B banks below are actual
native banks, not supplied links; the decoder consumes only the two actual
selected labels. Wrong or absent labels remain in the world off the event.
The same constructor covers AA, AB, BA and BB without changing the bars,
rates, clocks, functions or innovation distribution. -/
@[clause "19.28" 24]
theorem result_pair_construction_L642_clause_24 (floors:Fin 2→Bool) (P Q:Bool)
    {epsilon:ℝ} (he:0<epsilon) (hemax:epsilon ≤ perturbation)
    (B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ) (hB:BrownianFiltration μ ℱ B)
    (hnull:∀ s:Set Ω,μ s=0 → MeasurableSet[ℱ 0] s):
    0<perturbation ∧ Fintype.card (Fin 2×Sources)=36 ∧
    ∃ hn:0<amplitude,∃ F:Family floors P Q he hn hB,
      255/256 ≤ μ.real F.good ∧
      (∀ ω∈F.good,∀ a,
        sentP (r:=F.run) ω a=(if floors a then false else P) ∧
        sentQ (r:=F.run) ω a=(if floors a then Q else true)) ∧
      (∀ ω∈F.good,∀ a,
        (floors a=false → ∀ i j,
          |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-1/100000| ≤ 11/1000000000) ∧
        (floors a=true → ∀ i j,
          |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j| ≤ 807/1000000000)) ∧
      (∀ ω∈F.good,Certified F.regulator ω ∧ useBit (r:=F.run) ω=ideal floors P Q) ∧
      (floors 0=false → ∀ ω∈F.good,
        ((sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)=true →
          114/100000000 < mindActivity (F.run.path 0 deadline ω) 2) ∧
        ((sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)=false →
          mindActivity (F.run.path 0 deadline ω) 2<87/100000000) ∧
        useBit (r:=F.run) ω=(sentP (r:=F.run) ω 0 && sentQ (r:=F.run) ω 1)) ∧
      (floors 0=true → ∀ ω∈F.good,
        mindActivity (F.run.path 0 deadline ω) 2<87/100000000 ∧ useBit (r:=F.run) ω=false):=by
  obtain ⟨hn,⟨F⟩⟩:=family floors P Q he hemax hB hnull
  refine ⟨perturbation_pos,by norm_num [Sources,Fintype.card_prod,Fintype.card_sum],
    hn,F,F.probability,F.reports,?_,?_,?_,?_⟩
  · intro ω hw a
    exact F.acquired hw a
  · intro ω hw
    exact ⟨F.certificate ω hw,F.read ω hw⟩
  · intro ha ω hw
    exact (F.certificate ω hw).native_readA (hemax.trans (min_le_left _ _)) ha
  · intro ha ω hw
    exact (F.certificate ω hw).native_readB ha

end
end MindFormal.A640SharedReports.Source.Pair
