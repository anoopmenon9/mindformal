import MindFormal.Example.A640SharedReports.PairFocus
import MindFormal.Example.A640SharedReports.PairProbability

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise} {hB:BrownianFiltration μ ℱ B}
  {floors:Fin 2→Bool} {P Q:Bool}

/-- Every native mechanism belongs to the same complete run. In
particular focus is an actual retained first record, and the input change
is derived from the actual earlier q mark rather than a prescribed answer.
The full assembled writer acts on all coordinates and every original
scalar loading is retained; OrdinaryFloor excludes W/v regulation. -/
structure Mechanisms (F:Family floors P Q he hn hB):Prop where
  floorOnly:∀ a:Fin 2,
    {mind a true false false epsilon noise with
      activity:=(mind a false false false epsilon noise).activity}=
      mind a false false false epsilon noise
  ordinary:∀ a,OrdinaryFloor (complete F.regulator) a
  rates:∀ a,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).η 0=1 ∧
    ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).η 1=2 ∧
    ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).τ ()=1 ∧
    ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).pause true=1/10 ∧
    ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).pause false=1/100000
  drive:∀ a u q v,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).drive u q v=
    u*(1+epsilon*(Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())))+epsilon*q
  gain:∀ a z,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).gain z=
    teachingGain*(1+epsilon*(Saturation.ratio (z () 0)+Saturation.ratio (z () 1)))
  gainNonconstant:∀ a,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).gain (fun _ _ ↦ 0)<
    ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).gain (fun _ _ ↦ 1)
  delivery:∀ a b,0<((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).delivery (fun _ ↦ teachingInput) b
  sources:∀ a (z:InstanceArguments 3 2 Unit Unit),
    (∀ i j,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).amplitude z (.inl (i,j)) (a,.inl (i,j))=noise) ∧
    (∀ i,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).amplitude z (.inr (.inl i)) (a,.inr (.inl i))=noise) ∧
    (∀ i b,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).amplitude z (.inr (.inr (.inl (i,b,()))))
      (a,.inr (.inr (i,b)))=noise) ∧
    (∀ i l j,((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).amplitude z (.inr (.inr (.inr (i,l)))) j=0)
  writer:∀ a ω t c,GivenCompleteHistory.writer (complete F.regulator) a ω t c=
    assembledDrift ((group (μ:=μ) (ℱ:=ℱ) floors P Q he hn).member a).drift (F.run.rawInput t ω a)
      ((complete F.regulator).observed.rawMode t ω a) (F.run.path a t ω) c
  stream:∀ t H, t ≤ H → ∀ ω,F.run.rawInput t ω=
    A640SharedReports.Pair.stream P Q t
      (fun a ↦ actionPast t (F.run.records H ω a false).val)
  focusA:∀ ω∈F.good,∀ a,floors a=false →
    ∃ t i,t∈Icc (0:ℝ) 1 ∧ (F.run.records deadline ω a true).val.val 0=(t,Sum.inl i)
  focusB:∀ ω∈F.good,∀ a,floors a=true →
    ∃ t i,t∈Icc prepareEnd (prepareEnd+1/250000) ∧
      (F.run.records deadline ω a true).val.val 0=(t,Sum.inl i)
  preQuench:∀ ω a s,s∈Ioo prepareEnd (prepareEnd+1/200000) →
    F.run.rawInput s.toNNReal ω a=A640SharedReports.Pair.exportWord P Q false
  postQuench:∀ ω∈F.good,∀ a,floors a=false → ∀ s,
    s∈Ioo A640SharedReports.Pair.quench A640SharedReports.Pair.exportEnd →
    F.run.rawInput s.toNNReal ω a=A640SharedReports.Pair.exportWord P Q true
  query:∀ ω a s,s∈Icc A640SharedReports.Pair.queryEntry A640SharedReports.Pair.readTime →
    F.run.rawInput s.toNNReal ω a=queryWord (sentP (r:=F.run) ω 0) (sentQ (r:=F.run) ω 1)

theorem mechanisms (F:Family floors P Q he hn hB) (hemax:epsilon ≤ perturbation):Mechanisms F:=by
  refine ⟨fun a ↦ floor_only a false false epsilon noise,ordinary F.regulator,
    ?_,fun _ _ _ _ ↦ rfl,fun _ _ ↦ rfl,?_,?_,?_,fun _ _ _ _ ↦ rfl,?_,?_,?_,?_,?_,?_⟩
  · intro a
    norm_num [group,mind,withFunctions,RationalMind.toInstance,groupData,data]
  · intro a
    change gain epsilon (fun _ _ ↦ 0)<gain epsilon (fun _ _ ↦ 1)
    norm_num [Source.gain,A595Trade.Exclusion.gain,Saturation.ratio]
    nlinarith [mul_pos teachingGain_positive he]
  · intro a b
    change 0<epsilon*Saturation.ratio teachingInput
    apply mul_pos he
    unfold Saturation.ratio
    exact div_pos teachingInput_bounds.1 (by linarith [teachingInput_bounds.1])
  · intro a z
    exact scalar_noise a (floors a) false false epsilon noise z
  · intro t H ht ω
    exact actual_stream t H ht ω
  · intro ω hw a ha
    exact (F.certificate ω hw).focusA a ha
  · intro ω hw a ha
    exact (F.certificate ω hw).focusB a ha
  · intro ω a s hs
    exact pre_input F.regulator false a ω hs
  · intro ω hw a ha s hs
    exact (F.certificate ω hw).post_input (hemax.trans (min_le_left _ _)) a ha hs
  · intro ω a s hs
    exact query_input F.regulator false a ω hs

end
end MindFormal.A640SharedReports.Source.Pair
