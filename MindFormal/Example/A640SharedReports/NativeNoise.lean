import MindFormal.Example.A640SharedReports.Primitives
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Tools.A640SharedReports.GaussianEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def coordinateRow {A:Type} (a:A) (noise:ℝ) (c:Coord) (j:A×Sources):ℝ:=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j=(a,originalSource c) then noise else 0

theorem native_loading {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool)
    (epsilon noise:ℝ) (z:InstanceArguments 3 2 Unit Unit) (c:Coord) (j:A×Sources):
    (mind a floor flip fanout epsilon noise).amplitude z c j=coordinateRow a noise c j:=by
  rcases c with ij | (i | (iba | il))
  all_goals
    simp only [mind,withFunctions,RationalMind.toInstance,groupData,data,coordinateRow,originalSource]
    split_ifs <;> simp_all [Prod.ext_iff]

variable {Ω:Type*} {A:Type} [mΩ:MeasurableSpace Ω] [Fintype A]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:(A×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
    (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB)

/-- All original nontrace innovations are controlled on the single priced
source event, including preparation. No path box or successful message is
assumed. The null removal identifies the literal innovations, not new noise. -/
theorem native_innovation_bound (H:ℝ≥0) (floor flip fanout:A→Bool) (epsilon:A→ℝ) (noise budget:ℝ)
    (hb:0≤budget)
    (hm:∀ a,E.observed.member a=mind a (floor a) (flip a) (fanout a) (epsilon a) noise):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B H noise budget →
      ∀ a (t:ℝ≥0),t≤H → ∀ c,|CompleteProjection.coordinateInnovation E a c t ω|≤budget:=by
  have hr:=ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c:Coord ↦
    coordinate_constant_innovation E a H c (coordinateRow a noise c)
      (by intro t ω j;rw [hm a];exact native_loading a _ _ _ _ _ _ c j)
  have hzero:=ae_all_iff.mpr fun j:A×Sources ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hr,hzero] with ω hr hz hg a t ht c
  rw [hr a c t ht]
  rcases c with ij | (i | (iba | il))
  · simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hz,sub_zero]
      using hg (a,.inl ij) t ht
  · simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hz,sub_zero]
      using hg (a,.inr (.inl i)) t ht
  · rcases iba with ⟨i,b,l⟩
    simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hz,sub_zero]
      using hg (a,.inr (.inr (i,b))) t ht
  · simpa only [coordinateRow,zero_mul,Finset.sum_const_zero,abs_zero] using hb

end
end MindFormal.A640SharedReports.Source
