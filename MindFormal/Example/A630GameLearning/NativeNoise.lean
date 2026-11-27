import MindFormal.Example.A630GameLearning.Native
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Tools.ExcursionEvent
import MindFormal.Tools.A640SharedReports.EventCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair A640SharedReports
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def coordinateRow (a : Fin 2) (epsilon : ℝ) (c : Coord) (j : GroupSources) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j=(a,originalSource c) then epsilon^2 else 0

theorem native_loading (a : Fin 2) (epsilon : ℝ) (z : InstanceArguments 4 2 Unit Unit)
    (c : Coord) (j : GroupSources) :
    (mind a epsilon).amplitude z c j=coordinateRow a epsilon c j := by
  rcases c with ij | (i | (iba | il))
  all_goals
    simp only [mind,withFunctions,RationalMind.toInstance,groupData,data,coordinateRow,originalSource]
    split_ifs <;> simp_all [Prod.ext_iff]

def Q (epsilon : ℝ) : ℝ := min 1 (112*Real.exp (-1/(2*epsilon^2)))
def rawGood {Ω : Type*} (B : GroupSources→ℝ≥0→Ω→ℝ) (epsilon : ℝ) : Set Ω :=
  {ω | ∀ j t,t≤1 → |epsilon^2*B j t ω|≤epsilon}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : GroupSources→ℝ≥0→Ω→ℝ}
    {hB : BrownianFiltration μ ℱ B}

include hB in
theorem rawGood_failure {epsilon : ℝ} (he : 0<epsilon) :
    μ.real (rawGood B epsilon)ᶜ ≤ Q epsilon := by
  have hu := brownian_excursion_union B (fun j ↦ hB.brownian j) 1 (by norm_num)
    (fun _ ↦ epsilon^2) (fun _ ↦ epsilon) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ he.le) (fun _ _ ↦ he)
  have heq : excursionFailure 1 (epsilon^2) epsilon =
      2*Real.exp (-1/(2*epsilon^2)) := by
    rw [excursionFailure,ite_eq_right (pow_ne_zero 2 he.ne')]
    norm_num only [NNReal.coe_one]
    congr 2
    field_simp
  simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul] at hu
  apply le_min (by exact measureReal_le_one)
  change μ.real {ω | ¬∀ j t,t≤1 → |epsilon^2*B j t ω|≤epsilon} ≤ _
  convert hu using 1
  ring

variable (E : CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 4) (n:=fun _ ↦ 2)
    (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB)

theorem native_innovation_bound {epsilon : ℝ} (he : 0≤epsilon)
    (hm : ∀ a,E.observed.member a=mind a epsilon) :
    ∀ᵐ ω ∂μ,ω∈rawGood B epsilon → ∀ a (t : ℝ≥0),t≤1 → ∀ c,
      |CompleteProjection.coordinateInnovation E a c t ω|≤epsilon := by
  have hr := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c : Coord ↦
    coordinate_constant_innovation E a 1 c (coordinateRow a epsilon c)
      (by intro t ω j;rw [hm a];exact native_loading a epsilon _ c j)
  have hzero := ae_all_iff.mpr fun j : GroupSources ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hr,hzero] with ω hr hz hg a t ht c
  rw [hr a c t ht]
  rcases c with ij | (i | (iba | il))
  · simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hz,sub_zero] using hg (a,.inl ij) t ht
  · simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hz,sub_zero] using hg (a,.inr (.inl i)) t ht
  · rcases iba with ⟨i,b,l⟩
    simpa only [coordinateRow,ite_mul,zero_mul,originalSource,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hz,sub_zero] using hg (a,.inr (.inr (i,b))) t ht
  · simpa only [coordinateRow,zero_mul,Finset.sum_const_zero,abs_zero] using he

end
end MindFormal.A630GameLearning.Source
