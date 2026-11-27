import MindFormal.Example.A695GamesRoles.LearnerNative
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Tools.ExcursionEvent
import MindFormal.Tools.A640SharedReports.EventCore

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair A640SharedReports
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def coordinateRow (a : Fin 2) (epsilon : ℝ) (c : Coord) (j : Sources) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j=(a,originalSource c) then epsilon^12 else 0

theorem native_loading (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (z : InstanceArguments 7 2 Unit Unit) (c : Coord) (j : Sources) :
    (mind a K epsilon he).amplitude z c j=coordinateRow a epsilon c j := by
  rcases c with ij | (i | (iba | il))
  all_goals
    simp only [mind,withFunctions,RationalMind.toInstance,groupData,data,coordinateRow,originalSource]
    split_ifs <;> simp_all [Prod.ext_iff]

def failure (H : ℝ≥0) (epsilon : ℝ) : ℝ :=
  min 1 (280*Real.exp (-1/(2*(H:ℝ)*epsilon^2)))

def rawGood {Ω : Type*} (B : Sources → ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (epsilon : ℝ) : Set Ω :=
  {ω | ∀ j t,t ≤ H → |epsilon^12*B j t ω| ≤ epsilon^11}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Sources → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B}

include hB in
theorem rawGood_failure {H : ℝ≥0} (hH : 0 < H) {epsilon : ℝ} (he : 0 < epsilon) :
    μ.real (rawGood B H epsilon)ᶜ ≤ failure H epsilon := by
  have hu := brownian_excursion_union B (fun j ↦ hB.brownian j) H hH
    (fun _ ↦ epsilon^12) (fun _ ↦ epsilon^11) (fun _ ↦ (pow_pos he 12).le)
    (fun _ ↦ (pow_pos he 11).le) (fun _ _ ↦ pow_pos he 11)
  have heq : excursionFailure H (epsilon^12) (epsilon^11)=
      2*Real.exp (-1/(2*(H:ℝ)*epsilon^2)) := by
    rw [excursionFailure,ite_eq_right (pow_ne_zero 12 he.ne')]
    congr 2
    field_simp
  simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul] at hu
  apply le_min (by exact measureReal_le_one)
  change μ.real {ω | ¬∀ j t,t ≤ H → |epsilon^12*B j t ω| ≤ epsilon^11} ≤ _
  convert hu using 1
  ring

variable (E : CompleteExperiment (A := Fin 2) (N := fun _ ↦ 7) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)

theorem native_innovation_bound {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (H : ℝ≥0)
    (hm : ∀ a, E.observed.member a = mind a K epsilon he) :
    ∀ᵐ ω ∂μ,ω ∈ rawGood B H epsilon → ∀ a (t : ℝ≥0),t ≤ H → ∀ c,
      |CompleteProjection.coordinateInnovation E a c t ω| ≤ epsilon^11 := by
  have hr := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c : Coord ↦
    coordinate_constant_innovation E a H c (coordinateRow a epsilon c)
      (by intro t ω j; rw [hm a]; exact native_loading a K epsilon he _ c j)
  have hzero := ae_all_iff.mpr fun j : Sources ↦ (hB.brownian j).eval_zero_ae_eq_zero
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
  · simpa only [coordinateRow,zero_mul,Finset.sum_const_zero,abs_zero] using (pow_pos he 11).le

end
end MindFormal.A695GamesRoles.Learner
