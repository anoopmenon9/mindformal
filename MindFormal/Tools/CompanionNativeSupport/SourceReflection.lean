import MindFormal.Tools.CompanionNativeSupport.SourceRotations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω J K : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype K]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

def rowPathMap (H : ℝ≥0) (r : J → J → ℝ) :
    C(SourcePathBank H J, SourcePathBank H J) :=
  ⟨fun w i ↦ ∑ j, r i j • w j, by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    fun_prop⟩

omit [Fintype K] in
theorem row_compact_paths {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (r : J → J → ℝ)
    (hr : ∀ i k, ∑ j, r i j * r k j = if i = k then 1 else 0) (H : ℝ≥0) :
    (fun ω ↦ rowPathMap H r (sourcePaths hB H ω)) =ᵐ[μ]
      sourcePaths (linearSources_brownian hB r hr) H := by
  let hW := linearSources_brownian hB r hr
  have hb : ∀ᵐ ω ∂μ, ∀ i t, continuousSource hB i t ω = B i t ω :=
    ae_all_iff.mpr fun i ↦ (hB.brownian i).mk_ae_forall_eq
  have hw : ∀ᵐ ω ∂μ, ∀ i t,
      continuousSource hW i t ω = linearSources r B i t ω :=
    ae_all_iff.mpr fun i ↦ (hW.brownian i).mk_ae_forall_eq
  filter_upwards [hb,hw] with ω hb hw
  funext i
  ext t
  simp [rowPathMap,sourcePaths,BrownianTube.horizonPath,linearSources,hb,hw,smul_eq_mul]

omit [Fintype K] in
theorem rowPathMap_preserving {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (r : J → J → ℝ)
    (hr : ∀ i k, ∑ j, r i j * r k j = if i = k then 1 else 0) (H : ℝ≥0) :
    MeasurePreserving (rowPathMap H r) (μ.map (sourcePaths hB H))
      (μ.map (sourcePaths hB H)) := by
  refine ⟨(rowPathMap H r).continuous.measurable,?_⟩
  rw [Measure.map_map (rowPathMap H r).continuous.measurable (sourcePaths_measurable hB H)]
  change μ.map (fun ω ↦ rowPathMap H r (sourcePaths hB H ω)) = _
  rw [Measure.map_congr (row_compact_paths hB r hr H)]
  exact (compactSources_identDistrib (linearSources_brownian hB r hr) hB H).map_eq

def reflectionRow (c s : ℝ) (i j : Bool × K) : ℝ :=
  (if i.1 then 1 else -1) * rotationRow c s i j

theorem reflection_gram {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (i k : Bool × K) :
    ∑ j, reflectionRow c s i j * reflectionRow c s k j = if i=k then 1 else 0 := by
  have hh := rotation_gram hcs i k
  have he : (∑ j, reflectionRow c s i j * reflectionRow c s k j) =
      (if i.1 then 1 else -1) * (if k.1 then 1 else -1) *
        (∑ j, rotationRow c s i j * rotationRow c s k j) := by
    simp only [Finset.mul_sum,reflectionRow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hh]
  by_cases hik : i=k
  · subst k
    rcases i with ⟨i,k⟩
    cases i <;> simp
  · simp only [hik,ite_false,mul_zero]

theorem reflection_linear {c s : ℝ} (w : Bool × K → ℝ) (i : Bool × K) :
    (∑ j, reflectionRow c s i j * w j) =
      if i.1 then c*w (true,i.2)+s*w (false,i.2)
      else s*w (true,i.2)-c*w (false,i.2) := by
  have he : (∑ j, reflectionRow c s i j*w j) =
      (if i.1 then 1 else -1) * (∑ j,rotationRow c s i j*w j) := by
    simp only [reflectionRow,Finset.mul_sum,mul_assoc]
  rw [he,rotation_linear]
  rcases i with ⟨i,k⟩
  cases i <;> simp [rotatePaths,smul_eq_mul,sub_eq_add_neg,add_comm]

end
end MindFormal.CompanionNativeSupport
