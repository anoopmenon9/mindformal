import MindFormal.Tools.A699Shared.VectorBrownian
import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.A699Shared.HeldRaceGeometry
import Mathlib.MeasureTheory.Measure.Regular
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared GroupsWorld ItoFiltration
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def linearSources (r : I → J → ℝ) (B : J → ℝ≥0 → Ω → ℝ) :
    I → ℝ≥0 → Ω → ℝ := fun i t ω ↦ ∑ j, r i j * B j t ω

/-- Constant orthonormal rows preserve the full Brownian ground, including
independence of the complete future from the original filtration's past. -/
theorem linearSources_brownian (hB : BrownianFiltration μ ℱ B)
    (r : I → J → ℝ)
    (hr : ∀ i k, ∑ j, r i j * r k j = if i = k then 1 else 0) :
    BrownianFiltration μ ℱ (linearSources r B) := by
  have hz : ∀ᵐ ω ∂μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  apply brownianFiltration_of_orthonormal_rows hB
  · intro i t
    exact (Finset.measurable_sum _ fun j _ ↦
      ((hB.adapted j t).measurable.const_mul _)).stronglyMeasurable
  · intro i
    filter_upwards [ae_all_iff.mpr (fun j ↦ (hB.brownian j).cont)] with ω hω
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hω j)
  · intro T
    refine ⟨fun i ↦ constantOriginalRow T (r i), fun i k ↦ ?_, fun i t ht ↦ ?_⟩
    · have hc : ∀ j, ∀ᵐ z ∂predMeasure ℱ μ T,
          constRow (ℱ := ℱ) (μ := μ) T (r i j) z = r i j ∧
            constRow (ℱ := ℱ) (μ := μ) T (r k j) z = r k j := fun j ↦
        (coeFn_constRow T (r i j)).and (coeFn_constRow T (r k j))
      filter_upwards [ae_all_iff.mpr hc] with z hzc
      change ∑' j, constRow T (r i j) z * constRow T (r k j) z = _
      rw [tsum_fintype]
      simpa only [fun j ↦ (hzc j).1,fun j ↦ (hzc j).2] using hr i k
    · filter_upwards [constantOriginalRow_integral hB T (r i),hz] with ω hω h0
      rw [hω t,min_eq_left ht]
      simp only [h0,sub_zero]
      rfl

omit [Fintype J] in
/-- Any two finite standard Brownian banks have the same joint compact
path distribution. Both whole-path independence and each scalar Brownian
distribution are derived from their grounds. -/
theorem compactSources_identDistrib [Finite J]
    (hB : BrownianFiltration μ ℱ B)
    {W : J → ℝ≥0 → Ω → ℝ} (hW : BrownianFiltration μ ℱ W) (H : ℝ≥0) :
    IdentDistrib (sourcePaths hB H) (sourcePaths hW H) μ μ := by
  apply IdentDistrib.pi _ (A617Settling.sourcePaths_independent hB H)
    (A617Settling.sourcePaths_independent hW H)
  intro j
  apply continuous_paths_identDistrib
    ((measurable_pi_apply j).comp (sourcePaths_measurable hB H))
    ((measurable_pi_apply j).comp (sourcePaths_measurable hW H))
  exact (brownian_product_law (continuousSource_brownian hB j)
    (continuousSource_brownian hW j) (continuousSource_measurable hB j)
      (continuousSource_measurable hW j)).comp
    (show Measurable (fun f : ℝ≥0 → ℝ ↦ fun t : Icc (0 : ℝ≥0) H ↦ f t) by fun_prop)

section Rotation
variable {K : Type*} [Fintype K]

abbrev SourcePathBank (H : ℝ≥0) (J : Type*) := J → C(Icc (0 : ℝ≥0) H, ℝ)

/-- The two-bank orthogonal rotation; its first bank is precisely the
printed marginal coupling `c Z + s Z̃`. -/
def rotatePaths {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c s : ℝ) (w : Bool × K → V) : Bool × K → V :=
  fun i ↦ if i.1 then c • w (true,i.2) + s • w (false,i.2)
    else -s • w (true,i.2) + c • w (false,i.2)

def rotationRow (c s : ℝ) (i j : Bool × K) : ℝ :=
  if j.2 = i.2 then
    if i.1 then (if j.1 then c else s) else (if j.1 then -s else c)
  else 0

theorem rotation_gram {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (i k : Bool × K) :
    ∑ j, rotationRow c s i j * rotationRow c s k j = if i=k then 1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases k with ⟨k,b⟩
  by_cases hab : a=b
  · subst b
    cases i <;> cases k <;>
      simp [rotationRow,Fintype.sum_prod_type] <;>
      nlinarith [hcs]
  · cases i <;> cases k <;>
      simp [rotationRow,Fintype.sum_prod_type,hab,Ne.symm hab]

theorem rotation_linear {c s : ℝ} (w : Bool × K → ℝ) (i : Bool × K) :
    (∑ j, rotationRow c s i j * w j) = rotatePaths c s w i := by
  rcases i with ⟨i,a⟩
  cases i <;> simp [rotationRow,rotatePaths,Fintype.sum_prod_type,smul_eq_mul,add_comm]

def rotateMap (H : ℝ≥0) (c s : ℝ) :
    C(SourcePathBank H (Bool × K), SourcePathBank H (Bool × K)) :=
  ⟨rotatePaths c s, by
    apply continuous_pi
    intro i
    unfold rotatePaths
    split_ifs <;> fun_prop⟩

omit [Fintype K] in
theorem rotateMap_continuous (H : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ ↦ rotateMap (K := K) H p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun p : (ℝ × ℝ) × SourcePathBank H (Bool × K) ↦
    if i.1 then p.1.1 • p.2 (true,i.2) + p.1.2 • p.2 (false,i.2)
      else -p.1.2 • p.2 (true,i.2) + p.1.1 • p.2 (false,i.2))
  split_ifs <;> fun_prop

theorem rotated_compact_paths
    {B : Bool × K → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (H : ℝ≥0) :
    let hW := linearSources_brownian hB (rotationRow c s)
      (fun i k ↦ by
        have hh := rotation_gram hcs i k
        by_cases hik : i=k <;> simpa only [hik,ite_true,ite_false] using hh)
    (fun ω ↦ rotateMap (K := K) H c s (sourcePaths hB H ω)) =ᵐ[μ] sourcePaths hW H := by
  dsimp only
  let hW := linearSources_brownian hB (rotationRow c s)
    (fun i k ↦ by
      have hh := rotation_gram hcs i k
      by_cases hik : i=k <;> simpa only [hik,ite_true,ite_false] using hh)
  have he₀ : ∀ᵐ ω ∂μ, ∀ i t, continuousSource hB i t ω = B i t ω :=
    ae_all_iff.mpr fun i ↦ (hB.brownian i).mk_ae_forall_eq
  have he₁ : ∀ᵐ ω ∂μ, ∀ i t,
      continuousSource hW i t ω = linearSources (rotationRow c s) B i t ω :=
    ae_all_iff.mpr fun i ↦ (hW.brownian i).mk_ae_forall_eq
  filter_upwards [he₀,he₁] with ω h₀ h₁
  funext i
  ext t
  have hh := (rotation_linear (c := c) (s := s) (fun j ↦ B j t ω) i).symm
  change _ = continuousSource hW i t ω
  rw [h₁]
  change _ = ∑ j, rotationRow c s i j * B j t ω
  rw [← hh]
  rcases i with ⟨i,k⟩
  cases i <;> simp [rotateMap,rotatePaths,sourcePaths,BrownianTube.horizonPath,h₀,smul_eq_mul]

omit [Fintype K] in
/-- The declared rotation preserves the entire original finite-source
compact-path measure, not only its fixed-time Gaussian marginals. -/
theorem rotateMap_preserving [Finite K]
    {B : Bool × K → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (H : ℝ≥0) :
    MeasurePreserving (rotateMap (K := K) H c s) (μ.map (sourcePaths hB H))
      (μ.map (sourcePaths hB H)) := by
  let := Fintype.ofFinite K
  let hW := linearSources_brownian hB (rotationRow c s)
    (fun i k ↦ by
      have hh := rotation_gram hcs i k
      by_cases hik : i=k <;> simpa only [hik,ite_true,ite_false] using hh)
  refine ⟨(rotateMap H c s).continuous.measurable,?_⟩
  rw [Measure.map_map (rotateMap H c s).continuous.measurable (sourcePaths_measurable hB H)]
  change μ.map (fun ω ↦ rotateMap H c s (sourcePaths hB H ω)) = _
  rw [Measure.map_congr (rotated_compact_paths hB hcs H)]
  exact (compactSources_identDistrib hW hB H).map_eq

end Rotation
end
end MindFormal.CompanionNativeSupport
