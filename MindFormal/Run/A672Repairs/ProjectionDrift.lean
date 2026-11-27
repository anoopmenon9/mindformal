import MindFormal.Run.A672Repairs.ProjectedPath
import MindFormal.Run.A617Market.Occupation
import MindFormal.Tools.A672Repairs.RadialAlgebra

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open CountableScopeRepair.CompleteProjection A641Awareness Set
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype D] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (Q : D → Fin (N a) → ℝ) (i : Fin (N a))

def nativeU (t : ℝ≥0) (ω : Ω) (k : D) : ℝ :=
  projectRow Q (mindRelation (E.observed.path a t ω) i) k
def nativeD (t : ℝ≥0) (ω : Ω) (k : D) : ℝ :=
  linearForm (relationWeights Q i k) (writer E a t ω)
def nativeSigma (t : ℝ≥0) (ω : Ω) (k : D) (j : J) : ℝ :=
  loading E a (relationWeights Q i k) (t,ω) j
def nativeLoss (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  d.β*rowGain d (E.observed.input t ω a) s*mindActivity s i*energy (nativeU E a Q i t ω)
def nativeForce (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  rowGain d (E.observed.input t ω a) s*
    fullRowForce d (E.observed.input t ω a) (E.observed.rawMode t ω a) s i*
      ∑ k,nativeU E a Q i t ω k*projectRow Q (fun j ↦ d.presence (mindTrace s j)) k

omit [Countable J] in
theorem native_dot (t : ℝ≥0) (ω : Ω) :
    (∑ k,nativeU E a Q i t ω k*nativeD E a Q i t ω k)=
      -nativeLoss E a Q i t ω+nativeForce E a Q i t ω := by
  have he (k : D) : nativeD E a Q i t ω k=
      projectRow Q (fun j ↦ writer E a t ω (.inl (i,j))) k := by
    exact relationWeights_apply Q i (writer E a t ω) k
  simp_rw [he]
  simp only [writer,EquationInstance.drift]
  simp_rw [projected_writer]
  unfold nativeLoss nativeForce energy
  simp only [nativeU,EquationInstance.drift]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype D] [Countable J] in
theorem nativeD_integrable (H : ℝ≥0) :
    ∀ᵐ ω ∂μ,∀ k,IntegrableOn (fun t ↦ nativeD E a Q i t ω k) (Ioc 0 H) timeMeasure := by
  filter_upwards [writer_integrable E H] with ω hw k
  simp only [nativeD,linearForm_apply]
  change Integrable (fun t ↦ ∑ c,relationWeights Q i k c*writer E a t ω c)
    (timeMeasure.restrict (Ioc 0 H))
  exact integrable_finsetSum Finset.univ fun c _ ↦ (hw a c).const_mul (relationWeights Q i k c)

omit [Fintype D] in
theorem projectedFV_AC [Countable D] (H : ℝ≥0)
    (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H (loading E a (relationWeights Q i k)))
    (lower : ∀ j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ j,(E.normal.range a).upper (.inl (i,j))=none) :
    ∀ᵐ ω ∂μ,∀ t ∈ Icc 0 H,∀ k,projectedFV E a Q i H h k t ω=
      timePrimitive H (fun s ↦ nativeD E a Q i s ω k) t := by
  have hp (j : Fin (N a)) := A617Market.push_absent E a (.inl (i,j)) (lower j) (upper j)
  filter_upwards [projectedFV_native E a Q i H h,writer_integrable E H,ae_all_iff.mpr hp]
    with ω hv hw hp t ht k
  rw [hv t ht.2 k]
  have hb : (∑ c,relationWeights Q i k c*E.observed.push a t ω c)=0 := by
    simp [relationWeights,Fintype.sum_sum_type,Fintype.sum_prod_type,hp]
  unfold finitePart
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,hb,add_zero]
  unfold timePrimitive nativeD
  simp only [linearForm_apply]
  rw [integral_finsetSum Finset.univ (fun c _ ↦
    ((hw a c).mono_set (Ioc_subset_Ioc_right (min_le_right t H))).const_mul (relationWeights Q i k c))]
  simp only [integral_const_mul]

end
end MindFormal.A672Repairs
