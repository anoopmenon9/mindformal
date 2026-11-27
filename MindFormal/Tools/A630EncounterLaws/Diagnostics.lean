import MindFormal.Tools.GroupsWorld.CertifiedWaiting
import MindFormal.Tools.SequentialEvents
import Mathlib.Probability.Moments.SubGaussian

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def unvisited (visit : ℕ → Set Ω) (R : ℕ) : Set Ω :=
  prefixEvent (fun n ↦ (visit n)ᶜ) R

/-- Multiplication of conditional nonvisit bounds uses the actual past
sigma algebras and charges each diagnostic type once. -/
theorem diagnostic_coverage {I : Type*} [Fintype I]
    (visit : I → ℕ → Set Ω) (past : ℕ → MeasurableSpace Ω)
    (sub : ∀ n, past n ≤ mΩ) (hm : ∀ i n, MeasurableSet (visit i n))
    (known : ∀ i n, MeasurableSet[past n] (unvisited (visit i) n))
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (opportunity : ∀ i n, ∀ᵐ ω ∂μ, ω ∈ unvisited (visit i) n →
      z ≤ μ[(visit i n).indicator (1 : Ω → ℝ) | past n] ω) (R : ℕ) :
    μ.real (⋃ i, unvisited (visit i) R) ≤ (Fintype.card I : ℝ)*(1-z)^R := by
  have bound (i : I) : μ.real (unvisited (visit i) R) ≤ (1-z)^R := by
    have step (n : ℕ) : μ.real (unvisited (visit i) (n+1)) ≤
        (1-z)*μ.real (unvisited (visit i) n) := by
      apply GroupsWorld.certified_survival_step (sub n) (known i n) (hm i n)
        (show unvisited (visit i) (n+1) ⊆ unvisited (visit i) n \ visit i n from
          fun _ h ↦ ⟨h.1,h.2⟩) (opportunity i n)
    simpa using GroupsWorld.certified_survival_product (μ:=μ)
      (unvisited (visit i)) (fun _ ↦ z) (fun _ ↦ ⟨hz,hz1⟩) step R
  exact (measureReal_iUnion_fintype_le _).trans (by
    calc
      (∑ i, μ.real (unvisited (visit i) R)) ≤ ∑ _i : I, (1-z)^R :=
        Finset.sum_le_sum (fun i _ ↦ bound i)
      _ = _ := by simp)

/-- Hoeffding's midpoint bound for independent repeated bounded records.
Binary records are a special case. The actual common mean is required;
this lemma does not replace adaptive records by independent redraws. -/
theorem midpoint_upper {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (range : ∀ i ω, X i ω ∈ Icc 0 1) (mean : ℝ)
    (hme : ∀ i, (∫ ω, X i ω ∂μ)=mean) {gap : ℝ} (hg : 0 < gap) :
    μ.real {ω | mean+gap/2 ≤ (∑ i, X i ω)/(N:ℝ)} ≤
      Real.exp (-(N:ℝ)*gap^2/2) := by
  have sg (i : Fin N) : HasSubgaussianMGF (fun ω ↦ X i ω-mean) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ:=μ) (hm i).aemeasurable
      (Filter.Eventually.of_forall (range i))
    norm_num [hme i] at h ⊢
    exact h
  have ind : iIndepFun (fun i ω ↦ X i ω-mean) μ :=
    hi.comp (fun _ x ↦ x-mean) (fun _ ↦ by fun_prop)
  have bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind
    (s:=Finset.univ) (c:=fun _ ↦ (1/4 : ℝ≥0)) (fun i _ ↦ sg i)
    (ε:=(N:ℝ)*gap/2) (by positivity)
  have event : {ω | mean+gap/2 ≤ (∑ i, X i ω)/(N:ℝ)} ⊆
      {ω | (N:ℝ)*gap/2 ≤ ∑ i, (X i ω-mean)} := by
    intro ω hω
    have hd : (0:ℝ)<N := by exact_mod_cast hN
    have he := (le_div_iff₀ hd).mp hω
    change (N:ℝ)*gap/2 ≤ ∑ i, (X i ω-mean)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    nlinarith
  have exponent : -((N:ℝ)*gap/2)^2/(2*∑ _i : Fin N,(1/4 : ℝ≥0))=
      -(N:ℝ)*gap^2/2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,
      NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_one]
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    field_simp [hn]
    norm_num
  exact (measureReal_mono event).trans (by simpa only [exponent] using bound)

/-- The other midpoint error uses the complemented bounded records,
so both separated hypotheses get the same finite error price. -/
theorem midpoint_lower {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (range : ∀ i ω, X i ω ∈ Icc 0 1) (mean : ℝ)
    (hme : ∀ i, (∫ ω, X i ω ∂μ)=mean) {gap : ℝ} (hg : 0 < gap) :
    μ.real {ω | (∑ i, X i ω)/(N:ℝ) ≤ mean-gap/2} ≤
      Real.exp (-(N:ℝ)*gap^2/2) := by
  have hm' (i : Fin N) : Measurable (fun ω ↦ 1-X i ω) := by fun_prop
  have hr (i : Fin N) (ω : Ω) : 1-X i ω ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [(range i ω).1,(range i ω).2]
  have he (i : Fin N) : (∫ ω, 1-X i ω ∂μ)=1-mean := by
    have hint := (hasSubgaussianMGF_of_mem_Icc (μ:=μ) (hm i).aemeasurable
      (Filter.Eventually.of_forall (range i))).integrable
    have hiX : Integrable (X i) μ :=
      (integrable_const (∫ ω, X i ω ∂μ)).add hint |>.congr (by filter_upwards [] with ω; simp)
    rw [integral_sub (integrable_const _) hiX,integral_const,probReal_univ,one_smul,hme i]
  have bound := midpoint_upper hN (fun i ω ↦ 1-X i ω) hm'
    (hi.comp (fun _ x ↦ 1-x) (fun _ ↦ by fun_prop)) hr (1-mean) he hg
  apply (measureReal_mono (show
    {ω | (∑ i, X i ω)/(N:ℝ) ≤ mean-gap/2} ⊆
    {ω | 1-mean+gap/2 ≤ (∑ i, (1-X i ω))/(N:ℝ)} from ?_)).trans bound
  intro ω hω
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  change 1-mean+gap/2 ≤ (∑ i, (1-X i ω))/(N:ℝ)
  rw [le_div_iff₀ hn]
  have hb := (div_le_iff₀ hn).mp hω
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith

end
end MindFormal.A630EncounterLaws
