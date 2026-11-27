import MindFormal.Tools.A617Market.Gaussian
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem independent_gaussian_sum (Z : ℕ → Ω → ℝ) (m : ℕ → ℝ) (v : ℕ → ℝ≥0)
    (hi : iIndepFun Z μ) (hZ : ∀ j,HasLaw (Z j) (gaussianReal (m j) (v j)) μ)
    (s : Finset ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ s,Z j ω) (gaussianReal (∑ j ∈ s,m j) (∑ j ∈ s,v j)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨measurable_const.aemeasurable,?_⟩
      simp [gaussianReal_zero_var,Measure.map_const]
  | @insert a s ha ih =>
      have hind : IndepFun (Z a) (fun ω ↦ ∑ j ∈ s,Z j ω) μ := by
        simpa only [Finset.sum_fn] using
          (hi.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hZ j).aemeasurable) ha).symm
      have hh := gaussianReal_add_gaussianReal_of_indepFun hind (hZ a) ih
      refine ⟨((hZ a).aemeasurable.add ih.aemeasurable).congr
        (.of_forall (fun ω ↦ by simp [Finset.sum_insert,ha])),?_⟩
      simpa only [Finset.sum_insert ha,Pi.add_def,Finset.sum_apply] using hh

def practice (e target : ℝ) (Z : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  target*(1-e^m)+∑ j ∈ Finset.range m,e^(m-1-j)*Z j ω

def practiceVariance (e : ℝ) (v : ℝ≥0) (m : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range m,NNReal.mk ((e^(m-1-j))^2) (sq_nonneg _)*v

omit [MeasurableSpace Ω] in
theorem practice_zero (e target : ℝ) (Z : ℕ → Ω → ℝ) : practice e target Z 0=0 := by
  funext ω
  simp [practice]

omit [MeasurableSpace Ω] in
theorem practice_recurrence (e target : ℝ) (Z : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    practice e target Z (m+1) ω=e*practice e target Z m ω+(1-e)*target+Z m ω := by
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      e^(m-j)*Z j ω=e*(e^(m-1-j)*Z j ω) := by
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m-j=(m-1-j)+1 by omega,pow_succ]
    ring
  simp only [practice,Finset.sum_range_succ,Nat.add_sub_cancel_right,Nat.sub_self,pow_zero,one_mul]
  rw [Finset.sum_congr rfl he,← Finset.mul_sum,pow_succ]
  ring

theorem practice_gaussian (e target : ℝ) (v : ℝ≥0) (Z : ℕ → Ω → ℝ)
    (hi : iIndepFun Z μ) (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ) (m : ℕ) :
    HasLaw (practice e target Z m)
      (gaussianReal (target*(1-e^m)) (practiceVariance e v m)) μ := by
  let W j := fun ω ↦ e^(m-1-j)*Z j ω
  have hw : iIndepFun W μ := hi.comp (fun j x ↦ e^(m-1-j)*x) (fun _ ↦ by fun_prop)
  have hl j : HasLaw (W j) (gaussianReal 0
      (NNReal.mk ((e^(m-1-j))^2) (sq_nonneg _)*v)) μ := by
    simpa only [W,mul_zero] using gaussianReal_const_mul (hZ j) (e^(m-1-j))
  have hs := independent_gaussian_sum W (fun _ ↦ 0)
    (fun j ↦ NNReal.mk ((e^(m-1-j))^2) (sq_nonneg _)*v) hw hl (Finset.range m)
  have hs' := gaussianReal_const_add hs (target*(1-e^m))
  simp only [Finset.sum_const_zero,zero_add] at hs'
  exact hs'

theorem practiceVariance_formula (e : ℝ) (v : ℝ≥0) (m : ℕ) (he : e^2≠1) :
    (practiceVariance e v m : ℝ)=(v:ℝ)/(1-e^2)*(1-e^(2*m)) := by
  have hr : (∑ j ∈ Finset.range m,(e^(m-1-j))^2)=∑ j ∈ Finset.range m,(e^2)^j := by
    calc
      _ = ∑ j ∈ Finset.range m,(e^2)^(m-1-j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = _ := Finset.sum_range_reflect _ m
  simp only [practiceVariance,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_mk,
    ← Finset.sum_mul,hr]
  rw [geom_sum_eq he]
  rw [← pow_mul]
  have hd : 1-e^2≠0 := sub_ne_zero.mpr he.symm
  field_simp
  ring

theorem practiceVariance_positive {e : ℝ} {v : ℝ≥0} (hv : 0 < v) {m : ℕ} (hm : 0 < m) :
    0<practiceVariance e v m := by
  have hj : m-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  apply lt_of_lt_of_le (b:=v)
  · exact hv
  · have hh := Finset.single_le_sum (f:=fun j ↦
        NNReal.mk ((e^(m-1-j))^2) (sq_nonneg _)*v) (fun _ _ ↦ by positivity) hj
    simpa only [practiceVariance,Nat.sub_self,pow_zero,one_pow,show NNReal.mk 1 (by positivity)=1 from rfl,
      one_mul] using hh

/-- The actual finite sum of the printed independent Gaussian practice
innovations, starting at zero. Its centering is a proved Gaussian law;
no mean-zero assertion about an unstopped native innovation is inferred. -/
theorem practice_prefers_low {e target : ℝ} (he : 0 < e) (he1 : e < 1)
    (ht : 0 < target) {v : ℝ≥0} (hv : 0 < v) (Z : ℕ → Ω → ℝ)
    (hi : iIndepFun Z μ) (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ)
    {m : ℕ} (hm : 0 < m) :
    μ.real {ω | 0<practice e target Z m ω}=
      normalCDF (target*(1-e^m)/Real.sqrt (practiceVariance e v m)) ∧
    1/2<μ.real {ω | 0<practice e target Z m ω} ∧
    μ.real {ω | 0<practice e target Z m ω}≤1 := by
  have hl := practice_gaussian e target v Z hi hZ m
  have hp := practiceVariance_positive (e:=e) hv hm
  have heq := gaussian_positive_chance hl (ne_of_gt hp)
  refine ⟨heq,?_,measureReal_le_one⟩
  rw [heq,← normalCDF_zero]
  apply normalCDF_strictMono
  exact div_pos (mul_pos ht (sub_pos.mpr (pow_lt_one₀ he.le he1 (by omega))))
    (Real.sqrt_pos.mpr (by exact_mod_cast hp))

end
end MindFormal.A617Market.Auction
