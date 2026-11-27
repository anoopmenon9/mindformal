import MindFormal.Tools.A630EncounterLaws.GaussianSeries

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {L Ω : Type*} [Fintype L] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussian_translate (m : EuclideanSpace ℝ L) {S : Matrix L L ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x ↦ m+x)=multivariateGaussian m S := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_const_add,charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hS,← Complex.exp_add]
  congr 1
  rw [inner_zero_right,real_inner_comm m t]
  simp
  ring

omit [Fintype L] in
theorem euclidean_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ L) (i : L) : (∑ k ∈ s,f k) i=∑ k ∈ s,f k i :=
  map_sum (EuclideanSpace.proj (𝕜:=ℝ) i) f s

def modeProcess (ρ : L → ℝ) (m : EuclideanSpace ℝ L)
    (Z : ℕ → Ω → EuclideanSpace ℝ L) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ L :=
  m-modeScale (fun i ↦ ρ i^n) m+
    ∑ k ∈ Finset.range n,modeScale (fun i ↦ ρ i^(n-1-k)) (Z k ω)

omit [Fintype L] [MeasurableSpace Ω] in
theorem modeProcess_zero (ρ : L → ℝ) (m : EuclideanSpace ℝ L)
    (Z : ℕ → Ω → EuclideanSpace ℝ L) (ω : Ω) : modeProcess ρ m Z 0 ω=0 := by
  ext i
  simp [modeProcess]

omit [Fintype L] [MeasurableSpace Ω] in
theorem modeProcess_step (ρ : L → ℝ) (m : EuclideanSpace ℝ L)
    (Z : ℕ → Ω → EuclideanSpace ℝ L) (n : ℕ) (ω : Ω) :
    modeProcess ρ m Z (n+1) ω=modeScale ρ (modeProcess ρ m Z n ω)+
      (m-modeScale ρ m)+Z n ω := by
  ext i
  simp only [modeProcess,PiLp.add_apply,PiLp.sub_apply,modeScale_apply,
    euclidean_sum_apply,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
  have he : (∑ k ∈ Finset.range n,ρ i^(n-k)*Z k ω i)=
      ρ i*∑ k ∈ Finset.range n,ρ i^(n-1-k)*Z k ω i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : n-k=(n-1-k)+1 := by have := Finset.mem_range.mp hk; omega
    rw [hkn,pow_succ]
    ring
  rw [he,pow_succ]
  ring

theorem modeProcess_law (ρ : L → ℝ) (m : EuclideanSpace ℝ L) {Q : Matrix L L ℝ}
    (hQ : Q.PosSemidef) (Z : ℕ → Ω → EuclideanSpace ℝ L)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 Q) μ)
    (independent : iIndepFun Z μ) (n : ℕ) :
    HasLaw (modeProcess ρ m Z n)
      (multivariateGaussian (m-modeScale (fun i ↦ ρ i^n) m)
        (∑ k ∈ Finset.range n,covarianceTerm ρ Q k)) μ := by
  have hsum := finite_gaussian_modes (fun k i ↦ ρ i^(n-1-k)) hQ Z hZ independent n
  have he : (∑ k ∈ Finset.range n,covarianceTerm (fun i ↦ ρ i^(n-1-k)) Q 1)=
      ∑ k ∈ Finset.range n,covarianceTerm ρ Q k := by
    calc
      _ = ∑ k ∈ Finset.range n,covarianceTerm ρ Q (n-1-k) := by
        apply Finset.sum_congr rfl
        intro k _
        ext i j
        simp [covarianceTerm_apply,mul_pow]
      _ = _ := Finset.sum_range_reflect _ _
  rw [he] at hsum
  have hS : (∑ k ∈ Finset.range n,covarianceTerm ρ Q k).PosSemidef :=
    posSemidef_sum _ (fun k _ ↦ hQ.mul_mul_conjTranspose_same _)
  have hh := (hasLaw_map (measurable_const_add
    (m-modeScale (fun i ↦ ρ i^n) m)).aemeasurable).fun_comp hsum
  rw [gaussian_translate _ hS] at hh
  exact hh

omit [Fintype L] in
/-- The entering modes contract under synchronous coupling; no
integrability or independence condition is imposed on their initial values. -/
theorem synchronous_modes {ρ : L → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i<1) (x y : ℕ → EuclideanSpace ℝ L)
    (same : ∀ n, x (n+1)-y (n+1)=modeScale ρ (x n-y n)) :
    (∀ n, x n-y n=modeScale (fun i ↦ ρ i^n) (x 0-y 0)) ∧
      Tendsto (fun n ↦ x n-y n) atTop (𝓝 0) := by
  have he (n : ℕ) : x n-y n=modeScale (fun i ↦ ρ i^n) (x 0-y 0) := by
    induction n with
    | zero => ext i; simp
    | succ n ih => rw [same,ih,modeScale_comp]
  refine ⟨he,?_⟩
  have heq : (fun n ↦ x n-y n)=(fun n ↦ modeScale (fun i ↦ ρ i^n) (x 0-y 0)) := funext he
  rw [heq]
  exact modeScale_tendsto hρ hρ1 (x 0-y 0)

end
end MindFormal.A630EncounterLaws
