import MindFormal.Tools.A695LogicPaper.DrawInnovation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The filtered source written as its ordinary convolution with the
continuous original source. No stochastic independence is used here. -/
theorem filteredSource_convolution (ν G : ℝ) (t : ℝ≥0)
    (f : C(ℝ≥0,ℝ)) :
    filteredSource ν G t f=G*(f t-f 0)-
      ∫ s in (0 : ℝ)..(t : ℝ),Real.exp (-ν*((t : ℝ)-s))*ν*
        (G*(f s.toNNReal-f 0)) := by
  rw [filteredSource_continuous]
  unfold endpointFilter ReflectedOU.integralProcess
  rw [mul_sub,← intervalIntegral.integral_const_mul]
  have he : Real.exp (-ν*(t : ℝ))*Real.exp (ν*t)=1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc,he,one_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hes : Real.exp (-ν*(t : ℝ))*Real.exp (ν*s)=
      Real.exp (-ν*((t : ℝ)-s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-ν*(t : ℝ))*Real.exp (ν*s))*ν*(G*(f s.toNNReal-f 0)) := by ring
    _ = _ := by rw [hes]

variable {J : Type*} [Fintype J]

def contrastRow (i j : J) (k : J) : ℝ :=
  (if k=i then 1 else 0)-(if k=j then 1 else 0)

theorem contrastRow_sum (i j : J) (f : J → ℝ) :
    (∑ k,contrastRow i j k*f k)=f i-f j := by
  simp [contrastRow,sub_mul,Finset.sum_sub_distrib]

theorem contrastRow_norm (i j : J) (hij : i≠j) :
    loadNormSq (contrastRow i j)=2 := by
  have he (k : J) : (contrastRow i j k)^2=
      (if k=i then 1 else 0)+(if k=j then 1 else 0) := by
    unfold contrastRow
    split_ifs <;> simp_all
  simp only [loadNormSq,he,Finset.sum_add_distrib]
  norm_num

theorem normalized_contrast (i j : J) (hij : i≠j)
    (f : J → ℝ≥0 → ℝ) (t : ℝ≥0) :
    normalizedPath (contrastRow i j) f t=(Real.sqrt 2)⁻¹*(f i t-f j t) := by
  rw [normalizedPath,contrastRow_norm i j hij,contrastRow_sum]

/-- Filtering the two original activity sources gives the native comparison
Gaussian, with its exact factor sqrt(2), rather than a replacement source. -/
theorem filteredSource_pair (i j : J) (hij : i≠j) (ν σ : ℝ) (t : ℝ≥0)
    (f : J → ℝ≥0 → ℝ) (hc : ∀ k,Continuous (f k)) :
    filteredSource ν (Real.sqrt 2*σ) t (normalizedPath (contrastRow i j) f)=
      σ*((f i t-f j t)-(f i 0-f j 0))-
        ∫ s in (0 : ℝ)..(t : ℝ),Real.exp (-ν*((t : ℝ)-s))*ν*
          (σ*((f i s.toNNReal-f j s.toNNReal)-(f i 0-f j 0))) := by
  have hn : Continuous (normalizedPath (contrastRow i j) f) := by
    simp_rw [funext (normalized_contrast i j hij f)]
    fun_prop
  have he := filteredSource_convolution ν (Real.sqrt 2*σ) t
    ⟨normalizedPath (contrastRow i j) f,hn⟩
  change filteredSource ν (Real.sqrt 2*σ) t (normalizedPath (contrastRow i j) f)=_ at he
  rw [he]
  simp only [ContinuousMap.coe_mk,normalized_contrast i j hij]
  have hroot : Real.sqrt (2 : ℝ)≠0 := by positivity
  congr 1
  · field_simp
  · apply intervalIntegral.integral_congr
    intro s _
    field_simp

end
end MindFormal.A695LogicPaper.PrivatePaper
