import MindFormal.Tools.ReflectedOU.TimeChange
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The source's complementary error function, with its Gaussian-integral
normalization. Endpoints of the integration interval have zero Lebesgue measure. -/
def erfc (z : ℝ) : ℝ :=
  (2/Real.sqrt Real.pi) * ∫ w in Ici z, Real.exp (-w^2)

/-- The half-normal distribution with standard deviation parameter `a`. -/
def halfNormal (a : ℝ) : Measure ℝ := (gaussianReal 0 (a^2).toNNReal).map abs

instance halfNormal_probability (a : ℝ) : IsProbabilityMeasure (halfNormal a) := by
  unfold halfNormal
  infer_instance

theorem gaussian_abs_tail {v : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    ((gaussianReal 0 v).map abs).real (Ici a) =
      2 * (gaussianReal 0 v).real (Ici a) := by
  have hn : (gaussianReal 0 v).real (Iic (-a)) = (gaussianReal 0 v).real (Ici a) := by
    have hm := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    rw [neg_zero] at hm
    have h := congrArg (fun m : Measure ℝ ↦ m.real (Ici a)) hm
    rw [map_measureReal_apply measurable_neg measurableSet_Ici] at h
    have he : Neg.neg ⁻¹' Ici a = Iic (-a) := by
      ext x
      simp only [mem_preimage,mem_Ici,mem_Iic]
      constructor <;> intro h <;> linarith
    simpa only [he] using h
  rw [map_measureReal_apply measurable_abs measurableSet_Ici]
  have he : abs ⁻¹' Ici a = Ici a ∪ Iic (-a) := by
    ext x
    simp only [mem_preimage,mem_Ici,mem_union,mem_Iic,le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [he,measureReal_union (by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [mem_Ici,mem_Iic] at hx hy
    linarith) measurableSet_Iic,hn]
  ring

theorem gaussian_tail_integral {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal 0 v).real (Ici a) = ∫ x in Ici a, gaussianPDFReal 0 v x := by
  rw [Measure.real,gaussianReal_apply_eq_integral 0 hv,ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ici (fun x _ ↦ gaussianPDFReal_nonneg 0 v x)

theorem gaussian_half_tail (a : ℝ) :
    2*(gaussianReal 0 (1/2)).real (Ici a) = erfc a := by
  rw [gaussian_tail_integral (by norm_num : (1/2 : ℝ≥0) ≠ 0)]
  have hf : gaussianPDFReal 0 (1/2) = fun x : ℝ ↦
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-x^2) := by
    funext x
    have hvar : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
    simp only [gaussianPDFReal,hvar,sub_zero]
    rw [show (2*Real.pi*(1/2:ℝ)) = Real.pi by ring]
    norm_num
  rw [hf,integral_const_mul]
  unfold erfc
  ring

/-- A positive scaling carries the source Gaussian integral to every positive
Gaussian variance. This is a measure identity, not a sample-path reflection. -/
theorem gaussian_tail_erfc {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    2*(gaussianReal 0 v).real (Ici a) = erfc (a/Real.sqrt (2*v)) := by
  let c := Real.sqrt (2*(v : ℝ))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hm : (gaussianReal 0 (1/2)).map (fun x ↦ c*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    dsimp [c]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [← hm,map_measureReal_apply (f := fun x : ℝ ↦ c*x) (by fun_prop) measurableSet_Ici]
  have he : (fun x : ℝ ↦ c*x) ⁻¹' Ici a = Ici (a/c) := by
    ext x
    change a ≤ c*x ↔ a/c ≤ x
    simpa only [mul_comm] using (div_le_iff₀ hc : a/c ≤ x ↔ a ≤ x*c).symm
  rw [he,gaussian_half_tail]

theorem erfc_antitone : Antitone erfc := by
  intro a b hab
  rw [← gaussian_half_tail,← gaussian_half_tail]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Ici_subset_Ici.mpr hab)) (by norm_num)

theorem erfc_pos (a : ℝ) : 0 < erfc a := by
  rw [← gaussian_half_tail]
  apply mul_pos (by norm_num)
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/2 : ℝ≥0) ≠ 0) h
  have hv : volume (Ioo a (a+1)) = 0 := measure_mono_null (fun _ hx ↦ hx.1.le) h'
  norm_num at hv

end
end MindFormal.ReflectedOU
