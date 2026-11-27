import MindFormal.Tools.ScalarRestart
import MindFormal.Tools.ScalarComparison
import MindFormal.Tools.LoadedBrownian
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A positive original linear-driver tube raises any nonnegative entering
activity. The comparison retains the native nonnegative complete target. -/
theorem scalar_rise {H : ℝ} (hH : 0 ≤ H) (hunit : H=1)
    {ν K δ : ℝ} (hν : 0 ≤ ν) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (x w : C(HorizonTime H,ℝ)) (f T : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H,f s=ν*(T s-x s))
    (hT : ∀ s : HorizonTime H,0 ≤ T s)
    (hw : ∀ s : HorizonTime H,
      |w s-w ⟨0,le_rfl,hH⟩-K*(ν+1)*(s:ℝ)| ≤ δ) :
    K-2*δ ≤ x ⟨H,hH,le_rfl⟩ := by
  let y : C(HorizonTime H,ℝ) := ⟨fun s ↦ K*s,by fun_prop⟩
  let v : C(HorizonTime H,ℝ) := ⟨fun s ↦ K*(ν+1)*s,by fun_prop⟩
  have hy : ScalarDynamics hH y v (fun _ ↦ -ν*K) := by
    refine ⟨(continuous_const : Continuous (fun _ : ℝ ↦ -ν*K)).intervalIntegrable _ _,
      ⟨0,by simp,monotone_const,fun _ _ _ _ ↦ rfl,?_⟩,?_⟩
    · intro s
      change K*s = K*0 + (∫ _ in (0:ℝ)..(s:ℝ),-ν*K) +
        (K*(ν+1)*s-K*(ν+1)*0)+0
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      ring
    · intro s
      exact mul_nonneg hK s.property.1
  have hh := scalar_dissipative_comparison hH y x v w _ f hy hx
    ⟨H,hH,le_rfl⟩ hδ (by
      change K*0-x ⟨0,le_rfl,hH⟩ ≤ δ
      linarith [hx.nonnegative ⟨0,le_rfl,hH⟩]) (fun s _ ↦ by
      simpa only [v,ContinuousMap.coe_mk,mul_zero,sub_zero,abs_sub_comm] using hw s) (by
      intro s _ hxy
      rw [hf]
      change x s ≤ K*s at hxy
      have hs : (s:ℝ) ≤ 1 := s.property.2.trans_eq hunit
      have hbound : x s ≤ K := hxy.trans (mul_le_of_le_one_right hK hs)
      calc
        -ν*K = ν*(-K) := by ring
        _ ≤ ν*(T s-x s) := mul_le_mul_of_nonneg_left (by linarith [hT s]) hν)
  change K*H-x ⟨H,hH,le_rfl⟩ ≤ 2*δ at hh
  rw [show K*H=K by rw [hunit,mul_one]] at hh
  linarith

/-- A single nonzero original row can be forced upward even when its
sources are shared with every other native coordinate. -/
theorem row_linear_control {J : Type*} [Fintype J] (L : J → ℝ)
    (hL : 0 < loadNormSq L) (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (c : J → ℝ) (e : ℝ),0 < e ∧ ∀ (f : J → ℝ) (t : ℝ),
      (∀ j,|f j-c j*t| ≤ e) → |(∑ j,L j*f j)-C*t| ≤ b := by
  classical
  let c := fun j ↦ L j*C/loadNormSq L
  have hc : (∑ j,L j*c j)=C := by
    calc
      _ = ∑ j,L j^2*C/loadNormSq L := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [c]
        ring
      _ = (∑ j,L j^2)*C/loadNormSq L := by
        rw [← Finset.sum_div,← Finset.sum_mul]
      _ = C := by
        change loadNormSq L*C/loadNormSq L=C
        field_simp
  let S := ∑ j,|L j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let e := b/(1+S)
  have he : 0 < e := div_pos hb (by linarith)
  have hbe : S*e ≤ b := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 1+S)).mpr
    nlinarith
  refine ⟨c,e,he,fun f t hf ↦ ?_⟩
  have hid : (∑ j,L j*f j)-C*t=∑ j,L j*(f j-c j*t) := by
    simp_rw [mul_sub,← mul_assoc]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hc]
  rw [hid]
  calc
    |∑ j,L j*(f j-c j*t)| ≤ ∑ j,|L j*(f j-c j*t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,|L j| * e := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = S*e := (Finset.sum_mul _ _ _).symm
    _ ≤ b := hbe

end
end MindFormal.A695LearningValue
