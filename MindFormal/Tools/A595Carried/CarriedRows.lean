import MindFormal.Tools.ReceiptTiming.LinearSystem

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

def rowMatrix (m β : ℝ) (x r : I → ℝ) (i j k : I) : ℝ :=
  -m*((1-β)*r j*x k+if k=j then β*x i else 0)

def rowForcing (m β : ℝ) (x r u : I → ℝ) (i j : I) : ℝ :=
  m*((1-β)*r j*u i+β*x i*r j)

def rowField (m β : ℝ) (x r u : I → ℝ) (i : I) (w : I → ℝ) (j : I) : ℝ :=
  m*((1-β)*r j*(u i-∑ k,w k*x k)+β*x i*(r j-w j))

theorem rowMatrix_equation (m β : ℝ) (x r u : I → ℝ) (i : I) (w : I → ℝ) :
    ReceiptTiming.matrixApply (rowMatrix m β x r i) w+rowForcing m β x r u i =
      rowField m β x r u i w := by
  ext j
  simp only [ReceiptTiming.matrixApply,rowMatrix,rowForcing,rowField,Pi.add_apply]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,zero_mul,mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true]
  simp only [mul_assoc,← Finset.mul_sum]
  have hs : (∑ k,x k*w k)=∑ k,w k*x k := Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  rw [hs]
  ring

/-- The installed finite linear-system solver integrates every row from its
own entering bank. Activity, D4 presence and world drive are coefficients;
neither an endpoint matrix nor a relation innovation is an argument. -/
theorem carried_rows {H : ℝ} (hH : 0 ≤ H) (m β : ℝ)
    (x r u : ℝ → I → ℝ) (hx : Continuous x) (hr : Continuous r) (hu : Continuous u)
    (G : I → I → ℝ) :
    ∃ W : I → C(HorizonTime H,I → ℝ),
      (∀ i t,W i t=G i+∫ s in (0 : ℝ)..(t : ℝ),
        rowField m β (x s) (r s) (u s) i ((W i).IccExtend hH s)) ∧
      (∀ i j,AbsolutelyContinuousOnInterval (fun t ↦ (W i).IccExtend hH t j) 0 H) ∧
      (∀ i t,t ∈ Icc 0 H → HasDerivWithinAt ((W i).IccExtend hH)
        (rowField m β (x t) (r t) (u t) i ((W i).IccExtend hH t)) (Icc 0 H) t) := by
  have hA (i : I) : Continuous (fun t ↦ rowMatrix m β (x t) (r t) i) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    unfold rowMatrix
    split_ifs <;> fun_prop
  have hf (i : I) : Continuous (fun t ↦ rowForcing m β (x t) (r t) (u t) i) := by
    unfold rowForcing
    fun_prop
  have he (i : I) := ReceiptTiming.continuous_linear_system_exists hH
    (fun t ↦ rowMatrix m β (x t) (r t) i)
    (fun t ↦ rowForcing m β (x t) (r t) (u t) i) (hA i) (hf i) (G i)
  choose W hW using he
  refine ⟨W,?_,?_,?_⟩
  · intro i t
    simpa only [rowMatrix_equation] using hW i t
  · intro i j
    exact ReceiptTiming.continuous_linear_system_ac hH _ _ (hA i) (hf i) (G i) (W i) (hW i) j
  · intro i t ht
    simpa only [rowMatrix_equation] using
      ReceiptTiming.continuous_linear_system_derivative hH _ _ (hA i) (hf i) (G i) (W i) (hW i) t ht

end
end MindFormal.A595Carried.CT1
