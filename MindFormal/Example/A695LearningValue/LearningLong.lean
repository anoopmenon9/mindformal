import MindFormal.Example.A695LearningValue.LearningUniformIntegral
import MindFormal.Example.A695LearningValue.LearningSpacing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission LearningKernels
open scoped BigOperators NNReal

variable {N : ℕ}

theorem trained_global_cap (P : Parameters) (D : Display N)
    (H : ℝ≥0) {a : ℝ} (ha : 0 < a) (haH : a ≤ H)
    (hsmall : (N + 1) * (4 * P.m * H) ≤ 1) (hhalf : N * (4 * P.m * H) ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a (H : ℝ), D.input s = 0) :
    ∀ t ∈ Icc 0 (H : ℝ),∀ i j,
      |mindRelation ((reference P D).state t) i j| ≤ P.m*(4*a+4) := by
  have hm0 := P.m_pos
  have ht := trained_blank_cap P D H ha haH hsmall hhalf hu
  let A : ℝ≥0 := ⟨a,ha.le⟩
  have hsa : (N+1)*(4*P.m*A) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left haH
      (by positivity : 0 ≤ (N+1)*(4*P.m))
    change (N+1)*(4*P.m*a) ≤ 1
    nlinarith
  have hca := reference_relation_cap P D A ha hsa
  intro t htime i j
  by_cases hat : a ≤ t
  · exact ht t ⟨hat,htime.2⟩ i j
  · have hc := (hca t ⟨htime.1,(not_le.mp hat).le⟩ i j).le
    change |mindRelation ((reference P D).state t) i j| ≤ 4*P.m*a at hc
    nlinarith [P.m_pos]

def uniformConstant (N : ℕ) (a : ℝ) : ℝ :=
  (4*a+4)*(N+1)*(a+2)+(N^2*(4*a+4)+1)*(3*a+2)

/-- This bound remains uniform for a parameter-dependent finite blank.
Every cap in the conclusion is derived from the primitive small-gain
conditions and zero-start complete reference. -/
theorem long_blank_error (P : Parameters) (D : Display N)
    (H : ℝ≥0) {a : ℝ} (ha : 0 < a) (haH : a ≤ H)
    (hsmall : (N + 1) * (4 * P.m * H) ≤ 1) (hhalf : N * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : N * (P.m * (4 * a + 4)) ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a (H : ℝ), D.input s = 0) (i j : Fin N) :
    |mindRelation ((reference P D).state H) i j-P.m*coefficient P D i j H| ≤
      P.m^2*uniformConstant N a := by
  have hm0 := P.m_pos
  have hcap := trained_global_cap P D H ha haH hsmall hhalf hu
  have he := uniform_error P D ha.le haH (by positivity : 0 ≤ P.m*(4*a+4))
    hfinal hu hcap i j
  have hm : P.m^2 ≤ P.m := by nlinarith [P.m_pos,P.m_lt_one]
  have hE : N^2*(P.m*(4*a+4))+P.m^2 ≤ P.m*(N^2*(4*a+4)+1) := by nlinarith
  calc
    _ ≤ P.m*(P.m*(4*a+4)*(N+1)*(a+2)+
      (N^2*(P.m*(4*a+4))+P.m^2)*(3*a+2)) := he
    _ ≤ P.m*(P.m*(4*a+4)*(N+1)*(a+2)+
      (P.m*(N^2*(4*a+4)+1))*(3*a+2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 3*a+2))) P.m_pos.le
    _ = P.m^2*uniformConstant N a := by unfold uniformConstant; ring

theorem full_tail_bound (P : Parameters) (D : Display 2)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : ∀ s ∈ Ioo a (a + d), D.input s = 0) (i j : Fin 2) :
    |fullCoefficient P D i j (a+d)-coefficient P D i j (a+d)| ≤
      (d+2)*Real.exp (-2*d) := by
  let e := Real.exp (-d)
  have he : 0 < e := Real.exp_pos _
  have hx (k : Fin 2) : 0 ≤ baseX D k (a+d) ∧ baseX D k (a+d) ≤ e := by
    have hb := (base_bounds D k ha).1
    rw [baseX_phase D 0 hd hu k,normalized_zero]
    simp only [flowX,sub_zero,zero_add]
    exact ⟨mul_nonneg hb.1 he.le,(mul_le_mul_of_nonneg_right hb.2 he.le).trans_eq (one_mul _)⟩
  have hr : 0 ≤ baseR D j (a+d) ∧ baseR D j (a+d) ≤ (1+d)*e := by
    have hb := base_bounds D j ha
    rw [baseR_phase D 0 ha hd hu j,normalized_zero]
    simp only [flowR,sub_zero,zero_add]
    constructor
    · exact mul_nonneg (add_nonneg hb.2.1 (mul_nonneg hb.1.1 hd)) he.le
    · exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_right hb.1.2 hd]) he.le
  have hp : 0 ≤ P.β*baseX D i (a+d) := mul_nonneg P.β_pos.le (hx i).1
  have hβ : P.β*baseX D i (a+d) ≤ e := by
    exact (mul_le_mul_of_nonneg_left (hx i).2 P.β_pos.le).trans
      (mul_le_of_le_one_left he.le P.β_lt_one.le)
  have h1 := mul_le_mul hβ hr.2 hr.1 he.le
  have h2 := mul_le_mul hβ (hx j).2 (hx j).1 he.le
  have h0 : 0 ≤ P.β*baseX D i (a+d)*baseR D j (a+d)/2+
      P.β*baseX D i (a+d)*baseX D j (a+d)/4 :=
    add_nonneg (div_nonneg (mul_nonneg hp hr.1) (by norm_num))
      (div_nonneg (mul_nonneg hp (hx j).1) (by norm_num))
  unfold fullCoefficient
  rw [show coefficient P D i j (a+d)+P.β*baseX D i (a+d)*baseR D j (a+d)/2+
    P.β*baseX D i (a+d)*baseX D j (a+d)/4-coefficient P D i j (a+d)=
    P.β*baseX D i (a+d)*baseR D j (a+d)/2+
      P.β*baseX D i (a+d)*baseX D j (a+d)/4 by ring,abs_of_nonneg h0]
  have heq : e*e=Real.exp (-2*d) := by dsimp only [e]; rw [← Real.exp_add]; congr 1; ring
  have hh : e*((1+d)*e)/2+e*e/4 ≤ (d+2)*(e*e) := by nlinarith [sq_nonneg e]
  rw [← heq]
  nlinarith

end
end MindFormal.A695LearningValue.LearningLeading
