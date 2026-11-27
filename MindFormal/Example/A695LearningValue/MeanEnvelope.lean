import MindFormal.Example.A695LearningValue.MeanPathBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory ProbabilityTheory DeterministicBrownianShift.Joint
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def horizon : ℝ≥0 := 1/1000000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem brownian (B : EquationGround Ω Sources) :
    BrownianFiltration B.μ B.filtration B.brownian :=
  ⟨B.isBrownian,B.adapted,B.joint_independent,B.future_independent⟩

def maximum (B : EquationGround Ω Sources) (ω : Ω) : ℝ :=
  ‖sourcePaths (brownian B) horizon ω‖

theorem maximum_nonneg (B : EquationGround Ω Sources) (ω : Ω) : 0 ≤ maximum B ω :=
  norm_nonneg _

theorem maximum_measurable (B : EquationGround Ω Sources) : Measurable (maximum B) :=
  (sourcePaths_measurable (brownian B) horizon).norm

/-- The original finite Brownian maximum controls every original driver.
The constant positive loading is retained. -/
theorem driver_maximum {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (side : Bool) :
    ∀ᵐ ω ∂B.μ, ∀ t : ℝ≥0, t ≤ horizon → ∀ c,
      |(native hn B hB side ω).driver t c| ≤ maximum B ω := by
  filter_upwards [native_fields hn B hB side,common_source_version (brownian B)]
    with ω hf hc t ht c
  rw [hf.1]
  split_ifs
  · exact (abs_zero.le.trans (maximum_nonneg B ω))
  · rw [abs_mul,abs_of_pos hn,← hc]
    have he : |continuousSource (brownian B)
        (A630GameLearning.Source.originalSource c) t ω| ≤ maximum B ω :=
      ((sourcePaths (brownian B) horizon ω
        (A630GameLearning.Source.originalSource c)).norm_coe_le_norm
          ⟨t,t.coe_nonneg,ht⟩).trans
        (norm_le_pi_norm (sourcePaths (brownian B) horizon ω)
          (A630GameLearning.Source.originalSource c))
    exact (mul_le_mul_of_nonneg_left he hn.le).trans
      (mul_le_of_le_one_left (maximum_nonneg B ω) hn1)

theorem exp_linear (M : ℝ) : 1+M ≤ 2*Real.exp (M^2) := by
  have he := Real.add_one_le_exp (M^2)
  nlinarith [sq_nonneg (M-1)]

theorem native_envelope {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (side : Bool) :
    ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc 0 (horizon : ℝ),
      (∀ i, |x (native hn B hB side ω) i t| ≤ 8*Real.exp ((maximum B ω)^2)) ∧
      (∀ i, |r (native hn B hB side ω) i t| ≤ 8*Real.exp ((maximum B ω)^2)) ∧
      (∀ i b, |v (native hn B hB side ω) i b t| ≤
        2*Real.exp (1+2*(maximum B ω)^2)) ∧
      (∀ b, |delta (native hn B hB side ω) b t| ≤
        193*Real.exp (1+3*(maximum B ω)^2)) := by
  filter_upwards [driver_maximum hn hn1 B hB side,native_primary hn B hB side]
    with ω hw hp t ht
  let G := native hn B hB side ω
  let M := maximum B ω
  have hM : 0 ≤ M := maximum_nonneg B ω
  have hsx (i : Fin 4) : x G i 0 ≤ 1 := by
    change mindActivity ((native hn B hB side ω).state 0) i ≤ 1
    rw [native_zero]
    cases side <;> fin_cases i <;> norm_num [start,mindActivity]
  have hsr (i : Fin 4) : r G i 0 ≤ 1 := by
    change mindTrace ((native hn B hB side ω).state 0) i () ≤ 1
    rw [native_zero]
    cases side <;> fin_cases i <;> norm_num [start,mindTrace]
  have hsv (i : Fin 4) (b : Fin 2) : v G i b 0 = 0 := by
    change mindValue ((native hn B hB side ω).state 0) i b () = 0
    rw [native_zero]
    rfl
  have hb (i : Fin 4) := base_envelope G (native_drift hn B hB side ω)
    horizon (by norm_num [horizon]) hM hsx hsr hw i t ht
  have hbase : 4*(1+M) ≤ 8*Real.exp (M^2) := by
    linarith [exp_linear M]
  have hx (i : Fin 4) : |x G i t| ≤ 8*Real.exp (M^2) := (hb i).1.trans hbase
  have hr (i : Fin 4) : |r G i t| ≤ 8*Real.exp (M^2) := (hb i).2.trans hbase
  have hv (i : Fin 4) (b : Fin 2) :
      |v G i b t| ≤ 2*Real.exp (1+2*M^2) := by
    have he := value_envelope G (native_drift hn B hB side ω) hp
      horizon (by norm_num [horizon]) hM hsx hsr hsv hw i b t ht
    have htH : t ≤ 1/1000000 := ht.2
    have he0 : 512*(1+M)^2*t ≤ 1+M^2 := by
      have hm := mul_le_mul_of_nonneg_left htH (by positivity : 0 ≤ 512*(1+M)^2)
      nlinarith [sq_nonneg (M-1)]
    apply he.trans
    calc
      _ ≤ (2*Real.exp (M^2))*Real.exp (1+M^2) :=
        mul_le_mul (exp_linear M) (Real.exp_le_exp.mpr he0)
          (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add];congr 2;ring
  refine ⟨hx,hr,hv,?_⟩
  intro b
  have hV : ‖fun p : Fin 4 × Fin 2 ↦ v G p.1 p.2 t‖ ≤
      2*Real.exp (1+2*M^2) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun p ↦ by
      rw [Real.norm_eq_abs];exact hv p.1 p.2)
  have he := delta_envelope G (by positivity : 0 ≤ 8*Real.exp (M^2)) t hx hr b
  have he1 : 1 ≤ Real.exp (1+3*M^2) := Real.one_le_exp (by positivity)
  have heq : 12*(8*Real.exp (M^2))*(2*Real.exp (1+2*M^2)) =
      192*Real.exp (1+3*M^2) := by
    have he : Real.exp (M^2)*Real.exp (1+2*M^2)=Real.exp (1+3*M^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = 192*(Real.exp (M^2)*Real.exp (1+2*M^2)) := by ring
      _ = _ := by rw [he]
  apply he.trans
  have hh := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 12*(8*Real.exp (M^2)))
  rw [heq] at hh
  linarith

/-- Derived exponential-square integrability at every coefficient used
below, on the original probability space. -/
theorem integrable_exponential (B : EquationGround Ω Sources) {C K : ℝ}
    (hC : C ≤ 250000) :
    Integrable (fun ω ↦ Real.exp (K+C*(maximum B ω)^2)) B.μ := by
  let : IsProbabilityMeasure B.μ := B.probability
  have hi := source_path_exponential_square (brownian B) horizon (by norm_num [horizon])
  have hi' : Integrable (fun ω ↦ Real.exp ((250000:ℝ)*(maximum B ω)^2)) B.μ := by
    convert hi using 1
    funext ω
    congr 1
    norm_num [maximum,horizon]
    ring
  apply (hi'.const_mul (Real.exp K)).mono'
    ((((maximum_measurable B).pow_const 2).const_mul C).const_add K).exp.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) K)

end
end MindFormal.A695LearningValue.NativeMean
