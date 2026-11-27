import MindFormal.Tools.A630EncounterLaws.GaussianRegret
import MindFormal.Tools.A617Market.Gaussian
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market
open scoped NNReal

variable {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]

omit [Nonempty C] [LinearOrder C] in
theorem gaussian_difference (u : C → ℝ) {σ : ℝ≥0} (a b : C) (hab : a ≠ b) :
    HasLaw (fun e : C → ℝ ↦ (u a+e a)-(u b+e b))
      (gaussianReal (u a-u b) (σ^2+σ^2)) (gaussianErrors σ) := by
  have hi : IndepFun (fun e : C → ℝ ↦ e a) (fun e ↦ e b) (gaussianErrors σ) :=
    (iIndepFun_pi (fun _ : C ↦ aemeasurable_id)).indepFun hab
  have hneg := gaussianReal_neg (gaussian_coordinate σ b)
  have hz : HasLaw (fun e : C → ℝ ↦ e a + -e b)
      (gaussianReal 0 (σ^2+σ^2)) (gaussianErrors σ) := by
    refine ⟨((measurable_pi_apply a).add (measurable_pi_apply b).neg).aemeasurable,?_⟩
    simpa only [Pi.add_def,Function.comp_def,id_eq,neg_zero,zero_add] using
      gaussianReal_add_gaussianReal_of_indepFun
        (hi.comp measurable_id measurable_neg) (gaussian_coordinate σ a) hneg
  have h := gaussianReal_add_const hz (u a-u b)
  simp only [zero_add] at h
  apply h.congr
  filter_upwards [] with e
  ring

/-- The strict binary Gaussian comparison on any two-element actual
menu has the displayed probit probability. Ties are proved null from
the positive contrast variance rather than dropped by convention. -/
theorem binary_gaussian (u : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ)
    (a b : C) (hab : a ≠ b) (cover : ∀ c, c=a ∨ c=b) :
    Quantal.response (gaussianErrors σ) u a=
      normalCDF ((u a-u b)/(Real.sqrt 2*(σ:ℝ))) := by
  let Z := fun e : C → ℝ ↦ (u a+e a)-(u b+e b)
  have hZ := gaussian_difference (σ:=σ) u a b hab
  have hv : (σ^2+σ^2) ≠ 0 := by positivity
  let : NullSingletonClass (gaussianReal (u a-u b) (σ^2+σ^2)) :=
    nullSingletonClass_gaussianReal hv
  have hn : (gaussianErrors σ) {e | Z e=0}=0 := by
    calc
      _ = (gaussianReal (u a-u b) (σ^2+σ^2)) {x | x=0} :=
        hZ.measure_eq (measurableSet_eq_fun measurable_id measurable_const)
      _ = 0 := by simp
  have hae : ∀ᵐ e ∂gaussianErrors σ, Z e ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hn
  have he : {e : C → ℝ | Quantal.winner (fun c ↦ u c+e c)=a} =ᵐ[gaussianErrors σ]
      {e | 0 < Z e} := by
    filter_upwards [hae] with e he
    apply propext
    constructor
    · intro hw
      have hm := Quantal.winner_max (fun c ↦ u c+e c) b
      rw [hw] at hm
      exact lt_of_le_of_ne (sub_nonneg.mpr hm) (Ne.symm he)
    · intro hz
      apply Quantal.winner_of_strict
      intro c hc
      rcases cover c with rfl | rfl
      · exact (hc rfl).elim
      · exact sub_pos.mp hz
  unfold Quantal.response
  rw [measureReal_congr he,gaussian_positive_chance hZ hv]
  have hvreal : ((σ^2+σ^2:ℝ≥0):ℝ)=2*(σ:ℝ)^2 := by
    simp only [NNReal.coe_add,NNReal.coe_pow]
    ring
  rw [hvreal,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq σ.coe_nonneg]

end
end MindFormal.A630EncounterLaws
