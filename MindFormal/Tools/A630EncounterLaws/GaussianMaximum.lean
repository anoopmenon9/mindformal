import MindFormal.Tools.A630EncounterLaws.Offset
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω C : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype C] [Nonempty C] [LinearOrder C]

/-- The finite maximum agrees with a checked maximizing coordinate. -/
theorem upper_winner (u : C → ℝ) : upper u=u (Quantal.winner u) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun a _ ↦ Quantal.winner_max u a)
  · exact le_upper _ _

omit [LinearOrder C] in
theorem measurable_upper (X : C → Ω → ℝ) (hm : ∀ a, Measurable (X a)) :
    Measurable (fun ω ↦ upper (fun a ↦ X a ω)) := by
  have h := Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
    (fun a _ ↦ hm a)
  convert h using 1
  funext ω
  exact (Finset.sup'_apply Finset.univ_nonempty X ω).symm

omit [IsProbabilityMeasure μ] in
theorem integrable_upper (X : C → Ω → ℝ) (hm : ∀ a, Measurable (X a))
    (hi : ∀ a, Integrable (X a) μ) : Integrable (fun ω ↦ upper (fun a ↦ X a ω)) μ := by
  refine (integrable_finsetSum (Finset.univ : Finset C) (fun a _ ↦ (hi a).abs)).mono'
    (measurable_upper X hm).aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,upper_winner]
  exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (X a ω))
    (Finset.mem_univ (Quantal.winner (fun a ↦ X a ω)))

/-- Jensen and the finite exponential sum derive the maximum price;
no expected-maximum estimate is supplied as a premise. Independence is
not needed for this bound. Centered Gaussian coordinates meet its MGF
hypotheses at their actual declared variance. -/
theorem subgaussian_maximum (X : C → Ω → ℝ) (hm : ∀ a, Measurable (X a))
    {σ : ℝ≥0} (hs : 0 < σ) (sg : ∀ a, HasSubgaussianMGF (X a) (σ^2) μ)
    (centered : ∀ a, (∫ ω, X a ω ∂μ)=0) :
    (∫ ω, upper (fun a ↦ X a ω) ∂μ) ≤
      (σ:ℝ)*Real.sqrt (2*Real.log (Fintype.card C)) := by
  have hint := integrable_upper X hm (fun a ↦ (sg a).integrable)
  have hcard : 1 ≤ Fintype.card C := Fintype.card_pos
  by_cases hc : Fintype.card C=1
  · obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hc
    have he : (fun ω ↦ upper (fun b ↦ X b ω))=X a := by
      funext ω
      rw [upper_winner]
      exact congrArg (fun b ↦ X b ω) (ha _)
    rw [he,centered a,hc]
    simp
  have hd : (1:ℝ)<Fintype.card C := by exact_mod_cast (by omega : 1 < Fintype.card C)
  have hl : 0 < Real.log (Fintype.card C) := Real.log_pos hd
  let b := Real.sqrt (2*Real.log (Fintype.card C))
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b^2=2*Real.log (Fintype.card C) := Real.sq_sqrt (by positivity)
  have hs' : (0:ℝ)<σ := hs
  let t : ℝ := b/σ
  have ht : 0 < t := div_pos hb hs'
  have bound : ∀ ω, Real.exp (t*upper (fun a ↦ X a ω)) ≤
      ∑ a, Real.exp (t*X a ω) := by
    intro ω
    rw [upper_winner]
    exact Finset.single_le_sum (fun a _ ↦ (Real.exp_pos (t*X a ω)).le)
      (Finset.mem_univ (Quantal.winner (fun a ↦ X a ω)))
  have hexp : Integrable (fun ω ↦ Real.exp (t*upper (fun a ↦ X a ω))) μ := by
    refine (integrable_finsetSum (Finset.univ : Finset C)
      (fun a _ ↦ (sg a).integrable_exp_mul t)).mono'
      ((measurable_upper X hm).const_mul t).exp.aestronglyMeasurable ?_
    filter_upwards [] with ω
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using bound ω
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ ↦ mem_univ _))
      (hint.const_mul t) hexp
  have hi : Real.exp (t*(∫ ω, upper (fun a ↦ X a ω) ∂μ)) ≤
      (Fintype.card C:ℝ)*Real.exp ((σ:ℝ)^2*t^2/2) := by
    calc
      _ ≤ ∫ ω, Real.exp (t*upper (fun a ↦ X a ω)) ∂μ := by
        simpa only [integral_const_mul] using hj
      _ ≤ ∫ ω, ∑ a, Real.exp (t*X a ω) ∂μ :=
        integral_mono hexp (integrable_finsetSum (Finset.univ : Finset C)
          (fun a _ ↦ (sg a).integrable_exp_mul t)) bound
      _ = ∑ a, ∫ ω, Real.exp (t*X a ω) ∂μ :=
        integral_finsetSum _ (fun a _ ↦ (sg a).integrable_exp_mul t)
      _ ≤ ∑ _a : C, Real.exp ((σ:ℝ)^2*t^2/2) := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [mgf,NNReal.coe_pow] using (sg a).mgf_le t
      _ = _ := by simp
  rw [← Real.exp_log (by positivity : (0:ℝ)<Fintype.card C),← Real.exp_add] at hi
  have he := Real.exp_le_exp.mp hi
  have ht2 : (σ:ℝ)^2*t^2=b^2 := by dsimp [t]; field_simp
  rw [ht2] at he
  have he' := mul_le_mul_of_nonneg_left he hs'.le
  have hcancel : (σ:ℝ)*t=b := by dsimp [t]; field_simp
  rw [← mul_assoc,hcancel] at he'
  change _ ≤ (σ:ℝ)*b
  nlinarith

end
end MindFormal.A630EncounterLaws
