import MindFormal.Tools.BrownianReflectionPrinciple
import Mathlib.MeasureTheory.Constructions.Pi
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Independent blocks, each with independent two coordinates, can be
split into two independent vectors. This is a law statement, without a
claim that separate filtrations may simply be joined. -/
theorem independent_block_split {Ω I S F G : Type*} [MeasurableSpace Ω]
    [Finite I] [MeasurableSpace S] [MeasurableSpace F] [MeasurableSpace G]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : I → Ω → S}
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (f : I → S → F) (g : I → S → G)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, IndepFun (fun ω ↦ f i (Z i ω)) (fun ω ↦ g i (Z i ω)) μ) :
    IndepFun (fun ω i ↦ f i (Z i ω)) (fun ω i ↦ g i (Z i ω)) μ := by
  let := Fintype.ofFinite I
  let e := MeasurableEquiv.arrowProdEquivProdArrow F G I
  have hp := (hi.comp (fun i z ↦ (f i z, g i z))
    (fun i ↦ (hf i).prodMk (hg i))).map_fun_eq_pi_map
      (fun i ↦ (((hf i).comp (hm i)).prodMk ((hg i).comp (hm i))).aemeasurable)
  have hfm := (hi.comp f hf).map_fun_eq_pi_map
    (fun i ↦ ((hf i).comp (hm i)).aemeasurable)
  have hgm := (hi.comp g hg).map_fun_eq_pi_map
    (fun i ↦ ((hg i).comp (hm i)).aemeasurable)
  simp only [Function.comp_apply] at hp hfm hgm
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop) (by fun_prop)).mpr
  rw [hfm, hgm]
  have hs := measurePreserving_arrowProdEquivProdArrow F G I
    (fun i ↦ μ.map (fun ω ↦ f i (Z i ω)))
    (fun i ↦ μ.map (fun ω ↦ g i (Z i ω)))
  have he : μ.map (fun ω ↦ ((fun i ↦ f i (Z i ω)), fun i ↦ g i (Z i ω))) =
      (μ.map (fun ω i ↦ (f i (Z i ω), g i (Z i ω)))).map e := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    rfl
  rw [he, hp]
  have hpair (i : I) := (hfg i).map_prod_eq_prod_map_map
    (((hf i).comp (hm i)).aemeasurable) (((hg i).comp (hm i)).aemeasurable)
  exact (congrArg (fun measures : I → Measure (F × G) ↦ (Measure.pi measures).map e)
    (funext hpair)).trans hs.map_eq

def jointNatural {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (W : I → ℝ≥0 → Ω → ℝ) (hm : ∀ i t, Measurable (W i t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
  Filtration.natural (fun t ω i ↦ W i t ω)
    (fun t ↦ (Measurable.of_eval (fun i ↦ hm i t)).stronglyMeasurable)

/-- A jointly independent measurable Brownian family is Brownian on its
joint natural filtration. The future/past assertion is proved jointly. -/
theorem joint_natural {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : I → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsBrownianReal (W i) μ) (hm : ∀ i t, Measurable (W i t))
    (hi : iIndepFun (fun i ω t ↦ W i t ω) μ) :
    BrownianFiltration μ (jointNatural W hm) W where
  brownian := hW
  adapted i t := (continuous_apply i).comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural
      (fun t ↦ (Measurable.of_eval (fun i ↦ hm i t)).stronglyMeasurable) t)
  joint_independent := hi
  future_independent s := by
    change Indep ((jointNatural W hm) s) _ μ
    rw [jointNatural, Filtration.natural_eq_comap]
    have h := independent_block_split
      (Z := fun i ω t ↦ W i t ω) (fun i ↦ Measurable.of_eval (hm i)) hi
      (fun _ x (t : Iic s) ↦ x t) (fun _ x t ↦ x (s + t) - x s)
      (by fun_prop) (by fun_prop) (fun i ↦ (hW i).indepFun_shift s |>.symm)
    exact h.comp (by fun_prop : Measurable (fun x : I → Iic s → ℝ ↦
      fun t i ↦ x i t)) (by fun_prop : Measurable (fun x : I → ℝ≥0 → ℝ ↦
      fun p : I × ℝ≥0 ↦ x p.1 p.2))

end
end MindFormal.A709HeldConcepts
