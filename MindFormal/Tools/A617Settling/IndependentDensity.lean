import MindFormal.Tools.A617Settling.ScoreCone
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! An independent atomless coordinate and an injective section give a
null level set, even when the other coordinates are path functionals. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem independent_injective_level_null {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) [NullSingletonClass (μ.map Y)]
    (F : S × ℝ → ℝ) (hF : Measurable F)
    (hinj : ∀ s, Function.Injective (fun y ↦ F (s, y))) (a : ℝ) :
    μ {ω | F (X ω,Y ω) = a} = 0 := by
  have hE : MeasurableSet {p : S × ℝ | F p = a} :=
    measurableSet_eq_fun hF measurable_const
  have hp : ((μ.map X).prod (μ.map Y)) {p : S × ℝ | F p = a} = 0 := by
    apply Measure.measure_prod_null_of_ae_null hE
    apply Eventually.of_forall
    intro s
    have hs : ({y : ℝ | F (s,y) = a} : Set ℝ).Subsingleton := by
      intro y hy z hz
      exact hinj s (hy.trans hz.symm)
    exact hs.countable.measure_zero _
  have hm := hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [← hm, Measure.map_apply (hX.prodMk hY) hE] at hp
  exact hp

theorem independent_gaussian_score_ne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ × ℝ} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {T : ℝ≥0} (hT : T ≠ 0) (hL : HasLaw Y (gaussianReal 0 T) μ)
    (c : Bool) (v ε a : ℝ) (hε : ε ≠ 0) :
    ∀ᵐ ω ∂μ, score c (X ω).1 (v + ε * Y ω) (X ω).2 ≠ a := by
  let : NullSingletonClass (μ.map Y) := by
    rw [hL.map_eq]
    exact nullSingletonClass_gaussianReal hT
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ score c p.1.1 (v + ε * p.2) p.1.2
  have hF : Measurable F := by
    have ht := Saturation.tanh_lipschitz.continuous.measurable
    cases c <;> simp only [F, score, Bool.false_eq_true, ite_false, ite_true] <;>
      exact measurable_fst.fst.add
        (((ht.comp (measurable_const.add (measurable_const.mul measurable_snd))).add
          (by first | exact (ht.comp measurable_fst.snd).neg |
            exact ht.comp measurable_fst.snd)).div_const 10)
  have hiF (s : ℝ × ℝ) : Function.Injective (fun y ↦ F (s,y)) := by
    intro y z hyz
    have ht : Real.tanh (v + ε * y) = Real.tanh (v + ε * z) := by
      cases c <;> simp only [F, score, Bool.false_eq_true, ite_false, ite_true] at hyz <;>
        linarith only [hyz]
    exact mul_left_cancel₀ hε (add_left_cancel (Saturation.tanh_strictMono.injective ht))
  apply ae_iff.mpr
  simpa only [not_not, F] using independent_injective_level_null hX hY hi F hF hiF a

end
end MindFormal.A617Settling
