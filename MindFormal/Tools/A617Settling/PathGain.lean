import MindFormal.Tools.A617Settling.PathDensity
import MindFormal.Tools.A617Settling.GainDensity
set_option linter.style.header false

/-! Gain point-level avoidance on the set where the forecast coefficient
is nonzero, for an arbitrary measurable functional of the activity source. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem source_path_gain_ne (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : H ≠ 0) (x v w : J) (hxv : x ≠ v) (hwv : w ≠ v)
    (F : C(Icc (0 : ℝ≥0) H, ℝ) → ℝ) (hF : Measurable F)
    (u v₀ w₀ ε a : ℝ) (hε : ε ≠ 0) :
    ∀ᵐ ω ∂μ, F (sourcePaths hB H ω x) ≠ 0 →
      gainPair u (F (sourcePaths hB H ω x))
        (v₀ + ε * sourcePaths hB H ω v ⟨H, bot_le, le_rfl⟩)
        (w₀ + ε * sourcePaths hB H ω w ⟨H, bot_le, le_rfl⟩) ≠ a := by
  let e : Icc (0 : ℝ≥0) H := ⟨H, bot_le, le_rfl⟩
  have hm j : Measurable (fun ω ↦ sourcePaths hB H ω j) :=
    (measurable_pi_apply j).comp (sourcePaths_measurable hB H)
  have he : Measurable (fun p : C(Icc (0 : ℝ≥0) H, ℝ) ↦ p e) :=
    ContinuousMap.measurable_eval e
  let X := fun ω ↦ (F (sourcePaths hB H ω x),
    w₀ + ε * sourcePaths hB H ω w e)
  let Y := fun ω ↦ sourcePaths hB H ω v e
  have hX : Measurable X := (hF.comp (hm x)).prodMk
    (measurable_const.add (measurable_const.mul (he.comp (hm w))))
  have hY : Measurable Y := he.comp (hm v)
  have hi : IndepFun X Y μ := by
    have hi := (sourcePaths_independent hB H).indepFun_prodMk hm x w v hxv hwv
    exact hi.comp ((hF.comp measurable_fst).prodMk
      (measurable_const.add (measurable_const.mul (he.comp measurable_snd)))) he
  have hL : HasLaw Y (gaussianReal 0 H) μ := by
    apply ((hB.brownian v).hasLaw_eval H).congr
    filter_upwards [common_source_version hB] with ω hω
    exact hω v H
  let : NullSingletonClass (μ.map Y) := by
    rw [hL.map_eq]
    exact nullSingletonClass_gaussianReal hH
  let E : Set ((ℝ × ℝ) × ℝ) :=
    {p | p.1.1 ≠ 0 ∧ gainPair u p.1.1 (v₀ + ε * p.2) p.1.2 = a}
  have hE : MeasurableSet E := by
    refine (measurableSet_eq_fun measurable_fst.fst measurable_const).compl.inter ?_
    apply measurableSet_eq_fun _ measurable_const
    unfold gainPair Saturation.ratio
    fun_prop
  have hc (p : ℝ × ℝ) : {y : ℝ | (p,y) ∈ E}.Countable := by
    by_cases hp : p.1 = 0
    · simp only [E, mem_ofPred_eq, hp, ne_eq, not_true_eq_false, false_and]
      exact countable_empty
    · apply ((gainPair_level_countable u p.1 p.2 a hp).preimage
        (show Function.Injective (fun y : ℝ ↦ v₀ + ε * y) from
          fun y z hyz ↦ mul_left_cancel₀ hε (add_left_cancel hyz))).mono
      exact fun _ hy ↦ hy.2
  have hn := independent_countable_sections_null hX hY hi E hE hc
  apply ae_iff.mpr
  simpa only [E, X, Y, mem_ofPred_eq, not_imp, not_not] using hn

end
end MindFormal.A617Settling
