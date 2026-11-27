import MindFormal.Run.Ground
import MindFormal.Tools.OwnNoiseToolkit.PublishedBrownian
import LevyStochCalc.Probability.ProgressiveCadlag
set_option linter.style.header false

/-! Admission of external progressive sensory programs. The supplied objects
are primitive signals, and the native state and action records are constructed
by the existing solver. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open LevyStochCalc.Probability
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

/-- A bounded external progressive signal is a causal native world. It
ignores actions, and its strict-past evaluation is therefore structural. -/
def progressiveWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (u : Ω → ℝ → Fin N → ℝ)
    (hp : ∀ i, ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ u ω t i))
    (hu : ∀ ω t, 0 ≤ t → 0 ≤ u ω t)
    (hs : ∀ ω t, 0 ≤ t → ∀ i, i ∉ I.sensed → u ω t i = 0)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ ω t, 0 ≤ t → ‖u ω t‖ ≤ B) :
    ConstructedWorld I G where
  world := fun t _ ω ↦ u ω t
  causal := {
    joint := Measurable.of_eval (fun i ↦ (hp i).measurable_uncurry.comp
      (measurable_snd.prodMk (measurable_coe_nnreal_real.comp measurable_fst.fst)))
    history_progressive := by
      intro H
      have hip (i : Fin N) : Measurable[(inferInstance : MeasurableSpace (Iic (H : ℝ))).prod
          (G.filtration H)] (fun p : Iic (H : ℝ) × Ω ↦ u p.2 p.1 i) := by
        have hi := (hp i).isStronglyProgressive.isProgressive (H : ℝ)
        have he : (H : ℝ).toNNReal = H := by ext; exact Real.coe_toNNReal _ H.coe_nonneg
        change Measurable[(inferInstance : MeasurableSpace (Iic (H : ℝ))).prod
          (G.filtration (H : ℝ).toNNReal)] (fun p : Iic (H : ℝ) × Ω ↦ u p.2 p.1 i) at hi
        rw [he] at hi
        exact hi
      let : MeasurableSpace Ω := G.filtration H
      change Measurable (fun p : (Iic H × {h : FiniteActionHistory (Fin N) //
        ChronologicalHistory h}) × Ω ↦ u p.2 ((p.1.1 : ℝ≥0) : ℝ))
      apply Measurable.of_eval
      intro i
      let f : (Iic H × {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) × Ω →
          Iic (H : ℝ) × Ω := fun p ↦
        (⟨((p.1.1 : ℝ≥0) : ℝ),by exact_mod_cast p.1.1.property⟩,p.2)
      have hf : Measurable f := ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).subtype_mk).prodMk measurable_snd
      exact (hip i).comp hf
    common_bound := Filter.Eventually.of_forall fun ω _ _ _ _ ↦
      ⟨B,hB,fun t ht ↦ hb ω t ht.1⟩ }
  nonnegative := fun ω _ _ t ht ↦ hu ω t ht
  off_sensed := fun ω _ _ t ht i hi ↦ hs ω t ht i hi

end
end MindFormal.A617Judgment
