import MindFormal.Chapters.Ch07
import MindFormal.Example.A695LearningValue.ReturnStart
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory A641Awareness A641Awareness.ZeroTargets
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- RC2 paragraph 1. The full threshold test gives support/load causes;
the internally constructed early/late native controls have the same zero
reference links and probe load, with opposite recall and failure chances.
The last part supplies the strict same-noise passage comparison even with
both entering activities below awareness. It uses the complete admitted
zero-target family, retaining both writers, gain, III, D4 and native races.
No successful reference, passage event or comparison probability is supplied. -/
@[clause "12.20" 1]
theorem result_12_20_1_L698
    (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∀ {X1 X2 G1 G2 : ℝ}, 0 ≤ X1 → 0 ≤ X2 → 0 < G1 → 0 < G2 →
      (X2 < X1 → G2 = G1 → X2 / (X2 + G2) < X1 / (X1 + G1)) ∧
      (0 < X1 → X2 = X1 → G1 < G2 → X2 / (X2 + G2) < X1 / (X1 + G1))) ∧
    (∀ t ∈ Icc 0 (recallEarlyRational.horizon recallEarly_facts.wellPosed : ℝ), ∀ i j,
      mindRelation ((recallEarlyRational.reference recallEarly_facts.admissible
        recallEarly_facts.wellPosed).path.IccExtend
          (recallEarlyRational.horizon recallEarly_facts.wellPosed).coe_nonneg t) i j = 0) ∧
    (∀ t ∈ Icc 0 (recallLateRational.horizon recallLate_facts.wellPosed : ℝ), ∀ i j,
      mindRelation ((recallLateRational.reference recallLate_facts.admissible
        recallLate_facts.wellPosed).path.IccExtend
          (recallLateRational.horizon recallLate_facts.wellPosed).coe_nonneg t) i j = 0) ∧
    (∀ s ∈ Ico (5/8 : ℝ) (3/4),
      (recallEarlyRational.reference recallEarly_facts.admissible
        recallEarly_facts.wellPosed).rest 0 s = 2) ∧
    (∀ s ∈ Ico (1 : ℝ) (9/8),
      (recallLateRational.reference recallLate_facts.admissible
        recallLate_facts.wellPosed).rest 0 s = 2) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallEarly_facts G hG).data.toPhysicalBrownianData
      S.reads.awarenessBar ≤ mindActivity ((S.globalData z).state (5/8)) 0) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallLate_facts G hG).data.toPhysicalBrownianData
      ∀ s ∈ Icc (1 : ℝ) (9/8), mindActivity ((S.globalData z).state s) 0 < S.reads.awarenessBar) ∧
    (∀ (P : Parameters) (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
      (a b : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) (bar : ℝ), a < b → 0 < H → (b : ℝ) < bar →
      B.μ.real (ReturnStart.hit P B hB a v H bar) <
        B.μ.real (ReturnStart.hit P B hB b v H bar) ∧
      (∀ ω t i, normalizedTarget (mind P).activity.σ (mind P).activity.g
        (assembledInputs (global P B hB a v ω).data
          ((global P B hB a v ω).input t) ((global P B hB a v ω).pulse t)
          ((global P B hB a v ω).state t)) i = 0) ∧
      (∀ ω t i, normalizedTarget (mind P).activity.σ (mind P).activity.g
        (assembledInputs (global P B hB b v ω).data
          ((global P B hB b v ω).input t) ((global P B hB b v ω).pulse t)
          ((global P B hB b v ω).state t)) i = 0) ∧
      (∀ᵐ ω ∂B.μ, ∀ t,
        (global P B hB a v ω).driver t (.inr (.inl 0)) =
          (global P B hB b v ω).driver t (.inr (.inl 0)))) := by
  obtain ⟨hs, hw1, hw2, hl1, hl2, he, hf⟩ := result_RC2_clause_1 G hG
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hl1 hl2
  refine ⟨hs, hw1, hw2, hl1, hl2, he, hf, ?_⟩
  intro P B hB a b v H bar hab hH hb
  refine ⟨ReturnStart.strict_passage P B hB hab v H hH hb,
    actual_target_zero P B hB a v, actual_target_zero P B hB b v, ?_⟩
  filter_upwards [ae_fields P B hB a v, ae_fields P B hB b v] with ω h1 h2 t
  rw [h1.1 t, h2.1 t]

end
end MindFormal.A695LearningValue
