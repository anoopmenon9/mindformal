import MindFormal.Chapters.Ch10.A617PaperConsumers.LearningTables
import MindFormal.Example.A617PaperConsumers.FormationSigned

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped NNReal

/-- 06.26.4. P: the one fixed positive Formation family, on any original
completed Brownian ground, with all fifteen words and all three native
preparations. H: only the native ground contract. C: on one measurable
event of probability above .99, every one of the four active AB relations
has terminal weak error integral >.0034 and full weak binding integral
<-.911. Both integrals are locally integrable consequences of the actual
full II equation. Gain, both learned value kinds, focus, original relation
innovations and the strictly past returned-input world are retained. -/
@[clause "06.26" 4]
theorem result_06_26_4_L622 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Formation.Coord) (hB : CompletedEquationGround B) :
    0 < Formation.deliveryAmplitude ∧ 0 < Formation.fixedNoise ∧
      ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) < B.μ.real good ∧
        ∀ ω ∈ good, ∀ w : Formation.Word, ∀ i j : Fin 6, i.val < 2 → j.val < 2 →
          let G := Formation.fixedPath B hB 2 w ω
          (34 / 10000 : ℝ) < (∫ s in (10502 : ℝ)..14000, Formation.errorWriter G i j s) ∧
            (∫ s in (5000 : ℝ)..14000, Formation.bindingWriter G i j s) < -(911 / 1000 : ℝ) := by
  have := B.probability
  obtain ⟨good, hm, hb, hQ⟩ := Formation.joint_original_tube B hB
  refine ⟨Formation.delivery_pos, Formation.fixed_noise_pos, good, hm, ?_, ?_⟩
  · have hc := probReal_add_probReal_compl (μ := B.μ) hm
    linarith only [hc, hb]
  · intro ω hω w i j hi hj
    exact Formation.weak_signed_integrals (hQ ω hω 2 w) i j hi hj

end
end MindFormal.A617PaperConsumers
