import MindFormal.Chapters.Ch10.A617PaperConsumers.FormationTables
import MindFormal.Chapters.Ch10.A617PaperConsumers.FormationWriters
import MindFormal.Example.A617PaperConsumers.FormationContinuing

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped NNReal

namespace Formation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Native delivery, both full III writers, actual gain movement, native
focus/action events and strict-past returned C input on one continuing run. -/
structure Continuing (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) (ω : Ω) : Prop where
  world : ∀ t ∈ Icc (0 : ℝ) horizon,
    (fixedPath B hB stage w ω).input t = received deliveryAmplitude (1 / 10000) stage w
      (t, actionPast t (nativeActionHistory ((fixedPath B hB stage w ω).native horizon false)))
  delivered : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ b : Fin 2,
    (fixedPath B hB stage w ω).input t (port b) =
      if t ≤ 1 / 10000 then deliveryAmplitude else 2 * deliveryAmplitude
  gain_moves : ∃ t ∈ Ioc (1 / 10000 : ℝ) horizon,
    (fixedPath B hB stage w ω).gain (1 / 10000) < (fixedPath B hB stage w ω).gain t
  completeIII : ∀ t i b,
    let P := fixedPath B hB stage w ω
    assembledDrift P.data (P.input t) (P.pulse t) (P.state t) (valueRow (i, b, ())) =
      P.r t i () * (if b = 0 then (1 / 10 ^ 6 : ℝ) else 2 / 10 ^ 6) *
        assembledResidual P.data (P.input t) (P.state t) () b
  learned : stage ≠ 0 ∨ w.1.val ≠ 0 → HasLearnedValues (fixedPath B hB stage w ω) (readTime w)
  native_words : ∀ j : Fin w.1.val, ∀ c,
    HasNativeEvent (fixedPath B hB stage w ω) c
      (aperture j.val + 1 / 20) (aperture j.val + 1 / 4)
  returned_input : ∀ j : Fin w.1.val,
    ∃ k s i t, s ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 1 / 4) ∧
      (((fixedPath B hB stage w ω).native horizon false).search k).event = some (s, i) ∧
      t ∈ Ioo s (aperture j.val + 3 / 10) ∧ s ∈ Ioo (t - 1 / 20) t ∧
      (fixedPath B hB stage w ω).input t 2 = deliveryAmplitude
  returned_writer : ∀ j : Fin w.1.val,
    ∃ t ∈ Ioo (aperture j.val + 1 / 20) (aperture j.val + 3 / 10),
      let P := fixedPath B hB stage w ω
      P.input t 2 = deliveryAmplitude ∧ noReturnWriter P (letter (w.2 j)) t <
        assembledDrift P.data (P.input t) (P.pulse t) (P.state t) (.inl (2, letter (w.2 j)))
  native_strong : stage ≠ 0 → ∀ c,
    HasNativeEvent (fixedPath B hB stage w ω) c 2002 2003 ∧
      HasNativeEvent (fixedPath B hB stage w ω) c 3002 3003
  native_weak : stage = 2 → ∀ c,
    HasNativeEvent (fixedPath B hB stage w ω) c (5000 + 1 / 5) (5000 + 2 / 5) ∧
      HasNativeEvent (fixedPath B hB stage w ω) c (5000 + 3 / 5) (5000 + 4 / 5)

theorem native_continues {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω) : Continuing B hB stage w ω := by
  refine ⟨Q.input, Q.primary, Q.gain_moves, ?_, actual_learned_values Q,
    aperture_native_events Q, aperture_return Q, aperture_return_changes_writer Q,
    strong_native_events Q, ?_⟩
  · exact value_writer_formula
  · intro hs c
    subst stage
    exact weak_native_events Q c

end Formation

/-- 06.26.2. P: the same fixed three-stage, six-content, forty-five-history
family of .1/.3/.5, including both primary kinds and their unequal III rates.
H: any completed original Brownian ground. C: on a common event above .99,
delivery continues, each actual gain changes, both complete value writers
remain and learn positively whenever a stage has presented letters, actual
IV/V events occur in every nonempty aperture and repeatedly during both
training intervals, and each native word act returns C input before the
read and strictly changes the complete receiving writer. The world uses
only the strict-past native action record, with no verdict oracle. Empty
negative controls may remain quiet. No native winner is a hypothesis. -/
@[clause "06.26" 2]
theorem result_06_26_2_L622 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Formation.Coord) (hB : CompletedEquationGround B) :
    0 < Formation.deliveryAmplitude ∧ 0 < Formation.fixedNoise ∧
      (1 / 10 ^ 6 : ℝ) ≠ 2 / 10 ^ 6 ∧
      ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) < B.μ.real good ∧
        ∀ ω ∈ good, ∀ stage w, Formation.Continuing B hB stage w ω := by
  have := B.probability
  obtain ⟨good, hm, hb, hQ⟩ := Formation.joint_original_tube B hB
  refine ⟨Formation.delivery_pos, Formation.fixed_noise_pos, by norm_num, good, hm, ?_, ?_⟩
  · have hc := probReal_add_probReal_compl (μ := B.μ) hm
    linarith only [hc, hb]
  · intro ω hω stage w
    exact Formation.native_continues (hQ ω hω stage w)

end
end MindFormal.A617PaperConsumers
