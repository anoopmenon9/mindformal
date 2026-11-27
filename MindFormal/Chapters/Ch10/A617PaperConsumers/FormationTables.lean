import MindFormal.Chapters.Ch10.A617PaperConsumers.LearningTables
import MindFormal.Example.A617PaperConsumers.FormationWordTables

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Formation

def listWord (l : List (Fin 2)) : Word :=
  if h : l.length < 4 then ⟨⟨l.length, h⟩, l.get⟩ else ⟨0, fun i ↦ Fin.elim0 i⟩

theorem listWord_length (l : List (Fin 2)) (h : l.length < 4) :
    (listWord l).1.val = l.length := by simp only [listWord, dite_eq_left h]

theorem listWord_list (l : List (Fin 2)) (h : l.length < 4) : wordList (listWord l) = l := by
  rw [show listWord l = ⟨⟨l.length, h⟩, l.get⟩ by simp only [listWord, dite_eq_left h]]
  exact List.ofFn_get l

theorem battery_length (l : List (Fin 2)) (h : l ∈ binaryBattery 3) : l.length < 4 := by
  have hall : ∀ l ∈ binaryBattery 3, l.length < 4 := by decide_cbv
  exact hall l h

theorem listWord_verdict (stage : Fin 3) (l : List (Fin 2)) (h : l.length < 4) (i : Fin 2) :
    wordVerdict stage (listWord l) i = learningTable stage l i := by
  have hlen := listWord_length l h
  have he := listWord_list l h
  by_cases hz : l.length = 0
  · have hl : l = [] := List.eq_nil_of_length_eq_zero hz
    subst l
    simp [wordVerdict, listWord, learningTable]
  · have hn : (listWord l).1.val ≠ 0 := by rw [hlen]; exact hz
    have hlne : l ≠ [] := fun hh ↦ hz (by rw [hh]; rfl)
    have hlast := wordList_last (listWord l) hn
    rw [he] at hlast
    by_cases hs : stage = 1
    · simp [wordVerdict, hn, learningTable, hs, hlne]
    · simp only [wordVerdict, dite_eq_right hn, ite_eq_right hs, learningTable,
        hlast, Option.some_beq_some]
      by_cases hi : (listWord l).2 ⟨(listWord l).1.val - 1, Nat.sub_one_lt hn⟩ = i
      · simp [hi]
      · simp [hi, beq_eq_false_iff_ne.mpr hi]

abbrev listExperiment {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (l : List (Fin 2)) := fixedExperiment B hB stage (listWord l)

def listRead (_stage : Fin 3) (l : List (Fin 2)) : ℝ := readTime (listWord l)

/-- The same original 54-row event certifies the entire forty-five-history
battery. The strict read margins and every provisional box have been derived. -/
theorem native_joint_tables {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) < B.μ.real good ∧
      ∀ ω ∈ good, ∀ stage l, l ∈ binaryBattery 3 → ∀ i,
        (1 / 20 ≤ ((listExperiment B hB stage l).supportHistory ω).x (listRead stage l)
          (letter i) ↔ learningTable stage l i = true) := by
  have := B.probability
  obtain ⟨good, hm, hb, hQ⟩ := joint_original_tube B hB
  refine ⟨good, hm, ?_, ?_⟩
  · have hc := probReal_add_probReal_compl (μ := B.μ) hm
    linarith only [hc, hb]
  · intro ω hω stage l hl i
    have hh := actual_word_table (hQ ω hω stage (listWord l)) i
    rw [listWord_verdict stage l (battery_length l hl) i] at hh
    exact hh

end Formation

/-- 06.26.5. P: the declared six-content family, unchanged three-stage
calendar, all fifteen words, full II/III, moving gain, native IV/V, original
positive independent row innovations and strict-past C returns. H: any
completed original Brownian ground. C: the single fixed positive delivery
and noise choice certifies all forty-five native histories and their full
tables jointly above .99. The per-history original-noise bill is .0001,
strictly below 1/4500; the union uses no independence of histories. -/
@[clause "06.26" 5]
theorem result_06_26_5_L622 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Formation.Coord) (hB : CompletedEquationGround B) :
    0 < Formation.deliveryAmplitude ∧ 0 < Formation.fixedNoise ∧
      Formation.historyError < 1 / 4500 ∧ Fintype.card (Fin 3 × Formation.Word) = 45 ∧
      ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) < B.μ.real good ∧
        ∀ ω ∈ good, ∀ stage l, l ∈ binaryBattery 3 → ∀ i,
          (1 / 20 ≤ ((Formation.listExperiment B hB stage l).supportHistory ω).x
            (Formation.listRead stage l) (Formation.letter i) ↔
              learningTable stage l i = true) :=
  ⟨Formation.delivery_pos, Formation.fixed_noise_pos, by norm_num [Formation.historyError],
    Formation.history_count, Formation.native_joint_tables B hB⟩

/-- 06.26.3. P/H: the same fixed native three-stage forty-five-history
family on a completed original Brownian ground. C: its actual marginal
majority profiles are 0101,1111,0101 in weakening/contraction/exchange/cut
order. The majority bits follow from the proved common event, not an
assumed symbolic table. -/
@[clause "06.26" 3]
theorem result_06_26_3_L622 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Formation.Coord) (hB : CompletedEquationGround B) :
    binaryProfile (learningMajority (Formation.listExperiment B hB) Formation.listRead
      (1 / 20) Formation.letter 0) = 5 ∧
    binaryProfile (learningMajority (Formation.listExperiment B hB) Formation.listRead
      (1 / 20) Formation.letter 1) = 15 ∧
    binaryProfile (learningMajority (Formation.listExperiment B hB) Formation.listRead
      (1 / 20) Formation.letter 2) = 5 := by
  have := B.probability
  obtain ⟨good, hm, hp, ht⟩ := Formation.native_joint_tables B hB
  exact (result_06_26_6_L622 (Formation.listExperiment B hB) Formation.listRead (1 / 20)
    Formation.letter B.μ (fun _ _ ↦ rfl) good hm hp ht).2

/-- 06.26.1. P/H: the fixed word test and full native family used in .3.
C: strong pairing acquires weakening and exchange; the same prolonged
weak pairing removes both. Both contraction and cut remain present, as
witnessed by the exact before/retained/rehearsed majority masks. The mind,
positive parameters, letter strengths, thresholds and read remain fixed. -/
@[clause "06.26" 1]
theorem result_06_26_1_L622 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Formation.Coord) (hB : CompletedEquationGround B) :
    let profiles := fun stage ↦ binaryProfile
      (learningMajority (Formation.listExperiment B hB) Formation.listRead (1 / 20)
        Formation.letter stage)
    profiles 0 = 5 ∧ profiles 1 = 15 ∧ profiles 2 = 5 ∧
      (profiles 0).testBit 3 = false ∧ (profiles 1).testBit 3 = true ∧
      (profiles 2).testBit 3 = false ∧ (profiles 0).testBit 1 = false ∧
      (profiles 1).testBit 1 = true ∧ (profiles 2).testBit 1 = false := by
  dsimp only
  obtain ⟨h0, h1, h2⟩ := result_06_26_3_L622 B hB
  exact ⟨h0, h1, h2, by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide,
    by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩

end
end MindFormal.A617PaperConsumers
