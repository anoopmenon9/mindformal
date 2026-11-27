import MindFormal.Example.TaskPreparations.Experiments
import MindFormal.Example.TaskPreparations.OrdinaryBox
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform stream bounds over every history, including returned input.
The two primary deliveries and their discrepancies are charged explicitly. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem returned_enclosure {core : ℕ} (U U₀ : Fin (core + 2) → ℝ)
    (hu : ∀ i, U i ∈ Icc (0 : ℝ) 99) (hd : ∀ i, |U i - U₀ i| ≤ tiny)
    (duration : ℝ) (code : Fin (core + 2) → ℝ)
    (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2)
    (t : ℝ) (h : FiniteActionHistory (Fin (core + 2))) :
    (∀ i, returned core U duration code t h i ∈ Icc (0 : ℝ) 100) ∧
      (∀ i, |returned core U duration code t h i - U₀ i| ≤ 2 * tiny) := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  have hb (i) := bonus_bounds core code hc (pulseMark duration t h) i
  constructor
  · intro i
    unfold returned
    constructor <;> nlinarith [(hu i).1, (hu i).2, (hb i).1, (hb i).2]
  · intro i
    have ha : returned core U duration code t h i - U₀ i =
        (U i - U₀ i) + bonus core code (pulseMark duration t h) i := by unfold returned; ring
    rw [ha]
    have hh := (abs_add_le _ _).trans (add_le_add (hd i)
      (show |bonus core code (pulseMark duration t h) i| ≤ 2 * tiny ^ 2 by
        rw [abs_of_nonneg (hb i).1]; exact (hb i).2))
    nlinarith

theorem returned_delivery {core : ℕ} (U : Fin (core + 2) → ℝ)
    (hu : ∀ b : Fin 2, U (if b = 0 then plus core else minus core) ∈ Icc (0 : ℝ) tiny)
    (duration : ℝ) (code : Fin (core + 2) → ℝ)
    (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2)
    (t : ℝ) (h : FiniteActionHistory (Fin (core + 2))) (b : Fin 2) :
    |returned core U duration code t h (if b = 0 then plus core else minus core) / tiny| ≤ 2 := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  have hb := bonus_bounds core code hc (pulseMark duration t h)
    (if b = 0 then plus core else minus core)
  rw [abs_of_nonneg (by unfold returned; exact div_nonneg (add_nonneg (hu b).1 hb.1) he.le)]
  apply (div_le_iff₀ he).mpr
  unfold returned
  nlinarith [(hu b).2]

theorem checking_baseline {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) (1 / 7)) :
    (∀ i, checkingReceived χ i ∈ Icc (0 : ℝ) 99) ∧
    (∀ i, |checkingReceived χ i - checkingCoreInput χ i| ≤ tiny) ∧
    (∀ b : Fin 2, checkingReceived χ (if b = 0 then plus 6 else minus 6) ∈ Icc (0 : ℝ) tiny) := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [checkingReceived, Set.mem_Icc] <;> constructor <;>
      linarith [hχ.1, hχ.2]
  · intro i
    fin_cases i <;> norm_num [checkingReceived, checkingCoreInput, abs_div, abs_of_nonneg he.le] <;>
      linarith
  · intro b; fin_cases b <;> norm_num [checkingReceived, plus, minus, Set.mem_Icc] <;>
      (try constructor) <;> linarith

theorem design_baseline {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) (1 / 10))
    (hg : g ∈ Icc (0 : ℝ) (1 / 10)) :
    (∀ i, designReceived f g i ∈ Icc (0 : ℝ) 99) ∧
    (∀ i, |designReceived f g i - designCoreInput f g i| ≤ tiny) ∧
    (∀ b : Fin 2, designReceived f g (if b = 0 then plus 8 else minus 8) ∈ Icc (0 : ℝ) tiny) := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [designReceived, Set.mem_Icc] <;> constructor <;>
      linarith [hf.1, hf.2, hg.1, hg.2]
  · intro i
    fin_cases i <;> norm_num [designReceived, designCoreInput, abs_div, abs_of_nonneg he.le] <;>
      linarith
  · intro b; fin_cases b <;> norm_num [designReceived, plus, minus, Set.mem_Icc] <;>
      (try constructor) <;> linarith

theorem detection_baseline {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) (11 / 100)) :
    (∀ i, detectionInput μ i ∈ Icc (0 : ℝ) 99) ∧
    (∀ i, |detectionInput μ i - detectionCoreInput μ i| ≤ tiny) ∧
    (∀ b : Fin 2, detectionInput μ (if b = 0 then plus 4 else minus 4) ∈ Icc (0 : ℝ) tiny) := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [detectionInput, Set.mem_Icc] <;> constructor <;>
      linarith [hμ.1, hμ.2]
  · intro i
    fin_cases i <;> norm_num [detectionInput, detectionCoreInput, abs_div, abs_of_nonneg he.le] <;>
      linarith
  · intro b; fin_cases b <;> norm_num [detectionInput, plus, minus, Set.mem_Icc] <;>
      (try constructor) <;> linarith

theorem learner_baseline :
    (∀ i, learnerReceived i ∈ Icc (0 : ℝ) 99) ∧
    (∀ i, |learnerReceived i - learnerCoreInput i| ≤ tiny) ∧
    (∀ b : Fin 2, learnerReceived (if b = 0 then plus 3 else minus 3) ∈ Icc (0 : ℝ) tiny) := by
  have he := tiny_pos
  have ht := tiny_lt_hundredth
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [learnerReceived, Set.mem_Icc] <;> constructor <;> linarith
  · intro i
    fin_cases i <;> norm_num [learnerReceived, learnerCoreInput, abs_div, abs_of_nonneg he.le] <;>
      linarith
  · intro b; fin_cases b <;> norm_num [learnerReceived, plus, minus, Set.mem_Icc] <;>
      (try constructor) <;> linarith

end
end MindFormal.TaskPreparations
