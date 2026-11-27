import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Chapters.Ch07Concepts.CoholdingBoxBounds
set_option linter.style.header false

/-! Exact complete-writer comparison banks for CC1. These algebraic
calibrations are deliberately untagged: finite ramp/calendar errors and
actual forward/return acquisition must still be proved. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

def helpDose : ℝ := Real.log (15 / 7) / (24 / 125)
def pairDose : ℝ := Real.log (90 / 43) / (47 / 250)

theorem helpDose_pos : 0 < helpDose := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
theorem pairDose_pos : 0 < pairDose := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem help_decay : Real.exp (-((24 / 125 : ℝ) * helpDose)) = 7 / 15 := by
  rw [show (24 / 125 : ℝ) * helpDose = Real.log (15 / 7) by dsimp [helpDose]; ring]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem pair_decay : Real.exp (-((47 / 250 : ℝ) * pairDose)) = 43 / 90 := by
  rw [show (47 / 250 : ℝ) * pairDose = Real.log (90 / 43) by dsimp [pairDose]; ring]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

def helpActivity : Fin 3 → ℝ := fun _ ↦ 1 / 5

/-- Three equal zero-drive coheld contents acquire every diagonal and
off-diagonal at 1/10 in the complete held-row comparison. The two wholes
receive no world input; positive native preparation is a different result. -/
theorem help_complete_bank (i j : Fin 3) :
    coholdRow 1 (9 / 10) 0 (helpActivity i) helpActivity 0 helpDose j = 1 / 10 := by
  have h := help_decay
  norm_num [coholdRow, helpActivity, Fin.sum_univ_three] at h ⊢
  rw [h]
  norm_num

def pairOne : Fin 4 → ℝ := ![1 / 5, 1 / 5, 0, 0]
def pairTwo : Fin 4 → ℝ := ![0, 0, 1 / 5, 1 / 5]

def pairStep (a : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i ↦ coholdRow 1 (9 / 10) 0 (a i) a (W i) pairDose

def firstPairBank : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 10, 1 / 10, 0, 0], ![1 / 10, 1 / 10, 0, 0], 0, 0]
def harmBank : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 10, 1 / 10, 0, 0], ![1 / 10, 1 / 10, 0, 0],
    ![0, 0, 1 / 10, 1 / 10], ![0, 0, 1 / 10, 1 / 10]]

/-- The first complete affine map starts at the zero bank. Inactive
rows are evaluated by the same II equation, without deleting innovations
from the later actual preparation. -/
theorem firstPair_complete : pairStep pairOne 0 = firstPairBank := by
  have h := pair_decay
  norm_num at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairStep, pairOne, firstPairBank, coholdRow, Fin.sum_univ_four] <;>
    rw [h] <;>
    norm_num

/-- The second map carries the entire first bank. Both new rows,
all old rows and every cross entry follow complete II. Exact cross zero
belongs to this comparison, not to the noisy learned mind. -/
theorem harm_complete_calendar : pairStep pairTwo (pairStep pairOne 0) = harmBank := by
  rw [firstPair_complete]
  have h := pair_decay
  norm_num at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairStep, pairTwo, firstPairBank, harmBank, coholdRow, Fin.sum_univ_four] <;>
    rw [h] <;>
    norm_num

/-- A full state used only to evaluate the native pool. It is not an
installed initial state or an assumed acquired preparation. -/
def bankView {N : ℕ} (W : Fin N → Fin N → ℝ) (x r : Fin N → ℝ) : CoholdingExample.State N
  | .inl ij => W ij.1 ij.2
  | .inr (.inl i) => x i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => r il.1

def blankTarget {N : ℕ} (P : Parameters) (W : Fin N → Fin N → ℝ)
    (x r : Fin N → ℝ) (i : Fin N) : ℝ :=
  normalizedTarget (17 / 1000) (1 / 10)
    (assembledInputs (coefficients N P 1) 0 0 (bankView W x r)) i

theorem blankTarget_eq {N : ℕ} (P : Parameters) (W : Fin N → Fin N → ℝ)
    (x r : Fin N → ℝ) (i : Fin N) :
    blankTarget P W x r i = normalizedTarget (17 / 1000) (1 / 10)
      (fun k ↦ max (∑ j, W k j * x j) 0) i := by
  unfold blankTarget
  congr 1
  funext k
  simp only [formation_inputs, Pi.zero_apply, zero_add, mindRelation, mindActivity, bankView]

/-- CC1's exact help target pair at zero start deficit, evaluated on
the complete learned comparison bank, including its diagonal. -/
theorem help_target_pair (P : Parameters) (r : Fin 3 → ℝ) :
    blankTarget P (fun _ _ ↦ 1 / 10) ![1 / 1000, 1 / 50, 0] r 1 = 0 ∧
    blankTarget P (fun _ _ ↦ 1 / 10) ![3 / 100, 1 / 50, 0] r 1 = 9 / 160 := by
  constructor <;> rw [blankTarget_eq] <;>
    norm_num [normalizedTarget, pool, Fin.sum_univ_three]

/-- CC1's harm direction and the already-aware first whole's margin.
Every term in the pool is retained. -/
theorem harm_target_pair (P : Parameters) (r : Fin 4 → ℝ) :
    blankTarget P harmBank ![1 / 1000, 0, 1 / 50, 1 / 50] r 2 = 37 / 630 ∧
    blankTarget P harmBank ![1 / 20, 0, 1 / 50, 1 / 50] r 2 = 1 / 70 ∧
    blankTarget P harmBank ![1 / 20, 0, 1 / 50, 1 / 50] r 0 = 3 / 70 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [blankTarget_eq] <;>
    norm_num [normalizedTarget, pool, harmBank, Fin.sum_univ_four]

theorem help_harm_awareness_clearance :
    (0 : ℝ) < 1 / 50 ∧ (1 / 50 : ℝ) < 9 / 160 ∧
    (1 / 70 : ℝ) < 1 / 50 ∧ (1 / 50 : ℝ) < 37 / 630 ∧
    (1 / 50 : ℝ) < 3 / 70 := by norm_num

end
end MindFormal.ConceptPreparation
