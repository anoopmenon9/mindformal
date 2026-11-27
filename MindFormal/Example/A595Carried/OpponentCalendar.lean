import MindFormal.Example.A595Carried.OpponentChoice

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionScale
attribute [local instance] Classical.decEq Classical.propDecidable

def opponentInput (R t : ℝ) : Fin 3 → ℝ :=
  if t∈Icc (0 : ℝ) 1 then ![1,1,0]
  else if t∈Ioo (1 + 4 * R) (2 + 4 * R) then ![0,0,1]
  else if t∈Icc (2 + 4 * R) (3 + 4 * R) then ![1,0,0]
  else 0

def opponentDisplay (R : ℝ) : Display 3 where
  input := opponentInput R
  measurable := (measurable_const.ite measurableSet_Icc
    (measurable_const.ite measurableSet_Ioo (measurable_const.ite measurableSet_Icc measurable_const)))
  bounds := by
    intro t i
    unfold opponentInput
    split_ifs <;> fin_cases i <;> norm_num

theorem opponent_training (R : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (opponentDisplay R).input t=![1,1,0] := by simp [opponentDisplay,opponentInput,ht]

theorem opponent_blank {R t : ℝ} (_hR : 0 < R) (ht : t ∈ Ioc 1 (1 + 4 * R)) :
    (opponentDisplay R).input t=0 := by
  have h1 : t∉Icc (0 : ℝ) 1 := by intro h; linarith [h.2,ht.1]
  have h2 : t∉Ioo (1 + 4 * R) (2 + 4 * R) := by intro h; linarith [h.1,ht.2]
  have h3 : t∉Icc (2 + 4 * R) (3 + 4 * R) := by intro h; linarith [h.1,ht.2]
  simp [opponentDisplay,opponentInput,h1,h2,h3]

theorem opponent_unfed_before {R t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 + 4 * R)) :
    (opponentDisplay R).input t 2=0 := by
  have hp : t∉Ioo (1 + 4 * R) (2 + 4 * R) := by intro h; linarith [h.1,ht.2]
  simp only [opponentDisplay,opponentInput]
  split_ifs <;> simp_all

theorem opponent_prime_input {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (1 + 4 * R) (2 + 4 * R)) :
    (opponentDisplay R).input t=![0,0,1] := by
  have h1 : t∉Icc (0 : ℝ) 1 := by intro h; linarith [h.2,ht.1]
  simp [opponentDisplay,opponentInput,h1,ht]

theorem opponent_cue_input {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (2 + 4 * R) (3 + 4 * R)) :
    (opponentDisplay R).input t=![1,0,0] := by
  have h1 : t∉Icc (0 : ℝ) 1 := by intro h; linarith [h.2,ht.1]
  have h2 : t∉Ioo (1 + 4 * R) (2 + 4 * R) := by intro h; linarith [h.2,ht.1]
  simp [opponentDisplay,opponentInput,h1,h2,ht]

end
end MindFormal.A595Carried.Omission
