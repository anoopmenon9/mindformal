import MindFormal.Example.A699Shared.AcquiredPoolBattery
import MindFormal.Example.A699Shared.FourPortPrograms
import MindFormal.Example.A699Shared.FourPortIntermediate
import MindFormal.Example.A699Shared.FourPortFiniteLoss
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal

def programs (t : ℝ) (ht : 0 ≤ t) : Fin 4 → BlockProgram 10 :=
  ![coarseProgram coarseDose coarseDose_pos.le, fineProgram,
    carriedProgram 3 (by norm_num), carriedProgram t ht]

def banks (P : Parameters) (t : ℝ) : Fin 4 → RelationBank 10 :=
  ![coarseBank, fineBank, coarseAfterFine P 3, coarseAfterFine P t]

def goodLabels (k j : Fin 4) : Finset (Fin 10) :=
  ![{parent j}, {fine j}, {fine j, parent j}, {parent j}] k

def badLabels (k j : Fin 4) : Finset (Fin 10) := labels \ goodLabels k j

theorem program_banks (P : Parameters) (t : ℝ) (ht : 0 ≤ t) (k : Fin 4) :
    blockBank (P.withGain 1 (by norm_num)) (programs t ht k).level
      (programs t ht k).duration 0 (programs t ht k).length = banks P t k := by
  fin_cases k
  · exact coarse_calibrated_bank P
  · exact fine_program_bank P
  · exact carried_program_bank P 3 (by norm_num)
  · exact carried_program_bank P t ht

theorem goodLabels_mem (k j : Fin 4) (i : Fin 10) (hi : i ∈ goodLabels k j) :
    i ∈ labels := by
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    norm_num [goodLabels, parent, fine, labels] at *

theorem labels_unfed (j : Fin 4) (i : Fin 10) (hi : i ∈ labels) : i ≠ feature j := by
  fin_cases j <;> fin_cases i <;> norm_num [feature, labels] at *

/-- Every good and wrong label is checked against the same full pool.
The finite long-dose condition is derived separately by the full matrix
limit; neither a preinstalled bank nor a target hold is an input. -/
theorem battery_margins (P : Parameters) {t : ℝ}
    (hlong : ∀ j : Fin 4,
      0 < heldSurplus (coarseAfterFine P t) (readInput j) (cue j) (parent j) ∧
      ∀ i ∈ labels, i ≠ parent j →
        heldSurplus (coarseAfterFine P t) (readInput j) (cue j) i < 0) :
    (∀ k j i, i ∈ goodLabels k j →
      0 < heldTarget (banks P t k) (readInput j) (cue j) i) ∧
    (∀ k j i, i ∈ badLabels k j →
      heldSurplus (banks P t k) (readInput j) (cue j) i < 0) := by
  constructor
  · intro k j i hi
    apply lt_max_of_lt_left
    fin_cases k
    · have he : i = parent j := by simpa [goodLabels] using hi
      subst i
      change 0 < heldSurplus coarseBank (readInput j) (cue j) (parent j)
      rw [(calibrated_pool_margins j).2.1]
      norm_num
    · have he : i = fine j := by simpa [goodLabels] using hi
      subst i
      change 0 < heldSurplus fineBank (readInput j) (cue j) (fine j)
      rw [(calibrated_pool_margins j).1]
      norm_num
    · have he : i = fine j ∨ i = parent j := by simpa [goodLabels] using hi
      rcases he with rfl | rfl
      · exact (intermediate_pool_margins P j).1
      · exact (intermediate_pool_margins P j).2.1
    · have he : i = parent j := by simpa [goodLabels] using hi
      subst i
      exact (hlong j).1
  · intro k j i hi
    obtain ⟨hilabel,hn⟩ := Finset.mem_sdiff.mp hi
    fin_cases k
    · have hn' : i ≠ parent j := by simpa [goodLabels] using hn
      change heldSurplus coarseBank (readInput j) (cue j) i < 0
      rw [(calibrated_pool_margins j).2.2.2 i hilabel hn']
      norm_num
    · have hn' : i ≠ fine j := by simpa [goodLabels] using hn
      change heldSurplus fineBank (readInput j) (cue j) i < 0
      rw [(calibrated_pool_margins j).2.2.1 i hilabel hn']
      norm_num
    · have hn' : i ≠ fine j ∧ i ≠ parent j := by simpa [goodLabels] using hn
      change heldSurplus (coarseAfterFine P 3) (readInput j) (cue j) i < 0
      rw [(intermediate_pool_margins P j).2.2 i hilabel hn'.1 hn'.2]
      norm_num
    · have hn' : i ≠ parent j := by simpa [goodLabels] using hn
      exact (hlong j).2 i hilabel hn'

/-- The four finite histories and four physical integer probes have one
common native battery: coarse L/L/R/R, four distinct fine wholes, both
levels at dose three, and coarse winners with every fine whole missing
after a longer finite dose. Training starts from the zero bank and all
views share each history's acquired trace and entrance. Both writers,
values and D4 continue, with positive gain and every innovation positive.
The pulse begins the first-arrival aperture, so wrong early arrivals are
excluded by the same certificate. The triangular map identifies these
integer calendars through `probe_integer`. -/
theorem four_port_native {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameters) (hrate : P.rate = 1) :
    ∃ (t : ℝ) (ht : 3 < t) (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧
      ∃ (U : ℝ) (hU : 0 < U), ∀ ε : ℝ, 0 < ε → ε < 1 →
        JointPricedNativeBattery (Ω := Ω) (withAwareness P α hα.le)
          (programs t (by linarith))
          (fun j ↦ Calendar.pulseThen (cueActivity {feature j} U) (readInput j)
            (cueActivity_nonnegative _ hU.le) (cueActivity_nonnegative _ (by norm_num))
            (singleLaunch P))
          (fun k j ↦ poolReadSpec (goodLabels k j) (badLabels k j) (singleLaunch P) H)
          (singleLaunch P+H) α ε := by
  obtain ⟨t,ht,hlong⟩ := finite_coarse_loss P
  refine ⟨t,ht,?_⟩
  obtain ⟨hg,hb⟩ := battery_margins P hlong
  apply acquired_pool_battery P hrate (programs t (by linarith)) readInput
    (fun j ↦ cueActivity_nonnegative _ (by norm_num)) feature goodLabels badLabels
  · intro k j i hi
    rw [program_banks]
    exact hg k j i hi
  · intro k j i hi
    rw [program_banks]
    exact hb k j i hi
  · intro k j i hi
    apply labels_unfed j i
    rcases Finset.mem_union.mp hi with hi | hi
    · exact goodLabels_mem k j i hi
    · exact (Finset.mem_sdiff.mp hi).1

end
end MindFormal.A699Shared.FourPort
