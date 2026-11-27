import MindFormal.Tools.SecurityGrid.Enumeration
set_option linter.style.header false

namespace MindFormal.Security
noncomputable section
open scoped BigOperators

/-- The source's exact SD30 table, with the columns indexed jointly. -/
def quarterTable : Fin 2 → Fin 2 → ℝ := ![![3,0],![0,1]]
def rowMixture (p : ℝ) : Fin 2 → ℝ := ![p,1-p]

theorem row_probability {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    FiniteDecision.Probability (rowMixture p) := by
  constructor
  · intro i
    fin_cases i <;> simp [rowMixture] <;> linarith [hp.1,hp.2]
  · simp [rowMixture,Fin.sum_univ_two]

theorem quarter_worst (p : ℝ) : worst quarterTable (rowMixture p) = min (3*p) (1-p) := by
  apply le_antisymm
  · apply le_min
    · simpa [column,quarterTable,rowMixture,Fin.sum_univ_two,mul_comm] using
        worst_le quarterTable (rowMixture p) 0
    · simpa [column,quarterTable,rowMixture,Fin.sum_univ_two] using
        worst_le quarterTable (rowMixture p) 1
  · apply (le_worst_iff _ _ _).mpr
    intro b
    fin_cases b <;> simp [column,quarterTable,rowMixture,Fin.sum_univ_two,mul_comm]

theorem quarter_upper (p : ℝ) : min (3*p) (1-p) ≤ (3/4 : ℝ) := by
  by_cases hp : p ≤ 1/4
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem quarter_unique (p : ℝ) :
    worst quarterTable (rowMixture p) = (3/4 : ℝ) ↔ p = 1/4 := by
  rw [quarter_worst]
  constructor
  · intro h
    have h1 := min_le_left (3*p) (1-p)
    have h2 := min_le_right (3*p) (1-p)
    rw [h] at h1 h2
    linarith
  · rintro rfl
    norm_num

theorem quarter_value : value quarterTable = (3/4 : ℝ) := by
  have hprob := optimizer_probability quarterTable
  have he : optimizer quarterTable = rowMixture (optimizer quarterTable 0) := by
    funext i
    have hs := hprob.2
    simp only [Fin.sum_univ_two] at hs
    fin_cases i
    · simp [rowMixture]
    · simp [rowMixture]
      linarith
  have hup : value quarterTable ≤ (3/4 : ℝ) := by
    unfold value
    rw [he,quarter_worst]
    exact quarter_upper _
  have hlo := worst_le_value quarterTable (rowMixture (1/4)) (row_probability (by norm_num))
  have hq := (quarter_unique (1/4)).mpr rfl
  rw [hq] at hlo
  exact le_antisymm hup hlo

/-- The unique SD30 security mixture is the quarter/three-quarter row
mixture. The assertion quantifies over every valid row distribution. -/
theorem quarter_solution : value quarterTable = (3/4 : ℝ) ∧
    ∀ p, FiniteDecision.Probability p →
      (worst quarterTable p = value quarterTable ↔ p = rowMixture (1/4)) := by
  refine ⟨quarter_value,?_⟩
  intro p hp
  have he : p = rowMixture (p 0) := by
    funext i
    have hs := hp.2
    simp only [Fin.sum_univ_two] at hs
    fin_cases i
    · simp [rowMixture]
    · simp [rowMixture]
      linarith
  rw [he,quarter_value,quarter_unique]
  constructor
  · exact fun h ↦ congrArg rowMixture h
  · intro h
    exact congrFun h 0

/-- The printed always-first-column comparison: the pure first row has
payment 3, strictly above the security payment 3/4. Thus the largest
payment against a particular opponent is not promised by security. -/
theorem security_sacrifices_upside :
    worst quarterTable (rowMixture (1/4)) = value quarterTable ∧
    payment quarterTable (rowMixture (1/4)) (rowMixture 1) = (3/4 : ℝ) ∧
    payment quarterTable (rowMixture 1) (rowMixture 1) = (3 : ℝ) ∧
    payment quarterTable (rowMixture (1/4)) (rowMixture 1) <
      payment quarterTable (rowMixture 1) (rowMixture 1) := by
  rw [quarter_value,quarter_worst]
  norm_num [payment,column,quarterTable,rowMixture,Fin.sum_univ_two]

end
end MindFormal.Security
