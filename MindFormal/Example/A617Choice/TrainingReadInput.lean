import MindFormal.Example.A617Choice.TrainingReadBudget
import MindFormal.Example.A617Choice.TrainingInput

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Finset
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def blankReadInput (εR : ℝ) (i : Fin (d + 3)) : ℝ :=
  if i ∈ primarySet d then P.dp * εR else 0

theorem blankReadInput_bounds {εR : ℝ} (hR : 0 ≤ εR) (i : Fin (d + 3)) :
    0 ≤ blankReadInput P εR i ∧ blankReadInput P εR i ≤ P.dp * εR := by
  unfold blankReadInput
  have hh := mul_nonneg P.dp_pos.le hR
  split_ifs
  · exact ⟨hh, le_rfl⟩
  · exact ⟨le_rfl, hh⟩

theorem blankReadInput_primary (εR : ℝ) (k : Fin 2) :
    blankReadInput P εR (primaryPort d k) = P.dp * εR := by
  simp only [blankReadInput, primary_mem, ite_true]

/-- Every causal action history obeys the same continuation-input bounds.
Primary deliveries and their strict-past action returns remain positive. -/
theorem received_read_bounds {εR εA : ℝ} (hR : 0 ≤ εR) (hA : 0 ≤ εA)
    (ub : Fin (d + 3) → ℝ) (hprimary : ∀ k, ub (primaryPort d k) = 0)
    (θ t : ℝ) (h : FiniteActionHistory (Fin (d + 3))) :
    let u := ub + blankReadInput P εR + pulseReturn (primarySet d) εA θ t h
    (∀ i, 0 ≤ u i - ub i ∧ u i - ub i ≤ P.dp * εR + εA) ∧
    ∀ k, 0 ≤ u (primaryPort d k) / P.dp ∧
      u (primaryPort d k) / P.dp ≤ εR + εA / P.dp := by
  intro u
  dsimp only [u, Pi.add_apply]
  have hr := (pulseReturn_bounds (primarySet d) hA θ t h).1
  constructor
  · intro i
    have hb := blankReadInput_bounds P hR i
    have hh := hr i
    constructor <;> linarith
  · intro k
    rw [hprimary, blankReadInput_primary, zero_add]
    refine ⟨div_nonneg (add_nonneg (mul_nonneg P.dp_pos.le hR) (hr _).1) P.dp_pos.le, ?_⟩
    apply (div_le_iff₀ P.dp_pos).mpr
    have he : (εR + εA / P.dp) * P.dp = P.dp * εR + εA := by
      field_simp [P.dp_pos.ne']
    rw [he]
    linarith [(hr (primaryPort d k)).2]

theorem received_drive_bound {Uq extra : ℝ}
    (u ub q : Fin (d + 3) → ℝ) (v : Fin (d + 3) → Values)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ Uq)
    (hinc : ∀ i, 0 ≤ u i - ub i ∧ u i - ub i ≤ extra)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin (d + 3)) :
    |drive P.ε₀ P.L P.εF (u i) (q i) (v i)| ≤
      Uq * (P.ε₀ + P.L) + extra * (P.ε₀ + P.L) + P.εF := by
  have hu : 0 ≤ u i := by linarith [(hub i).1, (hinc i).1]
  have hu' : u i ≤ Uq + extra := by linarith [(hub i).2, (hinc i).2]
  have hb := drive_bounds (ε₀ := P.ε₀) P.L_pos.le P.εF_pos.le hu (hq i) (v i)
  have h0 : 0 ≤ drive P.ε₀ P.L P.εF (u i) (q i) (v i) :=
    (mul_nonneg hu P.ε₀_pos.le).trans hb.1
  rw [abs_of_nonneg h0]
  have hm := mul_le_mul_of_nonneg_right hu' (add_nonneg P.ε₀_pos.le P.L_pos.le)
  nlinarith [hb.2]

end
end MindFormal.A617Choice.TrainingFamily
