import MindFormal.Example.AstraCarried.ActivityODE

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {M L : ℕ}

/-- Two ideal comparison groups, with all self links included. Finite
block acquisition approximates these banks; this is not an entering-bank
parameter of the native experiment. -/
def twoGroupBank (w v : ℝ) : RelationBank (M+L) := fun ij ↦
  Fin.addCases (fun _ ↦ Fin.addCases (fun _ ↦ w) (fun _ ↦ 0) ij.2)
    (fun _ ↦ Fin.addCases (fun _ ↦ 0) (fun _ ↦ v) ij.2) ij.1

def groupActivity (x : Fin M → ℝ) : Fin (M+L) → ℝ := Fin.addCases x (fun _ ↦ 0)

theorem groupActivity_nonnegative {x : Fin M → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ i : Fin (M+L), 0 ≤ groupActivity x i := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [groupActivity] using hx j
  · simp [groupActivity]

theorem groupActivity_continuous {x : ℝ → Fin M → ℝ} (hx : ContinuousOn x (Ici 0)) :
    ContinuousOn (fun t ↦ (groupActivity (L := L) (x t))) (Ici 0) := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [groupActivity, Function.comp_def] using (continuous_apply j).comp_continuousOn hx
  · simpa [groupActivity] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))

theorem group_raw_left (w v : ℝ) (x : Fin M → ℝ) (i : Fin M) :
    (∑ k : Fin (M+L), twoGroupBank w v (Fin.castAdd L i,k) * groupActivity x k) =
      w * ∑ k, x k := by
  rw [Fin.sum_univ_add]
  simp [twoGroupBank, groupActivity, Finset.mul_sum]

theorem group_raw_right (w v : ℝ) (x : Fin M → ℝ) (i : Fin L) :
    (∑ k : Fin (M+L), twoGroupBank w v (Fin.natAdd M i,k) * groupActivity x k) = 0 := by
  rw [Fin.sum_univ_add]
  simp [twoGroupBank, groupActivity]

/-- The full normalized pool of an active group and an inactive group.
Every receiver, including the inactive group and all diagonal links,
is accounted for in the reduction. -/
theorem group_target (w v : ℝ) (hw : 0 ≤ w) (x : Fin M → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (fun i ↦ heldTarget (twoGroupBank (M := M) (L := L) w v) 0
      (groupActivity x) i) =
      groupActivity (fun _ ↦ max (w * (∑ k, x k) /
        (17/1000 + M * (w * ∑ k, x k)) - 1/10) 0) := by
  have hn : 0 ≤ w * ∑ k, x k := mul_nonneg hw (Finset.sum_nonneg fun k _ ↦ hx k)
  have hpool : pool (17/1000)
      (fun j : Fin (M+L) ↦ max ((0 : Fin (M+L) → ℝ) j +
        ∑ k, twoGroupBank w v (j,k) * groupActivity x k) 0) =
      17/1000 + M * (w * ∑ k, x k) := by
    unfold pool
    rw [Fin.sum_univ_add]
    simp [group_raw_left, group_raw_right, max_eq_left hn]
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · unfold heldTarget normalizedTarget
    rw [hpool]
    simp only [Pi.zero_apply, zero_add]
    rw [group_raw_left, max_eq_left hn]
    simp [groupActivity]
  · unfold heldTarget normalizedTarget
    rw [hpool]
    simp only [Pi.zero_apply, zero_add]
    rw [group_raw_right]
    norm_num [groupActivity]

def rightActivity (x : Fin L → ℝ) : Fin (M+L) → ℝ := Fin.addCases (fun _ ↦ 0) x

theorem rightActivity_nonnegative {x : Fin L → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ i : Fin (M+L), 0 ≤ rightActivity x i := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [rightActivity]
  · simpa [rightActivity] using hx j

theorem rightActivity_continuous {x : ℝ → Fin L → ℝ} (hx : ContinuousOn x (Ici 0)) :
    ContinuousOn (fun t ↦ (rightActivity (M := M) (x t))) (Ici 0) := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [rightActivity] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
  · simpa [rightActivity, Function.comp_def] using (continuous_apply j).comp_continuousOn hx

theorem right_raw_left (w v : ℝ) (x : Fin L → ℝ) (i : Fin M) :
    (∑ k : Fin (M+L), twoGroupBank w v (Fin.castAdd L i,k) * rightActivity x k) = 0 := by
  rw [Fin.sum_univ_add]
  simp [twoGroupBank, rightActivity]

theorem right_raw_right (w v : ℝ) (x : Fin L → ℝ) (i : Fin L) :
    (∑ k : Fin (M+L), twoGroupBank w v (Fin.natAdd M i,k) * rightActivity x k) =
      v * ∑ k, x k := by
  rw [Fin.sum_univ_add]
  simp [twoGroupBank, rightActivity, Finset.mul_sum]

/-- The full normalized pool of an active group and an inactive group.
Every receiver, including the inactive group and all diagonal links,
is accounted for in the reduction. -/
theorem right_target (w v : ℝ) (hv : 0 ≤ v) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (fun i ↦ heldTarget (twoGroupBank (M := M) (L := L) w v) 0
      (rightActivity x) i) =
      rightActivity (fun _ ↦ max (v * (∑ k, x k) /
        (17/1000 + L * (v * ∑ k, x k)) - 1/10) 0) := by
  have hn : 0 ≤ v * ∑ k, x k := mul_nonneg hv (Finset.sum_nonneg fun k _ ↦ hx k)
  have hpool : pool (17/1000)
      (fun j : Fin (M+L) ↦ max ((0 : Fin (M+L) → ℝ) j +
        ∑ k, twoGroupBank w v (j,k) * rightActivity x k) 0) =
      17/1000 + L * (v * ∑ k, x k) := by
    unfold pool
    rw [Fin.sum_univ_add]
    simp [right_raw_left, right_raw_right, max_eq_left hn]
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · unfold heldTarget normalizedTarget
    rw [hpool]
    simp only [Pi.zero_apply, zero_add]
    rw [right_raw_left]
    norm_num [rightActivity]
  · unfold heldTarget normalizedTarget
    rw [hpool]
    simp only [Pi.zero_apply, zero_add]
    rw [right_raw_right, max_eq_left hn]
    simp [rightActivity]

end
end MindFormal.AstraCarried
