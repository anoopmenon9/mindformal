import MindFormal.Example.A617Choice.TrainingInput
import MindFormal.Tools.A617Judgment.SupportDriveDistance

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Finset A617Judgment.SupportLearning
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def trainingExtra (D εA : ℝ) : ℝ :=
  2 * P.dp * D * (P.ε₀ + P.L) + (P.ε₀ + P.L) * εA + P.εF

def trainingDriveMax (U D εA : ℝ) : ℝ :=
  (U + P.dp * D + εA) * (P.ε₀ + P.L) + P.εF

/-- The source's slow Lipschitz constant uses U, while primary and
returned input are paid as bounded forcing. This avoids multiplying
the state error by an uncharged input coefficient. -/
theorem training_drive_bounds {U D εA e : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hA : 0 ≤ εA) (he : 0 ≤ e) (a : Fin d)
    (u q : Fin (d + 3) → ℝ) (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hua : u (a.castAdd 3) = U)
    (hur : ∀ i, i ≠ a.castAdd 3 → u i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0))
    (v : Fin (d + 3) → Values) (vb : Fin (d + 3) → ℝ)
    (hvb : ∀ i, 0 ≤ vb i ∧ vb i ≤ P.L)
    (hvd : ∀ i, |v i 0 () - vb i| ≤ e) :
    let ub := fun i ↦ if i = a.castAdd 3 then U * (P.ε₀ + vb i) else 0
    (∀ i, |drive P.ε₀ P.L P.εF (u i) (q i) (v i) - ub i| ≤ U * e + trainingExtra P D εA) ∧
      (∀ i, |ub i| ≤ U * (P.ε₀ + P.L)) ∧
      ∀ i, |drive P.ε₀ P.L P.εF (u i) (q i) (v i)| ≤ trainingDriveMax P U D εA := by
  have he0 := P.ε₀_pos.le
  have hL := P.L_pos.le
  have hF := P.εF_pos.le
  have hdpD : 0 ≤ P.dp * D := mul_nonneg P.dp_pos.le hD
  have hr (i : Fin (d + 3)) (hi : i ≠ a.castAdd 3) : u i ≤ εA + P.dp * D := by
    have hh := hur i hi
    split_ifs at hh <;> linarith
  have hmax (i : Fin (d + 3)) : u i ≤ U + P.dp * D + εA := by
    by_cases hi : i = a.castAdd 3
    · simpa only [hi, hua] using (by linarith : U ≤ U + P.dp * D + εA)
    · linarith [hr i hi]
  have hdrive (i) := drive_bounds (ε₀ := P.ε₀) hL hF (hu i) (hq i) (v i)
  have hdrive0 (i) : 0 ≤ drive P.ε₀ P.L P.εF (u i) (q i) (v i) :=
    (mul_nonneg (hu i) he0).trans (hdrive i).1
  dsimp only
  constructor
  · intro i
    by_cases hi : i = a.castAdd 3
    · rw [ite_eq_left hi]
      have hclip := (clip_distance_to_affine (hvb i).1 (hvb i).2).trans (hvd i)
      have hq' : |P.εF * q i| ≤ P.εF := by
        rcases (Set.mem_insert_iff.mp (hq i)) with h|h
        · simp only [h, mul_zero, abs_zero]; exact hF
        · have hh : q i = 1 := by simpa using h
          simp only [hh, mul_one, abs_of_nonneg hF, le_refl]
      have hid : drive P.ε₀ P.L P.εF (u i) (q i) (v i) - U * (P.ε₀ + vb i) =
          U * (min |v i 0 ()| P.L - vb i) + P.εF * q i := by
        rw [hi, hua]
        unfold drive
        ring
      rw [hid]
      have hcc : |U * (min |v i 0 ()| P.L - vb i)| ≤ U * e := by
        rw [abs_mul, abs_of_nonneg hU]
        exact mul_le_mul_of_nonneg_left hclip hU
      have hh := (abs_add_le _ _).trans (add_le_add hcc hq')
      dsimp [trainingExtra]
      nlinarith [mul_nonneg hdpD (add_nonneg he0 hL),
        mul_nonneg (add_nonneg he0 hL) hA]
    · rw [ite_eq_right hi, sub_zero, abs_of_nonneg (hdrive0 i)]
      have hh := mul_le_mul_of_nonneg_right (hr i hi) (add_nonneg he0 hL)
      dsimp [trainingExtra]
      nlinarith [(hdrive i).2, mul_nonneg hU he,
        mul_nonneg hdpD (add_nonneg he0 hL)]
  constructor
  · intro i
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg hU (add_nonneg he0 (hvb i).1))]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hvb i).2) hU
    · simpa using mul_nonneg hU (add_nonneg he0 hL)
  · intro i
    rw [abs_of_nonneg (hdrive0 i)]
    exact (hdrive i).2.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hmax i) (add_nonneg he0 hL)) le_rfl)

end
end MindFormal.A617Choice.TrainingFamily
