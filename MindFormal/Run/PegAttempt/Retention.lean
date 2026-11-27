import MindFormal.Run.RestartedBounds
import MindFormal.Run.TraceWindowBounds

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Bounds for the complete two-writer relation equation. The gain is
evaluated at the full III residual; no value, trace or relation is frozen. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

theorem relation_drift_bound (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i j : C)
    {P X U W A : ℝ} (hβ : d.β = 1/2)
    (hP : 0 ≤ P) (hX : 0 ≤ X) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : |d.presence (mindTrace s j)| ≤ P)
    (hx : ∀ k, |mindActivity s k| ≤ X)
    (hw : ∀ k l, |mindRelation s k l| ≤ W)
    (hu : |d.drive (u i) (q i) (mindValue s i)| ≤ U)
    (hg : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ A) :
    |assembledDrift d u q s (.inl (i,j))| ≤
      ((1/2)*P*(U+Fintype.card C*W*X)+(1/2)*X*(P+W))*A := by
  have hr : |∑ k, mindRelation s i k*mindActivity s k| ≤ Fintype.card C*W*X := by
    calc
      _ ≤ ∑ k, |mindRelation s i k*mindActivity s k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : C, W*X := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw i k) (hx k) (abs_nonneg _) hW
      _ = _ := by simp; ring
  have hfirst : |(1/2 : ℝ)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k)| ≤
      (1/2)*P*(U+Fintype.card C*W*X) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      ((abs_sub _ _).trans (add_le_add hu hr)) (abs_nonneg _)
      (mul_nonneg (by norm_num) hP)
  have hsecond : |(1/2 : ℝ)*mindActivity s i*
      (d.presence (mindTrace s j)-mindRelation s i j)| ≤ (1/2)*X*(P+W) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) (by norm_num))
      ((abs_sub _ _).trans (add_le_add hp (hw i j))) (abs_nonneg _)
      (mul_nonneg (by norm_num) hX)
  change |((1-d.β)*_ * _+d.β*_ * _)*_| ≤ _
  rw [hβ,show (1-(1/2 : ℝ))=1/2 by norm_num,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hg
    (abs_nonneg _) (by positivity)

theorem relation_drift_lower (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i j : C)
    {P X W A : ℝ} (hβ : d.β = 1/2)
    (hP : 0 ≤ P) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (hp0 : 0 ≤ d.presence (mindTrace s j))
    (hp : d.presence (mindTrace s j) ≤ P)
    (hx0 : 0 ≤ mindActivity s i)
    (hx : ∀ k, |mindActivity s k| ≤ X)
    (hw : ∀ k l, |mindRelation s k l| ≤ W)
    (hu : 0 ≤ d.drive (u i) (q i) (mindValue s i))
    (hg0 : 0 ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|))
    (hg : d.gain (fun a b ↦ |assembledResidual d u s a b|) ≤ A) :
    -((1/2)*P*(Fintype.card C*W*X)+(1/2)*X*W)*A ≤
      assembledDrift d u q s (.inl (i,j)) := by
  have hr : (∑ k, mindRelation s i k*mindActivity s k) ≤ Fintype.card C*W*X := by
    calc
      _ ≤ |∑ k, mindRelation s i k*mindActivity s k| := le_abs_self _
      _ ≤ ∑ k, |mindRelation s i k*mindActivity s k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : C, W*X := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw i k) (hx k) (abs_nonneg _) hW
      _ = _ := by simp; ring
  have hfirst : -(1/2 : ℝ)*P*(Fintype.card C*W*X) ≤
      (1/2 : ℝ)*d.presence (mindTrace s j)*
        (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k) := by
    have ha := mul_le_mul_of_nonneg_left (show -(Fintype.card C*W*X) ≤
      d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k by linarith)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hp0)
    have hb := mul_le_mul_of_nonneg_right hp
      (show (0 : ℝ) ≤ Fintype.card C*W*X by positivity)
    nlinarith
  have hsecond : -(1/2 : ℝ)*X*W ≤
      (1/2 : ℝ)*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j) := by
    have ha := mul_le_mul_of_nonneg_left
      (show -W ≤ d.presence (mindTrace s j)-mindRelation s i j by
        linarith [(abs_le.mp (hw i j)).2])
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hx0)
    have hb := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hx i)) hW
    nlinarith
  have hB : 0 ≤ (1/2 : ℝ)*P*(Fintype.card C*W*X)+(1/2)*X*W := by positivity
  have ha := mul_le_mul_of_nonneg_right (show
    -((1/2 : ℝ)*P*(Fintype.card C*W*X)+(1/2)*X*W) ≤
      (1/2 : ℝ)*d.presence (mindTrace s j)*
        (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k)+
        (1/2 : ℝ)*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)
      by linarith) hg0
  have hb := mul_le_mul_of_nonneg_left hg hB
  change _ ≤ ((1-d.β)*_ * _+d.β*_ * _)*_
  rw [hβ,show (1-(1/2 : ℝ))=1/2 by norm_num]
  nlinarith

end
end MindFormal.PegAttempt
