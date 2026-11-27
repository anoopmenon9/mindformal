import MindFormal.Run.A641Practice.Inputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

theorem strict_target_change {P P' J J' g : ℝ} (hP : 0 < P) (hP' : 0 < P') :
    max (J/P-g) 0 < max (J'/P'-g) 0 ↔
      P*(J'-J) > J*(P'-P) ∧ g < J'/P' := by
  rw [clipped_strict_increase]
  constructor
  · rintro ⟨h,hb⟩
    have hs : J/P < J'/P' := by linarith
    have hc := (div_lt_div_iff₀ hP hP').mp hs
    constructor <;> nlinarith
  · rintro ⟨h,hb⟩
    have hc : J*P' < J'*P := by nlinarith
    have hs := (div_lt_div_iff₀ hP hP').mpr hc
    constructor <;> linarith

theorem target_support_iff {P J g z : ℝ} (hP : 0 < P) (hz : 0 < z) :
    z ≤ max (J/P-g) 0 ↔ (g+z)*P ≤ J := by
  rw [le_max_iff, or_iff_left (not_le_of_gt hz), le_sub_iff_add_le, le_div_iff₀ hP]
  constructor <;> intro h <;> nlinarith

theorem only_coordinate_pool_difference (σ : ℝ) (J J' : C → ℝ) (i : C)
    (hother : ∀ j, j ≠ i → J' j = J j) :
    pool σ J'-pool σ J = J' i-J i := by
  classical
  calc
    _ = ∑ j, (J' j-J j) := by simp only [pool, Finset.sum_sub_distrib]; ring
    _ = _ := by
      apply Finset.sum_eq_single i
      · intro j _ hji; rw [hother j hji, sub_self]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The declared affine comparison specifies every transformed numerator.
It is comparison data, not a frozen native history or a successful event. -/
structure AffineCompleteComparison (d : MindDriftData C n T Λ) where
  maxCue : ℝ
  baseline : C → ℝ
  slope : C → ℝ
  state : ℝ → MindState C n T Λ
  input : ℝ → C → ℝ
  pulse : ℝ → C → ℝ
  inputs_affine : ∀ z ∈ Icc 0 maxCue, ∀ i,
    assembledInputs d (input z) (pulse z) (state z) i = baseline i+slope i*z

def AffineCompleteComparison.basePool {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) : ℝ := d.activity.σ+∑ i, F.baseline i

def AffineCompleteComparison.poolSlope {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) : ℝ := ∑ i, F.slope i

theorem AffineCompleteComparison.pool_eq {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) {z : ℝ} (hz : z ∈ Icc 0 F.maxCue) :
    pool d.activity.σ (assembledInputs d (F.input z) (F.pulse z) (F.state z)) =
      F.basePool+F.poolSlope*z := by
  dsimp only [pool, AffineCompleteComparison.basePool, AffineCompleteComparison.poolSlope]
  simp_rw [F.inputs_affine z hz]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem AffineCompleteComparison.pool_pos {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) {z : ℝ} (hz : z ∈ Icc 0 F.maxCue) :
    0 < F.basePool+F.poolSlope*z := by
  rw [← F.pool_eq hz]
  exact MindFormal.pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)

theorem AffineCompleteComparison.support {d : MindDriftData C n T Λ}
    (F : AffineCompleteComparison d) {z α : ℝ} (hz : z ∈ Icc 0 F.maxCue)
    (hα : 0 < α) (i : C) :
    α ≤ normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (F.input z) (F.pulse z) (F.state z)) i ↔
      0 ≤ F.baseline i+F.slope i*z-(d.activity.g+α)*(F.basePool+F.poolSlope*z) := by
  dsimp only [normalizedTarget]
  rw [F.pool_eq hz, F.inputs_affine z hz i, target_support_iff (F.pool_pos hz) hα]
  exact sub_nonneg.symm

end
end MindFormal.A641Practice
