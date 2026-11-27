import MindFormal.Tools.CalibrationScale.Intervals
import Mathlib.Order.ConditionallyCompleteLattice.Basic
set_option linter.style.header false

namespace MindFormal.CalibrationScale
noncomputable section
variable {B : Type*} [Fintype B]

theorem closed_optimum (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b) :
    ∃ ρ, 0 ≤ ρ ∧ scaleError X p ρ = sharpError X p := by
  obtain ⟨ρ, hρ, he⟩ := (nonnegative_scale_feasible X p hX hp _).mpr le_rfl
  exact ⟨ρ, hρ, le_antisymm he ((nonnegative_scale_feasible X p hX hp _).mp
    ⟨ρ, hρ, le_rfl⟩)⟩

/-- The same finite activity table controls the error of a small positive
change in reciprocal unit. No activity or native weight is changed. -/
theorem scaleError_add_le (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b)
    (ρ δ : ℝ) (hδ : 0 ≤ δ) :
    scaleError X p (ρ + δ) ≤ scaleError X p ρ + δ * finiteMax X := by
  apply finiteMax_le.mpr
  refine ⟨add_nonneg (scaleError_nonneg _ _ _) (mul_nonneg hδ (finiteMax_nonneg _)),
    fun b ↦ ?_⟩
  calc
    |(ρ + δ) * X b - p b| = |(ρ * X b - p b) + δ * X b| := by congr 1; ring
    _ ≤ |ρ * X b - p b| + |δ * X b| := abs_add_le _ _
    _ = |ρ * X b - p b| + δ * X b := by rw [abs_of_nonneg (mul_nonneg hδ (hX b))]
    _ ≤ scaleError X p ρ + δ * finiteMax X :=
      add_le_add (le_finiteMax (fun b ↦ |ρ * X b - p b|) b)
        (mul_le_mul_of_nonneg_left (le_finiteMax X b) hδ)

theorem positive_approximation (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b)
    (hp : ∀ b, 0 ≤ p b) {η : ℝ} (hη : 0 < η) :
    ∃ ρ, 0 < ρ ∧ scaleError X p ρ < sharpError X p + η := by
  obtain ⟨ρ, hρ, he⟩ := closed_optimum X p hX hp
  let δ := η / (finiteMax X + 1)
  have hd : 0 < finiteMax X + 1 := by linarith [finiteMax_nonneg X]
  have hδ : 0 < δ := div_pos hη hd
  have hmul : δ * (finiteMax X + 1) = η := div_mul_cancel₀ _ hd.ne'
  refine ⟨ρ + δ, by linarith, ?_⟩
  have hb := scaleError_add_le X p hX ρ δ hδ.le
  rw [he] at hb
  nlinarith

/-- A genuine greatest-lower-bound theorem over strictly positive scales;
zero is admitted only as a possible limiting optimizer. -/
theorem positive_isGLB (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b) :
    IsGLB {e : ℝ | ∃ ρ, 0 < ρ ∧ scaleError X p ρ = e} (sharpError X p) := by
  constructor
  · rintro e ⟨ρ, hρ, rfl⟩
    exact (nonnegative_scale_feasible X p hX hp _).mp ⟨ρ, hρ.le, le_rfl⟩
  · intro r hr
    by_contra hn
    have hη : 0 < r - sharpError X p := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨ρ, hρ, he⟩ := positive_approximation X p hX hp hη
    have hl := hr ⟨ρ, hρ, rfl⟩
    linarith

theorem positive_infimum (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b) :
    sInf {e : ℝ | ∃ ρ, 0 < ρ ∧ scaleError X p ρ = e} = sharpError X p := by
  exact (positive_isGLB X p hX hp).csInf_eq ⟨scaleError X p 1, 1, by norm_num, rfl⟩

/-- If no positive scale attains the bound, every closed optimizer is zero,
every positive scale has strictly larger error, and positive scales still
approach the displayed bound arbitrarily closely. -/
theorem limiting_only (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b)
    (hn : ¬ ∃ ρ, 0 < ρ ∧ scaleError X p ρ = sharpError X p) :
    scaleError X p 0 = sharpError X p ∧
      (∀ ρ, 0 ≤ ρ → (scaleError X p ρ = sharpError X p ↔ ρ = 0)) ∧
      (∀ ρ, 0 < ρ → sharpError X p < scaleError X p ρ) ∧
      ∀ η, 0 < η → ∃ ρ, 0 < ρ ∧ scaleError X p ρ < sharpError X p + η := by
  obtain ⟨ρ, hρ, he⟩ := closed_optimum X p hX hp
  have hzero : ρ = 0 := by
    by_contra h
    exact hn ⟨ρ, lt_of_le_of_ne hρ (Ne.symm h), he⟩
  subst ρ
  refine ⟨he, fun r hr ↦ ?_, fun r hr ↦ ?_, fun _ hη ↦ positive_approximation X p hX hp hη⟩
  · constructor
    · intro h
      by_contra h0
      exact hn ⟨r, lt_of_le_of_ne hr (Ne.symm h0), h⟩
    · rintro rfl
      exact he
  · have hl := (nonnegative_scale_feasible X p hX hp _).mp ⟨r, hr.le, le_rfl⟩
    exact lt_of_le_of_ne hl (fun h ↦ hn ⟨r, hr, h.symm⟩)

theorem zero_activities (X p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (hX : ∀ b, X b = 0) :
    sharpError X p = finiteMax p ∧ ∀ ρ, scaleError X p ρ = finiteMax p := by
  have he : ∀ ρ, scaleError X p ρ = finiteMax p := by
    intro ρ
    simp only [scaleError, hX, mul_zero, zero_sub, abs_neg, abs_of_nonneg (hp _)]
  obtain ⟨ρ, _, hr⟩ := closed_optimum X p (fun b ↦ (hX b).ge) hp
  exact ⟨by rw [← hr, he], he⟩

theorem zero_targets (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, p b = 0) :
    sharpError X p = 0 ∧
      ((∃ ρ, 0 < ρ ∧ scaleError X p ρ = sharpError X p) ↔ ∀ b, X b = 0) := by
  have he : scaleError X p 0 = 0 := by
    apply le_antisymm _ (scaleError_nonneg _ _ _)
    exact finiteMax_le.mpr ⟨le_rfl, by simp [hp]⟩
  have hs : sharpError X p = 0 := le_antisymm
    ((nonnegative_scale_feasible X p hX (fun b ↦ (hp b).ge) 0).mp ⟨0, le_rfl, he.le⟩)
    (sharpError_nonneg _ _)
  refine ⟨hs, ?_⟩
  constructor
  · rintro ⟨ρ, hρ, hr⟩ b
    have hb := le_finiteMax (fun b ↦ |ρ * X b - p b|) b
    change _ ≤ scaleError X p ρ at hb
    rw [hr, hs, hp b, sub_zero, abs_of_nonneg (mul_nonneg hρ.le (hX b))] at hb
    nlinarith [hX b]
  · intro hz
    exact ⟨1, by norm_num, by rw [(zero_activities X p (fun b ↦ (hp b).ge) hz).2,
      ← (zero_activities X p (fun b ↦ (hp b).ge) hz).1]⟩

theorem empty_battery (X p : B → ℝ) [IsEmpty B] :
    sharpError X p = 0 ∧ ∀ ρ, scaleError X p ρ = 0 := by
  have hm : finiteMax p = 0 := le_antisymm
    (finiteMax_le.mpr ⟨le_rfl, fun b ↦ isEmptyElim b⟩) (finiteMax_nonneg _)
  obtain ⟨hs, he⟩ := zero_activities X p (fun b ↦ isEmptyElim b) (fun b ↦ isEmptyElim b)
  exact ⟨hs.trans hm, fun ρ ↦ (he ρ).trans hm⟩

end
end MindFormal.CalibrationScale
