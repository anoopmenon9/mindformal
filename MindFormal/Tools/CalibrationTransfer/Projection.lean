import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section

/-- The scalar projection keeps both declared faces. -/
def project (L U T : ℝ) : ℝ := max L (min U T)

theorem project_eq_lower {L U T : ℝ} (hLU : L ≤ U) (hT : T ≤ L) :
    project L U T = L := by
  simp only [project, min_eq_right (hT.trans hLU), max_eq_left hT]

theorem project_eq_upper {L U T : ℝ} (hLU : L ≤ U) (hT : U ≤ T) :
    project L U T = U := by simp [project, min_eq_left hT, max_eq_right hLU]

theorem project_eq_self {L U T : ℝ} (hL : L ≤ T) (hU : T ≤ U) :
    project L U T = T := by simp [project, min_eq_right hU, max_eq_right hL]

/-- The signed equilibrium equation and the two normal complementarity
conditions imply projection. No face balance is discarded. -/
theorem normal_project {ν L U T x kL kU : ℝ} (hν : 0 < ν)
    (hL : L ≤ x) (hU : x ≤ U) (hkL : 0 ≤ kL) (hkU : 0 ≤ kU)
    (hcL : kL * (x - L) = 0) (hcU : kU * (U - x) = 0)
    (hb : ν * (T - x) + kL - kU = 0) : x = project L U T := by
  rcases eq_or_lt_of_le hL with he | hi
  · subst x
    rcases eq_or_lt_of_le hU with he | hi
    · subst U
      simp only [project, max_min_distrib_left, max_self, min_eq_left (le_max_left _ _)]
    · have hz : kU = 0 := (mul_eq_zero.mp hcU).resolve_right (by linarith)
      have hT : T ≤ L := by nlinarith
      exact (project_eq_lower hU hT).symm
  · rcases eq_or_lt_of_le hU with he | hu
    · subst U
      have hz : kL = 0 := (mul_eq_zero.mp hcL).resolve_right (by linarith)
      have hT : x ≤ T := by nlinarith
      exact (project_eq_upper hL hT).symm
    · have hzL : kL = 0 := (mul_eq_zero.mp hcL).resolve_right (by linarith)
      have hzU : kU = 0 := (mul_eq_zero.mp hcU).resolve_right (by linarith)
      have hT : T = x := by nlinarith
      subst T
      exact (project_eq_self hL hU).symm

theorem normal_project_halfline {ν L T x kL : ℝ} (hν : 0 < ν)
    (hL : L ≤ x) (hkL : 0 ≤ kL) (hcL : kL * (x - L) = 0)
    (hb : ν * (T - x) + kL = 0) : x = max L T := by
  rcases eq_or_lt_of_le hL with he | hi
  · subst x
    have hT : T ≤ L := by nlinarith
    exact (max_eq_left hT).symm
  · have hz : kL = 0 := (mul_eq_zero.mp hcL).resolve_right (by linarith)
    have hT : T = x := by nlinarith
    subst T
    exact (max_eq_right hL).symm

/-- At the lower face calibration is an inequality, at the upper face the
opposite inequality, and between the faces it is equality. -/
theorem project_calibration {L U T χ p : ℝ} (hLU : L < U) (hχ : 0 < χ) :
    (project L U T / χ = p ↔
      (χ * p = L ∧ T ≤ L) ∨ (L < χ * p ∧ χ * p < U ∧ T = χ * p) ∨
        (χ * p = U ∧ U ≤ T)) := by
  rw [div_eq_iff hχ.ne']
  rw [mul_comm p χ]
  unfold project
  rcases le_total T L with hT | hT
  · rw [min_eq_right (hT.trans hLU.le), max_eq_left hT]
    constructor
    · intro h; exact Or.inl ⟨h.symm, hT⟩
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩) <;> linarith
  · rcases le_total U T with hU | hU
    · rw [min_eq_left hU, max_eq_right hLU.le]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨h.symm, hU⟩)
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩) <;> linarith
    · rw [min_eq_right hU, max_eq_right hT]
      constructor
      · intro h
        rcases hT.eq_or_lt with he | hi
        · exact Or.inl ⟨by linarith, by linarith⟩
        · rcases hU.eq_or_lt with he | hu
          · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
          · exact Or.inr (Or.inl ⟨by linarith, by linarith, h⟩)
      · rintro (⟨h, ht⟩ | ⟨_, _, h⟩ | ⟨h, ht⟩) <;> linarith

end
end MindFormal.CalibrationTransfer
