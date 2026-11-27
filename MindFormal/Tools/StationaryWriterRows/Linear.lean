import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.StationaryWriterRows
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complete row matrix at the supplied statistics. -/
def rowMap (G : V →ₗ[ℝ] V) (d β : ℝ) : V →ₗ[ℝ] V :=
  (1 - β) • G + (β * d) • LinearMap.id

def rowRHS (F H : V) (β : ℝ) : V := (1 - β) • F + β • H

def rowResidual (G : V →ₗ[ℝ] V) (d β : ℝ) (F H proposed : V) : V :=
  rowRHS F H β - rowMap G d β proposed

theorem residual_expansion (G : V →ₗ[ℝ] V) (d β : ℝ) (f h Kcor Kbind proposed : V) :
    rowResidual G d β (f - Kcor) (h - Kbind) proposed =
      (1 - β) • (f - G proposed - Kcor) + β • (h - d • proposed - Kbind) := by
  simp only [rowResidual, rowRHS, rowMap, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  module

theorem residual_obstruction (G : V →ₗ[ℝ] V) (d β : ℝ) (F H mean proposed : V)
    (hbal : rowMap G d β mean = rowRHS F H β) :
    rowMap G d β (mean - proposed) = rowResidual G d β F H proposed ∧
      (rowResidual G d β F H proposed = 0 ↔ rowMap G d β proposed = rowRHS F H β) := by
  constructor
  · rw [map_sub, hbal]
    rfl
  · change rowRHS F H β - rowMap G d β proposed = 0 ↔ _
    exact sub_eq_zero.trans eq_comm

/-- Compatibility is an affine kernel coset, also when the matrix is singular. -/
theorem solution_coset (A : V →ₗ[ℝ] V) (rhs mean : V) (hbal : A mean = rhs) :
    rhs ∈ LinearMap.range A ∧ ∀ w, A w = rhs ↔ w - mean ∈ LinearMap.ker A := by
  refine ⟨⟨mean, hbal⟩, fun w ↦ ?_⟩
  simp only [LinearMap.mem_ker, map_sub, sub_eq_zero, hbal]

theorem inverse_residual (G : V →ₗ[ℝ] V) (d β : ℝ) (F H mean proposed : V)
    (hbal : rowMap G d β mean = rowRHS F H β)
    (hA : Function.Bijective (rowMap G d β)) :
    mean - proposed = (LinearEquiv.ofBijective (rowMap G d β) hA).symm
        (rowResidual G d β F H proposed) ∧
      (rowResidual G d β F H proposed = 0 ↔ mean = proposed) := by
  let e := LinearEquiv.ofBijective (rowMap G d β) hA
  have hr := (residual_obstruction G d β F H mean proposed hbal).1
  constructor
  · exact ((e.symm_apply_eq).mpr hr.symm).symm
  · constructor
    · intro h
      have he : rowMap G d β (mean - proposed) = rowMap G d β 0 := by simpa [h] using hr
      exact sub_eq_zero.mp (hA.1 he)
    · rintro rfl
      simpa using hr.symm

theorem correction_comparison (G : V →ₗ[ℝ] V) (d β : ℝ) (F H mean cor : V)
    (hbal : rowMap G d β mean = rowRHS F H β) (hcor : G cor = F)
    (hA : Function.Bijective (rowMap G d β)) :
    mean - cor = β • (LinearEquiv.ofBijective (rowMap G d β) hA).symm (H - d • cor) := by
  apply hA.1
  rw [map_sub, hbal, map_smul]
  change rowRHS F H β - rowMap G d β cor =
    β • (LinearEquiv.ofBijective (rowMap G d β) hA)
      ((LinearEquiv.ofBijective (rowMap G d β) hA).symm (H - d • cor))
  rw [LinearEquiv.apply_symm_apply]
  simp only [rowMap, rowRHS, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hcor]
  module

end
end MindFormal.StationaryWriterRows
