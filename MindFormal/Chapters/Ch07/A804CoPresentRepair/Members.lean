import MindFormal.Chapters.Ch07.A804CoPresentRepair.Subclass
import MindFormal.Example.Coholding.Primitives

set_option linter.style.header false

/-! The CT1 family is a member of the declared subclass, at its own constants. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open CoholdingExample

theorem coholding_hom (N : ℕ) (P : Parameters) (e : ℝ) :
    HomSubclass (coefficients N P e) (P.m : ℝ) where
  transform z := coefficients_transform N P e z
  residue r := coefficients_residue N P e r
  drive u q v := by rw [coefficients_drive]
  presence r := coefficients_presence N P e r
  presenceDerivative r hr := coefficients_presenceDerivative N P e r (fun _ ↦ hr) ()
  gain z := coefficients_gain N P e z
  response z b := by rw [coefficients_response]; congr; exact Subsingleton.elim _ _

end
end MindFormal.A798CoPresentRecruit
