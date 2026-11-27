import MindFormal.Tools.LikelihoodCalculus.Capacity
import MindFormal.Equations.Basic
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open scoped BigOperators
variable {A : Type*} [DecidableEq A]

/-- Injective simultaneous names split a real complete pool, with every
unreported support (including zero-probability inactive ports) still charged. -/
theorem complete_name_pool {C : Type*} [Fintype C] [DecidableEq C]
    (σ : ℝ) (Z : C → ℝ) (s : Finset A) (label : Finset A → C)
    (hl : Set.InjOn label (names s)) :
    pool σ Z = namePool (σ + ∑ j ∈ Finset.univ \ (names s).image label, Z j)
      s (fun t ↦ Z (label t)) := by
  have hs := Finset.sum_sdiff (f := Z) (Finset.subset_univ ((names s).image label))
  have hi := Finset.sum_image (f := Z) (s := names s) (g := label) hl
  unfold pool namePool
  rw [hi] at hs
  linarith

end
end MindFormal.LikelihoodCalculus
