import MindFormal.Run.A641Practice.ConstantContrast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- CA's explicitly held constant-rate comparison, evaluated from its
integral equation. No native coefficient is held to derive CA7. -/
@[clause "24.17" 34]
theorem result_24_17_34_L646 (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t γ root : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hloss : ∀ s ∈ Icc 0 t, contrastLoss G i s = γ)
    (hforce : ∀ s ∈ Icc 0 t, contrastForcing G i j k s = γ*root)
    (hnoise : ∀ s ∈ Icc 0 t, contrastNoise G i j k s = 0) :
    contrast G i j k t = root+(contrast G i j k 0-root)*Real.exp (-γ*t) :=
  constant_contrast G i j k ht hγ hloss hforce hnoise

end
end MindFormal.A641Practice
