import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- Quotient differentiation keeps every changed pool summand. -/
theorem paired_share_tangent (f g : ℝ → C → ℝ) (A B : C → ℝ) (σ : ℝ) (D : ℝ)
    (h0 : f 0=g 0) (hf : ∀ i,HasDerivAt (fun t ↦ f t i) (A i) 0)
    (hg : ∀ i,HasDerivAt (fun t ↦ g t i) (B i) 0)
    (hp : σ+∑ i,g 0 i≠0) (hD : (∑ i,A i)-(∑ i,B i)=D) (j : C) :
    HasDerivAt (fun t ↦ f t j/(σ+∑ i,f t i)-g t j/(σ+∑ i,g t i))
      (((σ+∑ i,g 0 i)*(A j-B j)-g 0 j*D)/(σ+∑ i,g 0 i)^2) 0 := by
  have hpf := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ ↦ hf i)).const_add σ
  have hpg := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ ↦ hg i)).const_add σ
  have hh := ((hf j).div hpf (by simpa only [h0] using hp)).sub ((hg j).div hpg hp)
  convert hh using 1
  rw [h0]
  field_simp
  linear_combination g 0 j*hD

end
end MindFormal.A640Settings
