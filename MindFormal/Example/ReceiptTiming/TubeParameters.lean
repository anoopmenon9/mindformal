import MindFormal.Example.ReceiptTiming.Population

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set

/-- After the finite deterministic horizon and compact-set constants have
been fixed, all perturbations and the original-driver allowance can be made
strictly positive. The epsilon-squared return packets are charged here. -/
theorem choose_tube_parameters {H L δ : ℝ} (hH : 0 < H) (hL : 0 ≤ L)
    (hδ : 0 < δ) :
    ∃ b γ cap : ℝ,0 < b ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < cap ∧ cap ≤ 1 ∧
      ∀ ε : ℝ,0 < ε → ε ≤ cap →
        2*(H*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*H) < δ := by
  let E := Real.exp (2*L*H)
  let γ := min (1/2) (δ/(64*H*(L+1)*E))
  let b := δ/(16*E)
  have hE : 0 < E := Real.exp_pos _
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1/2 := min_le_left _ _
  have hγδ : γ ≤ δ/(64*H*(L+1)*E) := min_le_right _ _
  refine ⟨b,γ,γ,by dsimp [b]; positivity,hγ,by linarith,hγ,by linarith,?_⟩
  intro ε hε hεγ
  have hε1 : ε ≤ 1 := by linarith
  have hsq : ε^2 ≤ ε := by nlinarith
  have hsmall : H*L*γ*E ≤ δ/64 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 64*H*(L+1)*E)).mp hγδ
    have hmul := mul_le_mul_of_nonneg_right hL hγ.le
    nlinarith [mul_nonneg (mul_nonneg hH.le hγ.le) hE.le]
  have hrem : H*(L*(ε+γ+2*ε^2))*E ≤ δ/16 := by
    calc
      _ ≤ H*L*(4*γ)*E := by
        have hh : ε+γ+2*ε^2 ≤ 4*γ := by nlinarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (mul_nonneg hH.le hL)) hE.le
      _ = 4*(H*L*γ*E) := by ring
      _ ≤ δ/16 := by linarith
  have hb : b*E=δ/16 := by dsimp [b]; field_simp
  nlinarith

end
end MindFormal.ReceiptTiming
