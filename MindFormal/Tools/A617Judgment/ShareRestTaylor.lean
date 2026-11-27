import MindFormal.Tools.A617Judgment.ShareBranch
set_option linter.style.header false

namespace MindFormal.A617Judgment.ShareTaylor
noncomputable section
open scoped BigOperators
variable {N : ℕ}

theorem absorb {L x b : ℝ} (hL : L < 1) (hx : x ≤ L * x + b) :
    x ≤ b/(1-L) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-L)).mpr
  nlinarith

theorem feedback_fraction (a c M : ℝ) (h : 1 - c * M ≠ 0) :
    a+M*(c*a/(1-c*M))=a/(1-c*M) := by
  have hn : 1-M*c ≠ 0 := by simpa only [mul_comm] using h
  field_simp [h,hn]
  ring

/-- The implicit derivative equation is used once; the nonlinear remainder
comes from the pooled-share identity, rather than an assumed Hessian cap. -/
theorem implicit_remainder (B W : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    {c M k e y : ℝ} (hc : 0 ≤ c)
    (hL : c * M < 1) (hB : ∀ v, ‖B v‖ ≤ c * ‖v‖) (hW : ∀ v, ‖W v‖ ≤ M * ‖v‖)
    (E p δ : Fin N → ℝ) (hp : p = B (E + W p))
    (hr : ‖δ - B (y • E + W δ)‖ ≤ k * (e * |y| / (1 - c * M)) ^ 2) :
    ‖δ-y • p‖ ≤ k*e^2*y^2/(1-c*M)^3 := by
  have hden : 0 < 1-c*M := by linarith
  have hpeq : y • p=y • B E+y • B (W p) := by
    calc
      y • p = y • B (E+W p) := congrArg (fun v ↦ y • v) hp
      _ = _ := by rw [map_add,smul_add]
  have hid : (δ-y • p)-B (W (δ-y • p))=δ-B (y • E+W δ) := by
    simp only [map_sub,map_smul,map_add]
    rw [hpeq]
    module
  have hb : ‖B (W (δ-y • p))‖ ≤ c*M*‖δ-y • p‖ := by
    exact (hB _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hW _) hc)
  have htri : ‖δ-y • p‖ ≤
      ‖B (W (δ-y • p))‖+‖(δ-y • p)-B (W (δ-y • p))‖ := by
    calc
      _ = ‖B (W (δ-y • p))+((δ-y • p)-B (W (δ-y • p)))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [hid] at htri
  have hfinal := absorb hL (show ‖δ-y • p‖ ≤ c*M*‖δ-y • p‖+
      k*(e*|y|/(1-c*M))^2 by linarith)
  apply hfinal.trans_eq
  rw [div_pow,mul_pow,sq_abs]
  field_simp [ne_of_gt hden]


end
end MindFormal.A617Judgment.ShareTaylor
