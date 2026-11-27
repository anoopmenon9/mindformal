import MindFormal.Tools.A695LogicPaper.SecurityEnumeration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section

/-- The table is a read/calibration premise, not an optimizer premise.
The two passages between the true and represented tables are both charged. -/
theorem calibrated_computed_security {m n Q : ℕ}
    (pay : Fin (m+1) → Fin (n+1) → ℝ)
    (estimate : Fin (m+1) → Fin (n+1) → ℚ) (hQ : 1≤Q)
    (ε R : ℝ) (hR : 0≤R)
    (tableError : ∀ i b,|(estimate i b : ℝ)-pay i b|≤ε)
    (oscillation : ∀ b i j,|(estimate i b : ℝ)-estimate j b|≤R) :
    MindFormal.Security.value pay-2*ε-R*((m : ℝ)/(Q : ℝ))≤
      MindFormal.Security.worst pay
        (MindFormal.Security.gridMixture (computedGrid estimate Q)) := by
  have hc := computed_security estimate hQ hR oscillation
  have hp := MindFormal.Security.grid_probability (computedGrid estimate Q) hQ
  have hv := MindFormal.Security.value_table_error pay (fun i b ↦ (estimate i b : ℝ)) ε tableError
  have hw := MindFormal.Security.worst_error pay (fun i b ↦ (estimate i b : ℝ))
    (MindFormal.Security.gridMixture (computedGrid estimate Q)) ε
    (MindFormal.Security.column_table_error pay (fun i b ↦ (estimate i b : ℝ)) _ hp ε tableError)
  have hvl := (abs_le.mp hv).1
  have hwu := (abs_le.mp hw).2
  linarith

theorem interval_oscillation {A B : Type*} (pay : A → B → ℝ) (L U : ℝ)
    (h : ∀ a b,L≤pay a b ∧ pay a b≤U) (b : B) (a c : A) :
    |pay a b-pay c b|≤U-L := by
  rw [abs_le]
  have ha := h a b
  have hc := h c b
  constructor <;> linarith

end
end MindFormal.A695LogicPaper.SecurityProgram
