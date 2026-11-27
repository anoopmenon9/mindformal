import MindFormal.Tools.A617Judgment.SupportBlankIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory

theorem blank_combination_integral {X γ lr c e H t a b k : ℝ}
    (hX : 0 < X) (hγ : 0 < γ) (hlr : 0 ≤ lr) (hc : 0 < c) (he : 0 ≤ e)
    (ht : t ∈ Icc 0 H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    (∫ s in 0..t,
      a*(blankXEnvelope X γ e s*blankREnvelope X lr c e s)+
      b*(blankREnvelope X lr c e s)^2+k*blankXEnvelope X γ e s) ≤
      a*Real.sqrt (blankR2 X lr c e H*blankX2 X γ e H)+
        b*blankR2 X lr c e H+k*blankX1 X γ e H := by
  have hx : Continuous (blankXEnvelope X γ e) := by unfold blankXEnvelope; fun_prop
  have hr : Continuous (blankREnvelope X lr c e) := by unfold blankREnvelope; fun_prop
  have hi1 : IntervalIntegrable (fun s ↦ a*(blankXEnvelope X γ e s*blankREnvelope X lr c e s))
      volume 0 t := ((hx.mul hr).const_mul a).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun s ↦ b*(blankREnvelope X lr c e s)^2) volume 0 t :=
    ((hr.pow 2).const_mul b).intervalIntegrable 0 t
  have hi3 : IntervalIntegrable (fun s ↦ k*blankXEnvelope X γ e s) volume 0 t :=
    (hx.const_mul k).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp only [intervalIntegral.integral_const_mul]
  obtain ⟨hx1,hr2,hxr⟩ := blank_integral_budgets hX hγ hlr hc he ht
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxr ha)
    (mul_le_mul_of_nonneg_left hr2 hb)) (mul_le_mul_of_nonneg_left hx1 hk)

end
end MindFormal.A617Judgment.SupportLearning
