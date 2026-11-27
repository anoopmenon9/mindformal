import MindFormal.Tools.A897RecallCompletion.CreditDrive

set_option linter.style.header false
set_option linter.style.longLine false

/-! Component prices for complete changing signed incoming rows. No
relation sign, absent self-link, or frozen activity is assumed. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open scoped BigOperators

theorem signed_product_error {w x W X ew ex ax : ℝ}
    (hw : |w - W| ≤ ew) (hx : |x - X| ≤ ex) (ha : |x| ≤ ax) :
    |w * x - W * X| ≤ ew * ax + |W| * ex := by
  have hew : 0 ≤ ew := (abs_nonneg _).trans hw
  have h₁ : |w - W| * |x| ≤ ew * ax :=
    (mul_le_mul_of_nonneg_right hw (abs_nonneg x)).trans
      (mul_le_mul_of_nonneg_left ha hew)
  have h₂ := mul_le_mul_of_nonneg_left hx (abs_nonneg W)
  rw [show w * x - W * X = (w - W) * x + W * (x - X) by ring]
  exact (abs_add_le _ _).trans (by simpa only [abs_mul] using add_le_add h₁ h₂)

theorem signed_row_error {C : Type*} [Fintype C]
    (w x W X ew ex ax : C → ℝ) {residue reference er : ℝ}
    (hr : |residue - reference| ≤ er)
    (hw : ∀ l, |w l - W l| ≤ ew l)
    (hx : ∀ l, |x l - X l| ≤ ex l)
    (ha : ∀ l, |x l| ≤ ax l) :
    |residue + ∑ l, w l * x l - (reference + ∑ l, W l * X l)| ≤
      er + ∑ l, (ew l * ax l + |W l| * ex l) := by
  have hs : |∑ l, (w l * x l - W l * X l)| ≤
      ∑ l, (ew l * ax l + |W l| * ex l) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
      signed_product_error (hw l) (hx l) (ha l))
  have he : residue + ∑ l, w l * x l - (reference + ∑ l, W l * X l) =
      (residue - reference) + ∑ l, (w l * x l - W l * X l) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hr hs)

end
end MindFormal.A897RecallCompletion
