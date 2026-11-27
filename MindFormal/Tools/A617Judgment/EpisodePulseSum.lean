import MindFormal.Tools.A617Judgment.EpisodeBalance
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H]

theorem pulse_sum_error (R : Table E H) (a b : E) (x : H → ℝ) (u v η : ℝ)
    (hx : ∀ h, |x h - (R.P a h * u + R.P b h * v)| ≤ η) :
    |(∑ h, x h)-(u+v)| ≤ (Fintype.card H : ℝ)*η := by
  have he : (∑ h, (R.P a h*u+R.P b h*v))=u+v := by
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,R.P_sum,R.P_sum]
    ring
  calc
    _ = |∑ h, (x h-(R.P a h*u+R.P b h*v))| := by rw [Finset.sum_sub_distrib,he]
    _ ≤ ∑ h, |x h-(R.P a h*u+R.P b h*v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : H, η := Finset.sum_le_sum fun h _ ↦ hx h
    _ = _ := by simp

end
end MindFormal.A617Judgment.Episodes
