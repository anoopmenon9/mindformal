import MindFormal.Example.PageFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Source
noncomputable section
open Set
open scoped NNReal

def withGain {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (offset m : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with gain := fun z ↦ offset+PageFamily.gain m z}

theorem withGain_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {offset m : ℝ} (ho : 0 ≤ offset) (hm : 0 < m) :
    InstanceAdmission (withGain I offset m) := by
  have hg : LipschitzOnBalls (fun z ↦ offset+PageFamily.gain m z) {z | 0 ≤ z} := by
    intro R hR
    obtain ⟨K,hK⟩ := PageFamily.gain_regular m R hR
    exact ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa only [Real.dist_eq,add_sub_add_left_eq_sub] using hK.dist_le_mul x hx y hy⟩
  refine {A with
    regular := {A.regular with
      gain := hg
      gain_bound := ⟨offset+2*m,by positivity,fun z hz ↦ ?_⟩}
    gain_positive := fun z hz ↦ by
      change 0 < offset+PageFamily.gain m z
      linarith [(PageFamily.gain_bounds hm z hz).1]
    gain_monotone := fun _ hx _ hy hxy ↦ by
      change offset+PageFamily.gain m _ ≤ offset+PageFamily.gain m _
      exact add_le_add le_rfl (PageFamily.gain_mono hm.le hx hy hxy)}
  change |offset+PageFamily.gain m z| ≤ offset+2*m
  rw [abs_of_nonneg (add_nonneg ho (hm.le.trans (PageFamily.gain_bounds hm z hz).1))]
  exact add_le_add le_rfl (PageFamily.gain_bounds hm z hz).2.le

end
end MindFormal.A595Carried.Source
