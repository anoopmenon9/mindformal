import MindFormal.Tools.A630TwoRaces.Calculus
set_option linter.style.header false
namespace MindFormal.A630TwoRaces
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- Differentiating the actual clipped share, on its named positive branch. -/
theorem positive_share_derivative {C : Type*} [Fintype C] (A W : C → ℝ)
    (σ g x : ℝ) (i : C) (hσ : 0 < σ) (hraw : ∀ l, 0 < A l + W l * x)
    (htarget : g < (A i + W i * x) / (σ + ∑ l, (A l + W l * x))) :
    HasDerivAt (fun y ↦ max ((max (A i + W i * y) 0) /
      (σ + ∑ l, max (A l + W l * y) 0) - g) 0)
      (((σ + ∑ l, (A l + W l * x)) * W i -
        (A i + W i * x) * (∑ l, W l)) / (σ + ∑ l, (A l + W l * x)) ^ 2) x := by
  have hP : 0 < σ + ∑ l, (A l + W l * x) :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun l _ ↦ (hraw l).le)
  have hd (l) : HasDerivAt (fun y ↦ A l + W l * y) (W l) x := by
    simpa using ((hasDerivAt_id x).const_mul (W l)).const_add (A l)
  have hp : HasDerivAt (fun y ↦ σ + ∑ l, (A l + W l * y)) (∑ l, W l) x :=
    (HasDerivAt.fun_sum fun l _ ↦ hd l).const_add σ
  have hq := ((hd i).div hp hP.ne').sub_const g
  rw [mul_comm (W i) (σ + ∑ l, (A l + W l * x))] at hq
  apply hq.congr_of_eventuallyEq
  have hr : ∀ᶠ y in 𝓝 x, ∀ l, 0 < A l + W l * y := by
    rw [eventually_all]
    exact fun l ↦ (hd l).continuousAt.eventually (Ioi_mem_nhds (hraw l))
  have hpos : ∀ᶠ y in 𝓝 x, 0 < (A i + W i * y) / (σ + ∑ l, (A l + W l * y)) - g :=
    hq.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr htarget))
  filter_upwards [hr, hpos] with y hy hxy
  simp only [max_eq_left (hy i).le, Finset.sum_congr rfl (fun l _ ↦ max_eq_left (hy l).le),
    max_eq_left hxy.le]
  rfl

end
end MindFormal.A630TwoRaces
