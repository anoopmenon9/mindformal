import MindFormal.Tools.A881MovingReturn.ExactReturn
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes

theorem FixedSupport.target_lt_iff (F : FixedSupport) {α t : ℝ} (hα : 0 < α) :
    F.target t < α ↔ F.slack α < F.D * Real.exp (-F.δ * t) := by
  have hg : 0 < F.g + α := add_pos_of_nonneg_of_pos F.inhibition_nonnegative hα
  rw [FixedSupport.target, max_lt_iff, and_iff_left hα, sub_lt_iff_lt_add,
    div_lt_iff₀ (F.pool_positive t)]
  unfold FixedSupport.slack
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hg]
  unfold FixedSupport.pool
  constructor <;> intro hh <;> nlinarith

theorem FixedSupport.target_le_iff (F : FixedSupport) {α t : ℝ} (hα : 0 < α) :
    F.target t ≤ α ↔ F.slack α ≤ F.D * Real.exp (-F.δ * t) := by
  have hg : 0 < F.g + α := add_pos_of_nonneg_of_pos F.inhibition_nonnegative hα
  rw [FixedSupport.target, max_le_iff, and_iff_left hα.le, sub_le_iff_le_add,
    div_le_iff₀ (F.pool_positive t)]
  unfold FixedSupport.slack
  rw [sub_le_iff_le_add, div_le_iff₀ hg]
  unfold FixedSupport.pool
  constructor <;> intro hh <;> nlinarith

theorem FixedSupport.limit_clearance (F : FixedSupport) {α : ℝ} (hα : 0 < α)
    (hs : 0 < F.slack α) : ∃ ε, 0 < ε ∧ 0 < F.slack (α + 2 * ε) := by
  have hg : 0 < F.g + α := add_pos_of_nonneg_of_pos F.inhibition_nonnegative hα
  have hmargin : F.g + α < F.z / F.base := by
    apply (lt_div_iff₀ F.base_positive).mpr
    have hh : F.base < F.z / (F.g + α) := by
      dsimp [FixedSupport.slack] at hs; linarith
    have hh' := (lt_div_iff₀ hg).mp hh
    nlinarith
  let ε := (F.z / F.base - F.g - α) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε, ?_⟩
  have hp : 0 < F.g + (α + 2 * ε) := by linarith [F.inhibition_nonnegative]
  unfold FixedSupport.slack
  apply sub_pos.mpr
  apply (lt_div_iff₀ hp).mpr
  have hh : F.g + (α + 2 * ε) < F.z / F.base := by dsimp [ε]; linarith
  have hh' := (lt_div_iff₀ F.base_positive).mp hh
  nlinarith

/-- The first root occurs after the (possibly zero) valley. Before the
valley the derivative is nonpositive; after it it remains nonnegative. -/
theorem FixedSupport.valley_before_root (F : FixedSupport) {ν x α τ : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hτ : 0 < τ)
    (hr : expConv ν x F.target τ = α) (hT : α < F.target τ) :
    ∃ r, 0 ≤ r ∧ r < τ ∧
      (∀ t ∈ Ico 0 r, ν * (F.target t - expConv ν x F.target t) ≤ 0) ∧
      (∀ t, r ≤ t → 0 ≤ ν * (F.target t - expConv ν x F.target t)) := by
  by_cases hstart : x ≤ F.target 0
  · refine ⟨0, le_rfl, hτ, ?_, ?_⟩
    · intro t ht
      exact False.elim (not_lt_of_ge ht.1 ht.2)
    · intro t ht
      exact (F.no_second_valley hν hx le_rfl ht (by simpa only [expConv_zero] using hstart)).2
  · have hc : Continuous (fun t => F.target t - expConv ν x F.target t) :=
      F.target_continuous.sub (F.activity_continuous ν x)
    have hz : F.target 0 - expConv ν x F.target 0 < 0 := by
      rw [expConv_zero]; linarith
    obtain ⟨r, hrτ, hh⟩ := firstContact_by hc ⟨hτ.le, le_rfl⟩ (by rw [hr]; linarith)
    obtain ⟨hr0, heq, _, hbefore⟩ := firstContact_root hc hz hh
    have hcaught : expConv ν x F.target r = F.target r := by linarith
    have hrt : r < τ := lt_of_le_of_ne hrτ (by
      intro he; rw [he, hr] at hcaught; linarith)
    refine ⟨r, hr0.le, hrt, ?_, ?_⟩
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos hν.le
        (hbefore t ⟨ht.1, ht.2.le.trans hrτ⟩ ht.2).le
    · intro t ht
      exact (F.no_second_valley hν hx hr0.le ht hcaught.le).2

end
end MindFormal.A881MovingReturn
