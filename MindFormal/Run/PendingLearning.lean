import MindFormal.Run.PhysicalShift
import MindFormal.Run.LearningReference
import MindFormal.Tools.ForcedPrefix
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Compare the complete original physical equation after a cut, testing
drift, mismatch and innovations only through a specified pending prefix.
Every relation, value and trace is carried by `PhysicalFixedSolution.shift`. -/
theorem PhysicalFixedSolution.compare_before {H : ℝ} {hH : 0 ≤ H}
    {d : MindDriftData (Fin N) n T Λ} {u q : ℝ → Fin N → ℝ}
    {a : MindState (Fin N) n T Λ} {w x : C(HorizonTime H,MindState (Fin N) n T Λ)}
    (hx : PhysicalFixedSolution hH d u q a w x) (c : HorizonTime H)
    {dr : MindDriftData (Fin N) n T Λ}
    (R : LearningReference dr ⟨H-c,sub_nonneg.mpr c.property.2⟩)
    (cap : HorizonTime (H-c)) {d0 b L Δ room : ℝ}
    (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖x c-R.start.val‖ ≤ d0)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 (H-c))
    (hbudget : ∀ t, t ≤ cap → (∫ s in (0 : ℝ)..(t : ℝ),m s) ≤ Δ)
    (hnoise : ∀ t, t ≤ cap →
      (∀ s, s ≤ t → ‖shiftPath c x s-R.path s‖ ≤ room) →
      ∀ s, s ≤ t → ‖shiftDriver c w s‖ ≤ b)
    (hlocal : ∀ t, t ≤ cap → ∀ z : MindState (Fin N) n T Λ,
      PhysicalMindState z → ‖z-R.path t‖ ≤ room →
      ‖assembledDrift d (u (c+t)) (q (c+t)) z-
        learningForcing dr (sub_nonneg.mpr c.property.2) R.input R.mode R.path t‖ ≤
        L*‖z-R.path t‖+m t)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*(H-c)) < room) :
    ∀ t, t ≤ cap →
      ‖shiftPath c x t-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*(H-c)) ∧
      ‖shiftPath c x t-R.path t‖ < room := by
  obtain ⟨hy0,hyphys,hyint,hyeq⟩ := hx.shift c
  have hzero : ‖shiftPath c x ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩-
      R.path ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩‖ < room := by
    have hrzero := learningReference_initial R
    change R.path ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩=R.start.val at hrzero
    rw [hy0,hrzero]
    have he := Real.one_le_exp (show 0 ≤ 2*L*(H-c) by
      exact mul_nonneg (mul_nonneg (by norm_num) hL) (sub_nonneg.mpr c.property.2))
    have hm' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(d0+b+Δ) by positivity)
    exact hstart.trans_lt (by nlinarith)
  apply reflectedForcing_corridor_before (sub_nonneg.mpr c.property.2) mindFloor
    _ _ hyint R.integrable (x c) R.start.val (shiftDriver c w) 0 (shiftPath c x) R.path
    hyeq R.equation cap hd0 hb hL hΔ hstart
    (by
      intro t ht hh s hs
      rw [ContinuousMap.zero_apply,sub_zero]
      exact hnoise t ht hh s hs)
    m hm hbudget _ hzero hroom
  intro t ht he
  change ‖assembledDrift d (u (c+t)) (q (c+t))
    (Set.IccExtend (sub_nonneg.mpr c.property.2) (shiftPath c x) t)-
    learningForcing dr (sub_nonneg.mpr c.property.2) R.input R.mode R.path t‖ ≤ _
  rw [Set.IccExtend_val (sub_nonneg.mpr c.property.2) (shiftPath c x) t]
  exact hlocal t ht _ (hyphys t) he

end
end MindFormal
