import MindFormal.Run.PhysicalNonexplosion
import MindFormal.Tools.IntegralShift
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- The full physical I/II/III/D4 solution, including the ordinary activity
floor and every signed coordinate, satisfies the same equation after a cut.
The input and pulse are translated actual paths, and the driver is the
actual increment. This is a pathwise equation identity, not yet the
identification of an endogenous residual group or a Markov assertion. -/
theorem PhysicalFixedSolution.shift {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} {hH : 0 ≤ H}
    {d : MindDriftData C n T Λ} {u q : ℝ → C → ℝ}
    {start : MindState C n T Λ} {w x : C(HorizonTime H, MindState C n T Λ)}
    (hx : PhysicalFixedSolution hH d u q start w x) (c : HorizonTime H) :
    PhysicalFixedSolution (sub_nonneg.mpr c.property.2) d
      (fun t ↦ u (c + t)) (fun t ↦ q (c + t)) (x c) (shiftDriver c w) (shiftPath c x) := by
  let hc := sub_nonneg.mpr c.property.2
  have hzero : shiftTime c ⟨0, le_rfl, hc⟩ = c := by
    apply Subtype.ext
    exact add_zero _
  refine ⟨by change x (shiftTime c _) = x c; rw [hzero],
    fun t ↦ hx.2.1 (shiftTime c t), ?_⟩
  obtain ⟨hi, he⟩ := hx.2.2
  let b := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let bs := fun t ↦ assembledDrift d (u (c + t)) (q (c + t))
    ((shiftPath c x).IccExtend hc t)
  have heq : EqOn (fun t ↦ b (c + t)) bs (Icc 0 (H - c)) := by
    intro t ht
    have hct : (c : ℝ) + t ∈ Icc 0 H :=
      ⟨add_nonneg c.property.1 ht.1, by linarith [c.property.2, ht.2]⟩
    change assembledDrift d _ _ (x.IccExtend hH (c + t)) =
      assembledDrift d _ _ ((shiftPath c x).IccExtend hc t)
    rw [show x.IccExtend hH (c + t) = x ⟨c + t, hct⟩ from
      Set.IccExtend_val hH x ⟨c + t, hct⟩,
      show (shiftPath c x).IccExtend hc t = shiftPath c x ⟨t, ht⟩ from
      Set.IccExtend_val hc (shiftPath c x) ⟨t, ht⟩]
    rfl
  have his := forcing_shift_integrable hH c b hi
  have hib : IntervalIntegrable bs volume 0 (H - c) := his.congr (by
    intro t ht
    rw [uIoc_of_le hc] at ht
    exact heq ⟨ht.1.le, ht.2⟩)
  refine ⟨hib, ?_⟩
  have hs := reflectedForcing_shift hH c mindFloor b hi start w
  rw [he] at hs
  exact (reflectedForcing_congr_on hc mindFloor _ _ his hib (x c)
    (shiftDriver c w) heq).symm.trans hs

end
end MindFormal
