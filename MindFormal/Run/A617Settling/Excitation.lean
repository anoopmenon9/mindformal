import MindFormal.Run.A617Settling.Activity
import MindFormal.Run.A617Settling.Trace
import MindFormal.Tools.A617Settling.Excitation
set_option linter.style.header false

/-! The positive control event applied to the actual reflected activity
and D4 trace, with the entire endogenous target retained. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A tube of the actual activity innovation, at any nonnegative cut,
forces the native activity above one on block times [1,4]. The comparison
uses the original changing target; no property of W, values or input is assumed. -/
theorem native_activity_excitation (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hν : G.data.activity.ν = 1) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ s ∈ Icc (0 : ℝ) 4,
      |(G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))) - 4 * s| ≤ 1 / 4)
    {t : ℝ} (ht : t ∈ Icc 1 4) :
    1 ≤ mindActivity (G.state (a + t)) i := by
  let q : HorizonTime 4 := ⟨t, by linarith only [ht.1], ht.2⟩
  have hl := four_unit_tube_excites (innovationBlock G i a 4) (by
    intro s
    simpa only [innovationBlock, ContinuousMap.coe_mk, add_zero] using hw s s.property)
    q ht.1
  have hc := activity_block_lower_OU G i ha (by norm_num : (0 : ℝ) ≤ 4) q
  have hν' : (⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ : ℝ≥0) = 1 := by
    exact Subtype.ext hν
  rw [hν'] at hc
  exact hl.trans hc

/-- The same innovation tube simultaneously excites the native activity
and its D4 trace. It imposes no condition on the entering physical state. -/
theorem native_activity_trace_excitation (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) (hν : G.data.activity.ν = 1) (hrate : G.data.rate l = 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ s ∈ Icc (0 : ℝ) 4,
      |(G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))) - 4 * s| ≤ 1 / 4) :
    (∀ t ∈ Icc (1 : ℝ) 4, 1 ≤ mindActivity (G.state (a + t)) i) ∧
      ∀ t ∈ Icc (2 : ℝ) 4,
        1 - Real.exp (-1) ≤ mindTrace (G.state (a + t)) i l := by
  have hx := fun t ht ↦ native_activity_excitation G i hν ha hw (t := t) ht
  refine ⟨hx, fun t ht ↦ trace_excitation G i l hrate ha ?_ ht⟩
  intro u hu
  have ht' : u - a ∈ Icc (1 : ℝ) 4 :=
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hh := hx (u - a) ht'
  simpa only [add_sub_cancel] using hh

end
end MindFormal.A617Settling
