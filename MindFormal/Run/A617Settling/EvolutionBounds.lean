import MindFormal.Run.A617Settling.EvolutionActivity
import MindFormal.Run.A617Settling.EvolutionTrace
import MindFormal.Tools.A617Settling.Excitation
import MindFormal.Tools.A617Settling.Decay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Estimates of the installed physical equations, including residual starts. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_block_lower_OU (G : Evolution N n T Λ) (i : Fin N)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (t : HorizonTime H) :
    scalarOU hH ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ 0 0
      (innovationBlock G i a H) t ≤ activityBlock G i a H t := by
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  apply scalar_same_innovation_order hH _ _ (innovationBlock G i a H) _ _
    (scalarOU_dynamics hH ν 0 (by norm_num : (0 : ℝ) ≤ 0) _)
    (activity_block_dynamics G i ha hH) t
  · rw [scalarOU_initial hH ν 0 (by norm_num : (0 : ℝ) ≤ 0)]
    exact (G.realPath (a + 0)).property.1 i
  · intro s _ hs
    have hleft := Set.IccExtend_val hH
      (scalarOU hH ν 0 0 (innovationBlock G i a H)) s
    have hright := Set.IccExtend_val hH (activityBlock G i a H) s
    change (scalarOU hH ν 0 0 (innovationBlock G i a H)).IccExtend hH s = _ at hleft
    change (activityBlock G i a H).IccExtend hH s = _ at hright
    rw [hleft, hright]
    change G.data.activity.ν * (0 - _) ≤ G.data.activity.ν * (G.target i (a + s) - _)
    apply mul_le_mul_of_nonneg_left _ G.data.activity.ν_pos.le
    linarith [(G.target_bounds i (a + s)).1]

/-- A tube of the actual activity innovation, at any nonnegative cut,
forces the native activity above one on block times [1,4]. The comparison
uses the original changing target; no property of W, values or input is assumed. -/
theorem native_activity_excitation (G : Evolution N n T Λ) (i : Fin N)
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
theorem native_activity_trace_excitation (G : Evolution N n T Λ)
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

theorem native_activity_upper (G : Evolution N n T Λ) (i : Fin N)
    (hν : G.data.activity.ν = 1) (hbound : ∀ t, G.target i t ≤ 1)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) {K : ℝ} (hK : 0 ≤ K)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H,
      |G.driver (a + t).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ K) (t : HorizonTime H) :
    mindActivity (G.state (a + t)) i ≤
      Real.exp (-(t : ℝ)) * mindActivity (G.state a) i + 1 + 2 * K := by
  let x0 := mindActivity (G.state a) i
  have hx0 : 0 ≤ x0 := (G.realPath a).property.1 i
  have hd := activity_block_dynamics G i ha hH
  simp_rw [hν, one_mul] at hd
  have hc := scalar_dissipative_comparison hH (activityBlock G i a H)
    (decayResponse H x0) (innovationBlock G i a H) 0 _ _ hd (decay_dynamics hH hx0)
    t hK (by rw [decay_initial hH]; simpa [activityBlock, x0] using hK)
    (fun s _ ↦ by simpa [innovationBlock] using hnoise s s.property)
    (fun s _ horder ↦ by
      have hx := Set.IccExtend_val hH (activityBlock G i a H) s
      have hy := Set.IccExtend_val hH (decayResponse H x0) s
      change (activityBlock G i a H).IccExtend hH s = _ at hx
      change (decayResponse H x0).IccExtend hH s = _ at hy
      rw [hx, hy]
      linarith only [hbound (a + s), horder])
  have he := (Real.exp_pos (-(t : ℝ))).le
  change mindActivity (G.state (a + t)) i -
    (1 + (x0 - 1) * Real.exp (-(t : ℝ))) ≤ 2 * K at hc
  dsimp only [x0] at hc
  nlinarith only [hc, he]

end
end MindFormal.A617Settling.Evolution
