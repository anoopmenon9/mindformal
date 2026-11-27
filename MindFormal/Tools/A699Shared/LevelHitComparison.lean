import MindFormal.Tools.A699Shared.GlobalScalar
import MindFormal.Tools.A699Shared.StoppedLevelRange
import Mathlib.Topology.Order.DenselyOrdered
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Order only before the middle path's first closed hit orders the first
hits. Continuity supplies contact at the upper comparison's limiting
endpoint. No path ordering after awareness is needed. -/
theorem levelHit_bracket_of_before {Ω : Type*} (X L U : ℝ≥0 → Ω → ℝ)
    (α : ℝ) (ω : Ω) (hX : Continuous fun t ↦ X t ω)
    (hL : Continuous fun t ↦ L t ω) (hU : Continuous fun t ↦ U t ω)
    (hX0 : X 0 ω ≤ α) (hL0 : L 0 ω ≤ α) (hU0 : X 0 ω ≤ U 0 ω)
    (hbefore : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < levelHit X α ω →
      L t ω ≤ X t ω ∧ X t ω ≤ U t ω) :
    levelHit U α ω ≤ levelHit X α ω ∧ levelHit X α ω ≤ levelHit L α ω := by
  constructor
  · by_cases ht : levelHit X α ω = ⊤
    · rw [ht]
      exact le_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    have hc := levelHit_contact hX hX0 ht.symm
    have hle : X t ω ≤ U t ω := by
      by_cases ht0 : t = 0
      · simpa only [ht0] using hU0
      have hpos : 0 < t := bot_lt_iff_ne_bot.mpr ht0
      have hs : Iio t ⊆ {s | X s ω ≤ U s ω} := by
        intro s hs
        apply (hbefore s ?_).2
        rw [← ht]
        exact WithTop.coe_lt_coe.mpr hs
      have hm : t ∈ closure (Iio t) := by
        rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, hpos⟩)]
        exact le_refl t
      exact (closure_minimal hs (isClosed_le hX hU)) hm
    rw [← ht]
    exact (levelHit_le_iff hU α t).mpr ⟨t, le_rfl, hc.ge.trans hle⟩
  · by_contra hn
    have hlt : levelHit L α ω < levelHit X α ω := lt_of_not_ge hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hc := levelHit_contact hL hL0 ht.symm
    have hb := (hbefore t (by rwa [ht])).1
    have hh : levelHit X α ω ≤ t :=
      (levelHit_le_iff hX α t).mpr ⟨t, le_rfl, hc.ge.trans hb⟩
    rw [ht] at hh
    exact (not_le_of_gt hlt) hh

set_option maxHeartbeats 1000000 in
-- Two compact comparisons retain the same dependent driver restriction.
/-- Same-driver OU barriers for a full scalar equation with an arbitrary
time-varying target. Only its actual pre-hit target envelope is used.
The comparison paths are the constructed global reflected solvers. -/
theorem global_scalar_target_bracket (ν : ℝ≥0) (lo hi α x₀ : ℝ)
    (hx₀ : 0 ≤ x₀) (hxα : x₀ ≤ α) (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (X target : ℝ≥0 → ℝ) (hX : Continuous X) (hX0 : X 0 = x₀)
    (hx : ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg (restrictScalar H X hX)
      (restrictScalar H w hw) (fun s ↦ ν * (target s.toNNReal - X s.toNNReal)))
    (hT : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < levelHit (fun s (_ : Unit) ↦ X s) α () →
      lo ≤ target t ∧ target t ≤ hi) :
    levelHit (fun t (_ : Unit) ↦ globalScalar ν hi x₀ w hw t) α () ≤
        levelHit (fun t (_ : Unit) ↦ X t) α () ∧
      levelHit (fun t (_ : Unit) ↦ X t) α () ≤
        levelHit (fun t (_ : Unit) ↦ globalScalar ν lo x₀ w hw t) α () := by
  let L := globalScalar ν lo x₀ w hw
  let U := globalScalar ν hi x₀ w hw
  have hL := globalScalar_continuous ν lo hx₀ w hw
  have hU := globalScalar_continuous ν hi hx₀ w hw
  have hL0 : L 0 = x₀ := globalScalar_zero ν lo hx₀ w hw
  have hU0 : U 0 = x₀ := globalScalar_zero ν hi hx₀ w hw
  apply levelHit_bracket_of_before (fun t (_ : Unit) ↦ X t)
    (fun t (_ : Unit) ↦ L t) (fun t (_ : Unit) ↦ U t) α () hX hL hU
    (hX0.trans_le hxα) (hL0.trans_le hxα) (by rw [hX0, hU0])
  intro t ht
  have hlo := globalScalar_dynamics ν lo hx₀ w hw t
  have hhi := globalScalar_dynamics ν hi hx₀ w hw t
  have henv (s : HorizonTime (t : ℝ)) : lo ≤ target s.val.toNNReal ∧
      target s.val.toNNReal ≤ hi := by
    apply hT
    apply lt_of_le_of_lt _ ht
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr s.property.2)
  constructor
  · have h := scalar_same_innovation_order t.coe_nonneg
      (restrictScalar t L hL) (restrictScalar t X hX) (restrictScalar t w hw)
      _ _ hlo (hx t) ⟨t, t.coe_nonneg, le_rfl⟩ ?_ ?_
    · simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using h
    · simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero, hX0, hL0,
        le_refl]
    · intro s _ hrev
      change X s.val.toNNReal ≤ L s.val.toNNReal at hrev
      change (ν : ℝ) * (lo - L s.val.toNNReal) ≤
        ν * (target s.val.toNNReal - X s.val.toNNReal)
      exact mul_le_mul_of_nonneg_left (by linarith [(henv s).1]) ν.coe_nonneg
  · have h := scalar_same_innovation_order t.coe_nonneg
      (restrictScalar t X hX) (restrictScalar t U hU) (restrictScalar t w hw)
      _ _ (hx t) hhi ⟨t, t.coe_nonneg, le_rfl⟩ ?_ ?_
    · simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using h
    · simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero, hX0, hU0,
        le_refl]
    · intro s _ hrev
      change U s.val.toNNReal ≤ X s.val.toNNReal at hrev
      change (ν : ℝ) * (target s.val.toNNReal - X s.val.toNNReal) ≤
        ν * (hi - U s.val.toNNReal)
      exact mul_le_mul_of_nonneg_left (by linarith [(henv s).2]) ν.coe_nonneg

end
end MindFormal.A699Shared
