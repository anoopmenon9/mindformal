import MindFormal.Example.ChoicePreparations.AwarenessLaw

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The distance from the maximal zero-start target convolution to bar one. -/
def gap (H : ℝ≥0) : ℝ := (1 + Real.exp (-(H : ℝ))) / 2

theorem gap_pos (H : ℝ≥0) : 0 < gap H := by
  unfold gap
  positivity

set_option maxHeartbeats 800000 in
-- The coefficient identities reduce through the canonical-presence own-run adapter.
/-- Every complete target, with the entire evolving pool, has the
source's deterministic convolution upper bound. -/
theorem convolution_bound (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (z : Ω) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experiment ε hε G hG H).supportHistory z).targetConv i t ≤
      (1 - Real.exp (-t)) / 2 := by
  let R := (experiment ε hε G hG H).supportHistory z
  have hν : R.data.activity.ν = 1 := by change (data.ν : ℝ) = 1; norm_num [data]
  have hg : 1 - R.data.activity.g = 1/2 := by
    change 1 - (data.g : ℝ) = 1/2
    norm_num [data]
  have hs : mindActivity (R.state 0) i = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hm := expConv_mono (ν := (1 : ℝ)) (x₀ := (0 : ℝ)) (x₀' := (0 : ℝ))
    (T := R.target i) (T' := fun _ ↦ (1/2 : ℝ)) (by norm_num) ht le_rfl
    (R.target_integrable i ht) intervalIntegrable_const
    (fun s _ ↦ by simpa only [hg] using (R.target_bounds i s).2.le)
  change R.targetConv i t ≤ _
  unfold PhysicalGlobalData.targetConv
  rw [hν, hs]
  refine hm.trans_eq ?_
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have hk := expKernel_integral (ν := (1:ℝ)) (by norm_num) t
  norm_num only [neg_mul, one_mul, mul_zero, zero_add] at hk ⊢
  rw [hk]
  ring

/-- Awareness of either content at any time through H, on the original run. -/
def awarenessEvent (E : StateExperiment Ω 2 2 Unit Unit Coord) (H : ℝ≥0) : Set Ω :=
  {z | ∃ t ∈ Icc (0 : ℝ) H, ∃ i, 1 ≤ (E.supportHistory z).x t i}

set_option maxHeartbeats 800000 in
-- Compact maxima keep the source's inclusive threshold event and exact constant.
/-- If awareness occurs, one of the two own activity innovations has
an absolute excursion of at least Δ_H/2. Reflection is already paid by
the proved factor two in the physical activity comparison. -/
theorem awareness_requires_excursion (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    awarenessEvent (experiment ε hε G hG H) H ≤ᵐ[G.μ]
      ⋃ i : Fin 2, {z | ∃ t ≤ H, gap H / 2 ≤
        |(experiment ε hε G hG H).ownPath t z (.inr (.inl i))|} := by
  let E := experiment ε hε G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with z hgood hz
  obtain ⟨t, ht, i, hi⟩ := hz
  let R := E.supportHistory z
  have hc : Continuous (fun s : ℝ≥0 ↦ |E.ownPath s z (.inr (.inl i))|) :=
    ((continuous_apply _).comp hgood.1).abs
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ≥0) ≤ H from bot_le)) hc.continuousOn
  have hx := R.activity_near_targetConv i (t1 := (H : ℝ))
    (ϖ := |E.ownPath s z (.inr (.inl i))|) (by
      intro u hu
      rw [E.own_driver_eq hgood]
      exact hm ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩) t ht
  have hb := convolution_bound ε hε G hG H z i ht.1
  have he : Real.exp (-(H : ℝ)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (neg_le_neg ht.2)
  apply mem_iUnion.mpr
  refine ⟨i,s,hs.2,?_⟩
  have hu := (abs_le.mp hx).2
  change 1 ≤ mindActivity (R.state t) i at hi
  unfold gap
  dsimp only [E, R] at hu hi
  linarith

/-- Equation (11): the simultaneous awareness probability has exactly
the source's two-coordinate maximal-inequality bill, capped at one. -/
theorem awareness_probability (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    G.μ.real (awarenessEvent (experiment ε hε G hG H) H) ≤
      min 1 (4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H))) := by
  let E := experiment ε hε G hG H
  let := G.probability
  apply le_min measureReal_le_one
  have htail (i : Fin 2) : G.μ.real {z | ∃ t ≤ H, gap H / 2 ≤
      |E.ownPath t z (.inr (.inl i))|} ≤
      2 * Real.exp (-(gap H / 2)^2 / (2 * (ε^2 * H))) :=
    E.own_tail (.inr (.inl i)) hε
      (fun _ _ ↦ by change (∑ j, loading ε (.inr (.inl i)) j ^ 2) ≤ ε^2; simp [loading])
      H (div_pos (gap_pos H) (by norm_num))
  have hsub := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (awareness_requires_excursion ε hε G hG H))
  have hsum := (measureReal_iUnion_fintype_le
    (fun i : Fin 2 ↦ {z | ∃ t ≤ H, gap H / 2 ≤ |E.ownPath t z (.inr (.inl i))|})).trans
      (Finset.sum_le_sum (fun i _ ↦ htail i))
  have he : -(gap H / 2)^2 / (2 * (ε^2 * H)) = -(gap H)^2 / (8 * ε^2 * H) := by ring
  have hh := hsub.trans hsum
  simp only [Fin.sum_univ_two, he] at hh
  change G.μ.real (awarenessEvent E H) ≤ _ at hh
  change G.μ.real (awarenessEvent E H) ≤ _
  linarith only [hh]

/-- Equation (12) is event subtraction on one probability space.
Neither the action event nor the awareness event is declared independent. -/
theorem joint_probability (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    let A := {z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)}
    max 0 (hitProbability H - 4 * Real.exp (-(gap H)^2 / (8 * ε^2 * H))) ≤
      G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ∧
    G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ≤ hitProbability H := by
  intro A
  let := G.probability
  have ha : G.μ.real A = hitProbability H := first_action_law ε hε G hG hH
  have hb := (awareness_probability ε hε G hG H).trans (min_le_right _ _)
  constructor
  · apply max_le measureReal_nonneg
    have hs := le_measureReal_sdiff (μ := G.μ) (s₁ := A)
      (s₂ := awarenessEvent (experiment ε hε G hG H) H)
    linarith
  · rw [← ha]
    exact measureReal_mono sdiff_subset

end
end MindFormal.ChoicePreparations.Awareness
