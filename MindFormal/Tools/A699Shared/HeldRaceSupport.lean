import MindFormal.Tools.A699Shared.HeldJointTube
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [DecidableEq I]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : I → ℝ≥0 → Ω → ℝ}

/-- Strictness of the path-swap winning-event inclusion. A computed
control makes the higher target arrive while its lower-target version
does not; every other candidate is held below the bar by its own computed
control. Positive joint original Brownian support preserves all margins.
The conclusion is the unconditioned winning-event probability difference. -/
theorem heldRace_swap_difference_pos (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : I → ℝ) {i j : I} (hT : T j < T i) :
    0 < μ ((sourcePaths hB H) ⁻¹' heldRaceEvent ν G H start α T i \
      (fun ω ↦ sourcePaths hB H ω ∘ Equiv.swap i j) ⁻¹' heldRaceEvent ν G H start α T j) := by
  obtain ⟨v, q, hq, hv0, hvlo, hvhi⟩ :=
    held_separating_control (show (0 : ℝ) < H from hH) hν hs ha hT
  choose c hc0 hc using fun k ↦ held_constant_control ν H hs (T k)
  let V : I → C(HorizonTime (H : ℝ), ℝ) := fun k ↦ if k = i then v else c k
  have hV0 (k : I) : V k ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    dsimp [V]
    split_ifs
    · exact hv0
    · exact hc0 k
  let δ := min q (α - start) / 4
  have hδ : 0 < δ := div_pos (lt_min hq (sub_pos.mpr ha)) (by norm_num)
  have hdq : 2 * δ < q := by
    have := min_le_left q (α - start)
    dsimp [δ]
    linarith
  have hda : start + 2 * δ < α := by
    have := min_le_right q (α - start)
    dsimp [δ]
    linarith
  apply (original_loaded_tube hB hG H V hV0 hδ).trans_le
  apply measure_mono
  intro ω hω
  let w (k : I) := loadedCompactPath G H (sourcePaths hB H ω k)
  have herr (U : ℝ) (k : I) (t : HorizonTime (H : ℝ)) :
      |scalarOU H.coe_nonneg ν U start (w k) t - scalarOU H.coe_nonneg ν U start (V k) t|
        ≤ 2 * δ := by
    apply held_driver_bound H.coe_nonneg ν U hs hδ.le _ _ _ t
    intro s
    rw [loadedCompactPath_zero, hV0, sub_zero, sub_zero]
    exact hω k s
  have hi : heldClock ν G H start α (T i) (sourcePaths hB H ω i) ≤ H := by
    apply (compactFirstHit_horizon_iff H α _).mpr
    refine ⟨⟨H, H.coe_nonneg, le_rfl⟩, ?_⟩
    have hh := (abs_le.mp (herr (T i) i ⟨H, H.coe_nonneg, le_rfl⟩)).1
    simp only [V, ite_true] at hh
    change α ≤ scalarOU H.coe_nonneg ν (T i) start (w i) _
    linarith
  have hother (k : I) (hki : k ≠ i) :
      ¬ heldClock ν G H start α (T k) (sourcePaths hB H ω k) ≤ H := by
    intro hh
    obtain ⟨t, ht⟩ := (compactFirstHit_horizon_iff H α _).mp hh
    have hb := (abs_le.mp (herr (T k) k t)).2
    simp only [V, ite_eq_right hki, hc] at hb
    change α ≤ scalarOU H.coe_nonneg ν (T k) start (w k) t at ht
    linarith
  have hlo : ¬ heldClock ν G H start α (T j) (sourcePaths hB H ω i) ≤ H := by
    intro hh
    obtain ⟨t, ht⟩ := (compactFirstHit_horizon_iff H α _).mp hh
    have hb := (abs_le.mp (herr (T j) i t)).2
    simp only [V, ite_true] at hb
    have hv := hvlo t
    change α ≤ scalarOU H.coe_nonneg ν (T j) start (w i) t at ht
    linarith
  refine ⟨⟨hi, fun k hki ↦ hi.trans_lt (lt_of_not_ge (hother k hki))⟩, ?_⟩
  intro hh
  have h := hh.1
  simp only [Function.comp_apply, Equiv.swap_apply_right] at h
  exact hlo h

end
end MindFormal.A699Shared
