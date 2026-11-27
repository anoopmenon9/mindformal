import MindFormal.Tools.A699Shared.HeldRaceOrder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- Every label has positive unconditioned winning probability in a
finite held race with positive noise/deadline and a subthreshold start.
The winning tube and all rival controls are constructed, not supplied. -/
theorem heldRaceProbability_pos {n : ℕ} {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 < heldRaceProbability hB ν G H start α T i := by
  obtain ⟨v, q, hq, hv0, _, hvhi⟩ := held_separating_control
    (show (0 : ℝ) < H from hH) hν hs ha (show T i - 1 < T i by linarith)
  choose c hc0 hc using fun k ↦ held_constant_control ν H hs (T k)
  let V : Fin (n + 1) → C(HorizonTime (H : ℝ), ℝ) := fun k ↦ if k = i then v else c k
  have hV0 (k) : V k ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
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
  have hp : 0 < μ ((sourcePaths hB H) ⁻¹' heldRaceEvent ν G H start α T i) := by
    apply (original_loaded_tube hB hG H V hV0 hδ).trans_le
    apply measure_mono
    intro ω hω
    let w (k) := loadedCompactPath G H (sourcePaths hB H ω k)
    have herr (k) (t : HorizonTime (H : ℝ)) :
        |scalarOU H.coe_nonneg ν (T k) start (w k) t -
          scalarOU H.coe_nonneg ν (T k) start (V k) t| ≤ 2 * δ := by
      apply held_driver_bound H.coe_nonneg ν (T k) hs hδ.le _ _ _ t
      intro s
      rw [loadedCompactPath_zero, hV0, sub_zero, sub_zero]
      exact hω k s
    have hi : heldClock ν G H start α (T i) (sourcePaths hB H ω i) ≤ H := by
      apply (compactFirstHit_horizon_iff H α _).mpr
      refine ⟨⟨H, H.coe_nonneg, le_rfl⟩, ?_⟩
      have hh := (abs_le.mp (herr i ⟨H, H.coe_nonneg, le_rfl⟩)).1
      simp only [V, ite_true] at hh
      change α ≤ scalarOU H.coe_nonneg ν (T i) start (w i) _
      linarith
    refine ⟨hi, fun k hki ↦ hi.trans_lt (lt_of_not_ge ?_)⟩
    intro hh
    obtain ⟨t, ht⟩ := (compactFirstHit_horizon_iff H α _).mp hh
    have hb := (abs_le.mp (herr k t)).2
    simp only [V, ite_eq_right hki, hc] at hb
    change α ≤ scalarOU H.coe_nonneg ν (T k) start (w k) t at ht
    linarith
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

/-- The printed binary bias, with a strictly positive denominator
derived from original Brownian support. Its positive, zero and negative
signs are exactly the evaluated target difference's signs. No free feature
encoding is claimed: an affine decision boundary can be substituted only
after the native preparation establishes that affine target difference. -/
theorem held_binary_bias {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : Fin 2 → ℝ) :
    let p := heldRaceProbability hB ν G H start α T
    let b := 2 * p 1 / (p 0 + p 1) - 1
    0 < p 0 + p 1 ∧ (0 < b ↔ T 0 < T 1) ∧
      (b = 0 ↔ T 0 = T 1) ∧ (b < 0 ↔ T 1 < T 0) := by
  intro p b
  have h0 := heldRaceProbability_pos hB hν hG hH hs ha T 0
  have h1 := heldRaceProbability_pos hB hν hG hH hs ha T 1
  have hd : 0 < p 0 + p 1 := add_pos h0 h1
  have he : b = (p 1 - p 0) / (p 0 + p 1) := by dsimp [b]; field_simp; ring
  have ho := held_race_order hB hν hG hH hs ha T 0 1
  have hr := held_race_order hB hν hG hH hs ha T 1 0
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [he, div_pos_iff_of_pos_right hd, sub_pos]
    exact ho.2.1
  · rw [he, div_eq_zero_iff, or_iff_left hd.ne', sub_eq_zero, eq_comm]
    exact ho.2.2
  · rw [he, div_lt_iff₀ hd, zero_mul, sub_neg]
    exact hr.2.1

end
end MindFormal.A699Shared
