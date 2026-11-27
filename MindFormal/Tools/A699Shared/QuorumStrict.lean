import MindFormal.Tools.A699Shared.QuorumClock
import MindFormal.Tools.A699Shared.BrownianOrthant
import MindFormal.Tools.A699Shared.ScalarIncrement
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- A finite-horizon quorum of nonnegative-target reflected activities
enters the strict quorum set immediately after a hit before the deadline.
The primitive equations supply the local drift bound; the original joint
Brownian source supplies the stopped orthant recurrence. No independence
of the interacting activities is asserted or needed. -/
theorem quorum_strict_after (hB : BrownianFiltration μ ℱ B) (ν H : ℝ≥0)
    (χ : I → ℝ) (hχ : ∀ i, 0 < χ i)
    (W : I → ℝ≥0 → Ω → ℝ) (hWc : ∀ i ω, Continuous fun t ↦ W i t ω)
    (hWe : ∀ᵐ ω ∂μ, ∀ i t, W i t ω = B i t ω)
    (X : ℝ≥0 → Ω → I → ℝ) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hXa : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (T : ℝ≥0 → Ω → I → ℝ)
    (hT : ∀ᵐ ω ∂μ, ∀ i t, t ≤ H → 0 ≤ T t ω i)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω i) ((continuous_apply i).comp (hXc ω)))
      (restrictScalar H (fun t ↦ χ i * W i t ω) ((hWc i ω).const_mul (χ i)))
      (fun s ↦ ν * (T s.toNNReal ω i - X s.toNNReal ω i)))
    (b : I → ℝ) (m : ℕ) :
    ∀ᵐ ω ∂μ, quorumHit X b m ω < H →
      ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0,
        cappedQuorumHit X b m H ω < t ∧ t < H ∧
        t < cappedQuorumHit X b m H ω + δ ∧
        ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i < X t ω i := by
  let := Fintype.ofFinite I
  let τ := cappedQuorumHit X b m H
  have hτ := isStoppingTime_cappedQuorumHit X hXa hXc b m H
  filter_upwards [stopping_orthant_dominates hB hτ, hx, hT, hWe]
    with ω ho he ht hw hh δ hδ
  have hτH : τ ω < H := by
    apply WithTop.coe_lt_coe.mp
    change (cappedQuorumHit X b m H ω : WithTop ℝ≥0) < H
    rw [coe_cappedQuorumHit]
    exact (min_le_left _ _).trans_lt hh
  have hq := cappedQuorumHit_contact X b m H ω (hXc ω) hh.le
  obtain ⟨s, hsm, hs⟩ := (quorumCount_iff b (X (τ ω) ω) m).mp hq
  have hinc (i : I) := scalar_nnreal_increments H ν (fun t ↦ X t ω i)
    (fun t ↦ χ i * W i t ω) (fun t ↦ T t ω i)
    ((continuous_apply i).comp (hXc ω)) ((hWc i ω).const_mul (χ i)) (he i) (ht i)
  choose K hK using hinc
  have hd : 0 < min δ (H - τ ω) := lt_min hδ (tsub_pos_iff_lt.mpr hτH)
  obtain ⟨u, hu, hud, hbu⟩ := ho χ K hχ (min δ (H - τ ω)) hd
  have huH : τ ω + u < H := by
    have hreal : (u : ℝ) < (H : ℝ) - τ ω := by
      simpa only [NNReal.coe_sub hτH.le] using
        (show (u : ℝ) < (H - τ ω : ℝ≥0) from hud.trans_le (min_le_right _ _))
    change (τ ω : ℝ) + (u : ℝ) < (H : ℝ)
    linarith
  refine ⟨τ ω + u, lt_add_of_pos_right _ hu, huH,
    add_lt_add_of_le_of_lt le_rfl (hud.trans_le (min_le_left _ _)),
    s, hsm, fun i hi ↦ ?_⟩
  have he := hK i (τ ω) (τ ω + u) (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ u from bot_le)) huH.le
  rw [NNReal.coe_add, add_sub_cancel_left, hw i _, hw i _] at he
  have hb := hbu i
  have hh := hs i hi
  nlinarith

end
end MindFormal.A699Shared
