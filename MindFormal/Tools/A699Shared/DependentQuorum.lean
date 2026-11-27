import MindFormal.Tools.A699Shared.GuardedPassage
import MindFormal.Tools.A699Shared.CountBounds
import MindFormal.Tools.A699Shared.QuorumClock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration
open scoped NNReal ENNReal

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ [Fintype J] in
theorem global_quorum_count_sandwich (X : ℝ≥0 → Ω → I → ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (b : I → ℝ) (m : ℕ) (H : ℝ≥0) :
    countEvent (fun i ↦ {ω | b i ≤ X H ω i}) m ⊆ {ω | quorumHit X b m ω ≤ H} ∧
      {ω | quorumHit X b m ω ≤ H} ⊆
        countEvent (fun i ↦ {ω | levelHit (fun t ω ↦ X t ω i) (b i) ω ≤ H}) m := by
  constructor
  · intro ω hω
    exact (quorumHit_le_iff X b m ω (hc ω) H).mpr ⟨H, le_rfl, hω⟩
  · intro ω hω
    obtain ⟨t, ht, hq⟩ := (quorumHit_le_iff X b m ω (hc ω) H).mp hω
    change m ≤ (successes _ ω).card
    apply hq.trans
    apply Finset.card_le_card
    intro i hi
    simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (levelHit_le_iff ((continuous_apply i).comp (hc ω)) (b i) H).mpr ⟨t, ht, hi⟩

/-- The dependence-free SF11 quorum enclosure for the original bounded
adapted rows. The lower bound uses actual guarded passages and the fresh
stopped martingale estimate; the upper uses actual individual passages.
No joint Gaussianity or independence of the innovations is assumed. -/
theorem bounded_quorum_guard_bounds (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) {ν : ℝ} (hν : 0 < ν)
    (G d guard need : I → ℝ) (hG : ∀ i, 0 < G i) (hd : ∀ i, 0 < d i)
    (hg : ∀ i, 0 ≤ guard i) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ i, StronglyAdapted ℱ (fun t ω ↦ X t ω i))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (w : Ω → I → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → I → ℝ → ℝ)
    (f : I → J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ i, ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f i j z) ^ 2 ≤ (G i) ^ 2)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω i) ((continuous_apply i).comp (hc ω))) (w ω i)
      (fun s ↦ ν * (T ω i s - (restrictScalar H (fun t ↦ X t ω i)
        ((continuous_apply i).comp (hc ω))).IccExtend H.coe_nonneg s)))
    (hw : ∀ᵐ ω ∂μ, ∀ i, ∀ t : HorizonTime (H : ℝ),
      w ω i t - w ω i ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H (f i) ⟨t, t.property.1⟩ ω)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ t : HorizonTime (H : ℝ), 0 ≤ T ω i t)
    (h0 : ∀ᵐ ω ∂μ, ∀ i, X 0 ω i ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i * Real.exp (-ν * H))
    {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, (1 - keepPrice ν (G i) H (d i)) *
      μ.real {ω | levelHit (fun t ω ↦ X t ω i) (guard i) ω ≤ H}) - ((m : ℝ) - 1)) /
        (Fintype.card I - m + 1 : ℝ) ≤ μ.real {ω | quorumHit X need m ω ≤ H} ∧
    μ.real {ω | quorumHit X need m ω ≤ H} ≤
      min 1 ((∑ i, μ.real {ω | levelHit (fun t ω ↦ X t ω i) (need i) ω ≤ H}) / m) := by
  have hE (i : I) : MeasurableSet {ω | need i ≤ X H ω i} :=
    measurableSet_le measurable_const (((hX i H).mono (ℱ.le H)).measurable)
  have hF (i : I) : MeasurableSet {ω | levelHit (fun t ω ↦ X t ω i) (need i) ω ≤ H} :=
    (ℱ.le H) _ ((isStoppingTime_levelHit (hX i)
      (fun ω ↦ (continuous_apply i).comp (hc ω)) (need i)).measurableSet_le H)
  have hp (i : I) := guarded_passage_lower hB hH hν (hG i) (hd i) (hg i)
    (fun t ω ↦ X t ω i) (hX i) (fun ω ↦ (continuous_apply i).comp (hc ω))
    (fun ω ↦ w ω i) (fun ω ↦ T ω i) (f i) (hf i)
    (hx.mono fun _ h ↦ h i) (hw.mono fun _ h ↦ h i)
    (hT.mono fun _ h ↦ h i) (h0.mono fun _ h ↦ h i) (hmargin i)
  have hs := global_quorum_count_sandwich X hc need m H
  constructor
  · apply le_trans _ ((count_probability_lower μ _ hE hN).trans (measureReal_mono hs.1))
    apply div_le_div_of_nonneg_right
    · exact max_le_max le_rfl (sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hp i) _)
    · have hn : (m : ℝ) ≤ Fintype.card I := by exact_mod_cast hN
      linarith
  · exact (measureReal_mono hs.2).trans (count_probability_upper μ _ hF hm)

end
end MindFormal.A699Shared
