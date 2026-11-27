import MindFormal.Tools.GroupsWorld.SemimartingaleVariation
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Convergence in probability passes through exhausting original localizations.
The observations and limits agree on the same original samples. -/
theorem tendstoInMeasure_of_localizations {Ω E : Type*} [MeasurableSpace Ω]
    [EDist E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : ℕ → Ω → E) (g : Ω → E) (fk : ℕ → ℕ → Ω → E) (gk : ℕ → Ω → E)
    (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (exhaust : ∀ᵐ ω ∂μ, ∃ K, ∀ k ≥ K, ω ∈ A k)
    (ident : ∀ k, ∀ᵐ ω ∂μ, ω ∈ A k → (∀ n, f n ω = fk k n ω) ∧ g ω = gk k ω)
    (localLimit : ∀ k, TendstoInMeasure μ (fk k) atTop (gk k)) :
    TendstoInMeasure μ f atTop g := by
  classical
  let X : ℕ → Ω → ℝ := fun k ↦ (A k)ᶜ.indicator (fun _ ↦ 1)
  have hx : TendstoInMeasure μ X atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro k
      exact (measurable_const.indicator (hA k).compl).aestronglyMeasurable
    · filter_upwards [exhaust] with ω ⟨K, hK⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with k hk
      simp only [X, indicator_of_notMem (show ω ∉ (A k)ᶜ from fun hn ↦ hn (hK k hk))]
  have hbad : Tendsto (fun k ↦ μ (A k)ᶜ) atTop (𝓝 0) := by
    convert hx 1 (by simp) using 1
    funext k
    congr 1
    ext ω
    by_cases hω : ω ∈ A k <;> simp [X, hω, edist_dist]
  intro ε hε
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ ↦ ha.trans_le bot_le
  · intro δ hδ
    have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    obtain ⟨k, hk⟩ := (hbad.eventually (gt_mem_nhds hhalf)).exists
    filter_upwards [(localLimit k ε hε).eventually (gt_mem_nhds hhalf)] with n hn
    have hs : {ω | ε ≤ edist (f n ω) (g ω)} ≤ᵐ[μ]
        (A k)ᶜ ∪ {ω | ε ≤ edist (fk k n ω) (gk k ω)} := by
      filter_upwards [ident k] with ω hi hω
      by_cases hm : ω ∈ A k
      · exact Or.inr (by
          change ε ≤ edist (fk k n ω) (gk k ω)
          rwa [← (hi hm).1 n, ← (hi hm).2])
      · exact Or.inl hm
    calc
      _ ≤ μ ((A k)ᶜ ∪ {ω | ε ≤ edist (fk k n ω) (gk k ω)}) := measure_mono_ae hs
      _ ≤ μ (A k)ᶜ + μ {ω | ε ≤ edist (fk k n ω) (gk k ω)} := measure_union_le _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hk hn
      _ = δ := ENNReal.add_halves δ

end
end MindFormal.CountableScopeRepair
