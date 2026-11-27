import MindFormal.Tools.A617Settling.IndependentDensity
set_option linter.style.header false

/-! A nonzero forecast coefficient gives finite gain-level sections in
each independently noisy value. This is a density argument, not a frozen
physical coefficient assumption. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

def gainPair (u f v w : ℝ) : ℝ :=
  1 + (Saturation.ratio ((u + f * v)^2) + Saturation.ratio ((u + f * w)^2)) / 4

theorem gainPair_level_countable (u f w a : ℝ) (hf : f ≠ 0) :
    ({v : ℝ | gainPair u f v w = a} : Set ℝ).Countable := by
  by_cases he : ({v : ℝ | gainPair u f v w = a} : Set ℝ).Nonempty
  · obtain ⟨z, hz⟩ := he
    apply (Set.toFinite ({z, -2 * u / f - z} : Set ℝ)).countable.mono
    intro v hv
    have heq : Saturation.ratio ((u + f * v)^2) =
        Saturation.ratio ((u + f * z)^2) := by
      change gainPair u f v w = a at hv
      change gainPair u f z w = a at hz
      dsimp only [gainPair] at hv hz
      linarith only [hv, hz]
    have hs : (u + f * v)^2 = (u + f * z)^2 :=
      Saturation.ratio_strictMono.injOn
        (Set.mem_Ici.mpr (sq_nonneg (u + f * v)))
        (Set.mem_Ici.mpr (sq_nonneg (u + f * z))) heq
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with h | h
    · exact mem_insert_iff.mpr (Or.inl (mul_left_cancel₀ hf (add_left_cancel h)))
    · apply mem_insert_iff.mpr
      right
      apply mem_singleton_iff.mpr
      apply (mul_right_injective₀ hf)
      field_simp
      nlinarith only [h]
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact countable_empty

theorem independent_countable_sections_null {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) [NullSingletonClass (μ.map Y)]
    (E : Set (S × ℝ)) (hE : MeasurableSet E)
    (hc : ∀ s, {y : ℝ | (s,y) ∈ E}.Countable) :
    μ {ω | (X ω,Y ω) ∈ E} = 0 := by
  have hp : ((μ.map X).prod (μ.map Y)) E = 0 := by
    apply Measure.measure_prod_null_of_ae_null hE
    exact Eventually.of_forall fun s ↦ (hc s).measure_zero _
  rw [← hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.map_apply (hX.prodMk hY) hE] at hp
  exact hp

end
end MindFormal.A617Settling
