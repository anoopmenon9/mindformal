import MindFormal.Run.A617Settling.EvolutionBounds
set_option linter.style.header false

namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_rising_lower (G : Evolution N n T Λ) (i : Fin N)
    (hν : G.data.activity.ν = 1) {a c δ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hw : ∀ s ∈ Icc (0 : ℝ) 4,
      |(G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))) - c * s| ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) :
    c * (1 - Real.exp (-t)) - 2 * δ ≤ mindActivity (G.state (a + t)) i := by
  let q : HorizonTime 4 := ⟨t, ht⟩
  have hl := rising_tube_lower (by norm_num : (0 : ℝ) ≤ 4) hc (by norm_num : (0 : ℝ) ≤ 0)
    hδ (innovationBlock G i a 4) (by
      intro s
      simpa only [innovationBlock, ContinuousMap.coe_mk, add_zero] using hw s s.property) q
  have he : (⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ : ℝ≥0) = 1 := Subtype.ext hν
  have hh := activity_block_lower_OU G i ha (by norm_num : (0 : ℝ) ≤ 4) q
  rw [he] at hh
  exact hl.trans hh

end
end MindFormal.A617Settling.Evolution
