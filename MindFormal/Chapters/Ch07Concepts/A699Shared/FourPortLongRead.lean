import MindFormal.Chapters.Ch07Concepts.A699Shared.FourPortRecords
import MindFormal.Example.A699Shared.NativeReadHorizon
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {J : Type*} [Fintype J]

theorem battery_hit_long_label (E F : StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (τ H K : ℝ≥0) (hK : τ + H ≤ K) (α : ℝ)
    (k : Fin 4) (level : Fin 3) (j : Fin 4) (i : Fin 6)
    (htest : ¬ (k=2 ∧ level=0)) (hexpect : expectedLabel k level j = some i)
    (ω : Ω) (hprefix : ∀ l,
      selectedClocks allConcepts K α (stateWindow F c K ω) l ≤ (τ + H : ℝ≥0) ↔
      selectedClocks allConcepts (τ + H) α (stateWindow E c (τ + H) ω) l ≤ (τ + H : ℝ≥0))
    (hread : ω ∈ (poolReadSpec (goodLabels k j) (badLabels k j) τ H).event E c (τ + H) α) :
    levelLabel F c K α level ω = some i := by
  have hs := expectedLabel_supported k level j htest
  rw [hexpect] at hs
  have hclock (l : Fin 6) : levelClocks F c K α level ω l ≤ (τ+H : ℝ≥0) ↔
      enabled level l ∧ ω ∈ arrival E c (τ+H) α (allConcepts l) := by
    unfold levelClocks
    split_ifs with hl
    · rw [hprefix l]
      simp only [hl,true_and,selectedClocks,compactFirstHit_horizon_iff]
      rfl
    · simp [hl]
  apply (nativeFirstLabel_some _ _ i).mpr
  have hi := (hclock i).mpr ⟨hs.1,hread.1 _ hs.2.1⟩
  refine ⟨hi.trans (by exact_mod_cast hK),fun l hl ↦ Or.inl (hi.trans_lt ?_)⟩
  apply lt_of_not_ge
  intro hh
  obtain ⟨hen,har⟩ := (hclock l).mp hh
  exact hread.2.1 (allConcepts l) (hs.2.2 l hl hen) har

/-- The early correct parent is retained at every longer native
deadline. The conditional confidence is on the complete preparation
history, uniformly on all known subevents of the acquired entrance. -/
theorem native_long_parent_confidence [MeasurableSpace (Option (Fin 6))]
    [MeasurableSingletonClass (Option (Fin 6))]
    (D : Fin 4 → Calendar 10) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (c τ H K : ℝ≥0) (hK : τ + H ≤ K) (α ε : ℝ)
    (A : Set Ω) (hA : MeasurableSet[G.filtration c] A)
    (hprob : ∀ F : Set Ω, MeasurableSet[G.filtration c] F →
      F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
      1-ε ≤ G.μ.real (F ∩ ⋂ j,
        (poolReadSpec (goodLabels 0 j) (badLabels 0 j) τ H).event
          (((D j).delayed c).experiment (by omega) P e he G hG (c+(τ+H))) c (τ+H) α)/G.μ.real F) :
    ∀ᵐ ω ∂G.μ, ω ∈ A → ∀ j,
      1-ε ≤ conditionalLabels G.μ (G.filtration c)
        (levelLabel (((D j).delayed c).experiment (by omega) P e he G hG (c+K))
          c K α 2) ω (some (parentLabel j)) := by
  let := G.probability
  have hbound (j : Fin 4) : ∀ᵐ ω ∂G.μ, ω ∈ A →
      1-ε ≤ conditionalLabels G.μ (G.filtration c)
        (levelLabel (((D j).delayed c).experiment (by omega) P e he G hG (c+K))
          c K α 2) ω (some (parentLabel j)) := by
    apply conditionalProbability_lower_of_ratio G.μ (G.filtration c) (G.filtration.le c) hA
      ((levelLabel_measurable _ _ _ _ _) (measurableSet_singleton _)) (1-ε)
    intro F hF hFA hFpos
    apply (hprob F hF hFA hFpos).trans
    apply div_le_div_of_nonneg_right _ hFpos.le
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [native_prefix_clocks ((D j).delayed c) P he G hG c (τ+H) K hK α allConcepts]
      with ω hω hFω
    refine ⟨hFω.1,?_⟩
    apply battery_hit_long_label _ _ c τ H K hK α 0 2 j (parentLabel j)
      (by decide) (by simp [expectedLabel]) ω hω
    exact mem_iInter.mp hFω.2 j
  have hall := ae_all_iff.mpr hbound
  filter_upwards [hall] with ω hω hωA j
  exact hω j hωA

end
end MindFormal.A699Shared.FourPort
