import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false

/-! Exit probabilities and removal of two successive localizations.
The second-stage bound may depend on the first-stage radius. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem exitTime_sq_measure_le {Z : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ Z) (hc : ∀ ω, Continuous fun t ↦ Z t ω) (T R : ℝ≥0) :
    (R : ℝ≥0∞) ^ 2 * μ {ω | exitTime Z R ω ≤ T}
      ≤ ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂μ := by
  have hm : ∀ t, Measurable fun ω ↦ ‖Z t ω‖ₑ := fun t ↦
    ((ha t).mono (ℱ.le t)).measurable.enorm
  have hae := (aemeasurable_iSup_le (μ := μ) hm (.of_forall hc) T).pow_const 2
  have hsub : {ω | exitTime Z R ω ≤ T}
      ⊆ {ω | (R : ℝ≥0∞) ^ 2 ≤ (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2} := by
    intro ω hω
    obtain ⟨s, hs, hR⟩ := (exitTime_le_iff (hc ω) T).mp hω
    refine pow_le_pow_left₀ zero_le (le_trans ?_
      (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖Z t ω‖ₑ) s hs)) 2
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hR
  calc
    _ ≤ (R : ℝ≥0∞) ^ 2 * μ {ω | (R : ℝ≥0∞) ^ 2 ≤
        (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2} := by gcongr
    _ ≤ _ := mul_meas_ge_le_lintegral₀ hae _

omit [Fintype I] in
theorem measure_iInter_zero_of_sq_bound (E : ℕ → Set Ω) {M : ℝ≥0∞} (hM : M < ∞)
    (hb : ∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * μ (E n) ≤ M) : μ (⋂ n, E n) = 0 := by
  have hle : ∀ n : ℕ, (n : ℝ≥0∞) * μ (⋂ n, E n) ≤ M := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc
        (n : ℝ≥0∞) * μ (⋂ n, E n) ≤ (n : ℝ≥0∞) ^ 2 * μ (E n) := by
          gcongr
          · rw [sq]
            exact le_mul_of_one_le_left zero_le (by exact_mod_cast hn)
          · exact Set.iInter_subset E n
        _ ≤ M := hb n
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hne hM.ne
  exact absurd (hle n) (not_le.mpr hn)

omit [Fintype I] in
theorem measure_iInter_zero_of_two_stage (E F : ℕ → Set Ω) {A : ℝ≥0∞}
    (hA : A < ∞) (hF : ∀ R, MeasurableSet (F R))
    (hfirst : ∀ R : ℕ, (R : ℝ≥0∞) ^ 2 * μ (F R) ≤ A)
    (hsecond : ∀ R, ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * μ (E n \ F R) ≤ M) :
    μ (⋂ n, E n) = 0 := by
  have hsub : ∀ R, μ ((⋂ n, E n) \ F R) = 0 := by
    intro R
    obtain ⟨M, hM, hb⟩ := hsecond R
    have hz := measure_iInter_zero_of_sq_bound (fun n ↦ E n \ F R) hM hb
    apply measure_mono_null (t := ⋂ n, E n \ F R) _ hz
    intro ω hω
    exact mem_iInter.mpr fun n ↦ ⟨mem_iInter.mp hω.1 n, hω.2⟩
  have hle : ∀ R, μ (⋂ n, E n) ≤ μ (F R) := by
    intro R
    rw [← measure_inter_add_sdiff (s := ⋂ n, E n) (hF R), hsub R, add_zero]
    exact measure_mono inter_subset_right
  have hbound : ∀ R : ℕ, (R : ℝ≥0∞) ^ 2 * μ (⋂ n, E n) ≤ A := by
    intro R
    calc
      _ ≤ (R : ℝ≥0∞) ^ 2 * μ (F R) := by gcongr 1; exact hle R
      _ ≤ A := hfirst R
  simpa only [iInter_const] using
    measure_iInter_zero_of_sq_bound (fun _ : ℕ ↦ ⋂ n, E n) hA hbound

end
end MindFormal.GroupsWorld
