import MindFormal.Run.A922BlockTail.BlockCertificate
set_option linter.style.header false
set_option linter.style.longLine false

/-! The actual emitted errors before thirty-two consecutive correct choices,
with the stopping tail at the block chance. The block certificates at the
block starts give the chance that the next 32 choices are all correct from
every unresolved history; a history whose responses have stopped is counted
as resolved, and emits no further error. -/

namespace MindFormal.A922BlockTail
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open A881NativeLaw A909EvocationLaws A897NativeProbability
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

omit [Fintype J] in
theorem reached_antitone {k i : ℕ} {ω : Ω} (h : ω ∈ reached E a (k + i)) : ω ∈ reached E a k :=
  lt_of_le_of_lt (trialStart_mono E.observed a (Nat.le_add_right k i) ω) h

theorem refChance_le_one {answer : Ω → ℕ → Fin (N a)} (T : BlockCertificate E a answer 0) :
    T.refChance ≤ 1 := by
  have hsub : (univ : Set Ω) ⊆ (criterionFinished (correct E.observed a answer) 32 0)ᶜ ∩
      {ω | trialStart E.observed a 0 ω < ⊤} := by
    intro ω _
    refine ⟨fun ⟨r, hr, hw, _⟩ ↦ by omega, ?_⟩
    change (0 : WithTop ℝ≥0) < ⊤
    exact WithTop.coe_lt_top 0
  have h := T.ref_chance univ MeasurableSet.univ hsub
  rw [probReal_univ, mul_one] at h
  exact h.trans (measureReal_le_one)

/-- **The block chance of the actual choices**, stopped histories resolved,
at every block start. -/
theorem resolved_block_chance {answer : Ω → ℕ → Fin (N a)} (hk : AnswerKnown E.observed a answer)
    (T : ∀ j, BlockCertificate E a answer (32 * j)) (q : ℝ≥0)
    (hq : ∀ j, (q : ℝ) ≤ (T j).refChance - (T j).failure) (hq₁ : q ≤ 1) :
    BlockChance μ (resolvedChoice E a answer) 32 q := by
  intro j
  set k := 32 * j with hkdef
  have hC := resolvedChoice_measurable E a hk
  let F' := criterionFinished (resolvedChoice E a answer) 32
  let S := (F' k)ᶜ
  have hS : MeasurableSet[trialFiltration E.observed a k] S :=
    (criterionFinished_measurable (trialFiltration E.observed a) _ hC 32 k).compl
  have hR := reached_measurable E a k
  let S₁ := S ∩ reached E a k
  have hfin : criterionFinished (correct E.observed a answer) 32 k ⊆ F' k := by
    rintro ω ⟨r, hr, hw, hc⟩
    exact ⟨r, hr, hw, fun j ↦ Or.inl (hc j)⟩
  have hS₁ : S₁ ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤} :=
    fun ω hω ↦ ⟨fun hf ↦ hω.1 (hfin hf), hω.2⟩
  have hstep := (T j).block_step (hS.inter hR) hS₁
  have hreal : (q : ℝ) * μ.real S₁ ≤ μ.real (S₁ ∩ blockCorrect E a answer k) :=
    (mul_le_mul_of_nonneg_right (hq j) measureReal_nonneg).trans hstep
  have hen : (q : ℝ≥0∞) * μ S₁ ≤ μ (S₁ ∩ blockCorrect E a answer k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S₁),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (S₁ ∩ blockCorrect E a answer k)),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul q.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  have hfinish : ∀ ω, (∀ i < 32, ω ∈ resolvedChoice E a answer (k + i)) → ω ∈ F' (k + 32) :=
    fun ω h ↦ ⟨k + 32, le_rfl, by omega, fun i ↦ by
      simpa only [Nat.add_sub_cancel] using h i.val i.isLt⟩
  have hsub : (S₁ ∩ blockCorrect E a answer k) ∪ (S \ reached E a k) ⊆ S ∩ F' (k + 32) := by
    rintro ω (⟨⟨hs, -⟩, hb⟩ | ⟨hs, hn⟩)
    · exact ⟨hs, hfinish ω fun i hi ↦ Or.inl (hb i hi)⟩
    · exact ⟨hs, hfinish ω fun i _ ↦ Or.inr fun hr ↦ hn (reached_antitone E a hr)⟩
  have hdisj : Disjoint (S₁ ∩ blockCorrect E a answer k) (S \ reached E a k) := by
    rw [disjoint_left]
    rintro ω ⟨⟨-, hr⟩, -⟩ ⟨-, hn⟩
    exact hn hr
  have hSm : MeasurableSet S := (trialFiltration E.observed a).le k _ hS
  have hRm : MeasurableSet (reached E a k) := (trialFiltration E.observed a).le k _ hR
  calc (q : ℝ≥0∞) * μ (F' (32 * j))ᶜ = (q : ℝ≥0∞) * μ S₁ + (q : ℝ≥0∞) * μ (S \ reached E a k) := by
        rw [← mul_add, measure_inter_add_sdiff S hRm]
    _ ≤ μ (S₁ ∩ blockCorrect E a answer k) + 1 * μ (S \ reached E a k) := by
        gcongr; exact_mod_cast hq₁
    _ = μ ((S₁ ∩ blockCorrect E a answer k) ∪ (S \ reached E a k)) := by
        rw [one_mul, measure_union hdisj (hSm.diff hRm)]
    _ ≤ μ (S ∩ F' (k + 32)) := measure_mono hsub
    _ = _ := rfl

/-- **The stopped error expectation at the block chance.** Its emitted
errors are integrable; almost surely the criterion is reached unless the
responses stop; and its mean exceeds the first `32 m` choices' mean by at
most the IL5.3 tail `32 (1 - q)^m / q`. -/
theorem block_stopped_tail {answer : Ω → ℕ → Fin (N a)} (hk : AnswerKnown E.observed a answer)
    (T : ∀ j, BlockCertificate E a answer (32 * j)) (q : ℝ≥0) (hq₀ : 0 < q)
    (hq : ∀ j, (q : ℝ) ≤ (T j).refChance - (T j).failure) (m : ℕ) :
    (∀ᵐ ω ∂μ, (∃ k, ω ∈ criterionFinished (correct E.observed a answer) 32 k) ∨
      ∃ k, actTime E.observed a k ω = ⊤) ∧
    (∀ᵐ ω ∂μ, stoppedErrors E a answer ω ≠ ∞) ∧
    Integrable (fun ω ↦ (stoppedErrors E a answer ω).toReal) μ ∧
    (∫ ω, actualPrefix E a answer (32 * m) ω ∂μ) ≤
      (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) ∧
    (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) ≤
      (∫ ω, actualPrefix E a answer (32 * m) ω ∂μ) +
        32 * (1 - (q : ℝ)) ^ m / (q : ℝ) := by
  have hq₁ : q ≤ 1 := by
    have h0 := hq 0
    have hT0 : (T 0).refChance ≤ 1 := refChance_le_one E a (T 0)
    have hf : 0 ≤ (T 0).failure := add_nonneg (T 0).ε_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hq1 : (q : ℝ) ≤ 1 := by linarith
    exact_mod_cast hq1
  have ha := answer_measurable E.observed a hk
  have hC := resolvedChoice_measurable E a hk
  have hW := allNativeWrong_measurable E.observed a answer ha
  have hb := resolved_block_chance E a hk T q hq hq₁
  have hfin := block_finishes_ae (μ := μ) (trialFiltration E.observed a) _ hC 32 q hq₀ hq₁ hb
  obtain ⟨hne, hint⟩ := block_wrong_integrable (μ := μ) (trialFiltration E.observed a) _ _ hC hW
    32 (by decide) q hq₀ hq₁ hb
  have hmean := block_wrong_mean_interval (μ := μ) (trialFiltration E.observed a) _ _ hC hW
    32 (by decide) q hq₀ hq₁ hb m
  have htail : ∀ ω, emittedWrongTail (resolvedChoice E a answer) (wrong E.observed a answer) 32 0 ω =
      stoppedErrors E a answer ω := resolved_tail E a answer 0
  have hpre : ∀ ω, emittedWrongPrefix (resolvedChoice E a answer) (wrong E.observed a answer) 32 (32 * m) ω =
      actualPrefix E a answer (32 * m) ω := resolved_prefix E a answer _
  simp only [htail, hpre] at hne hint hmean
  push_cast at hmean
  refine ⟨?_, hne, hint, hmean.1, hmean.2⟩
  filter_upwards [hfin] with ω ⟨k, r, hr, hw, hc⟩
  by_cases hall : ∀ j : Fin 32, ω ∈ correct E.observed a answer (r - 32 + j.val)
  · exact Or.inl ⟨k, r, hr, hw, hall⟩
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    rcases hc j with h | h
    · exact absurd h hj
    · right
      have hn : ¬ trialStart E.observed a (r - 32 + j.val) ω < ⊤ := h
      have hne0 : r - 32 + j.val ≠ 0 := fun h0 ↦ hn (by
        rw [h0]; exact WithTop.coe_lt_top 0)
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hne0
      rw [hi] at hn
      exact ⟨i, not_lt_top_iff.mp hn⟩

end
end MindFormal.A922BlockTail
