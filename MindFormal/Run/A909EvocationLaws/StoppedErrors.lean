import MindFormal.Run.A909EvocationLaws.PrefixCertificate
set_option linter.style.header false
set_option linter.style.longLine false

/-! The actual emitted errors before thirty-two consecutive correct choices
on the all-horizon run. The one-step conditional chances at every unresolved
history are derived from the certificates; a history at which the responses
stop contributes no further error. The block, survival and stopped-mean
tools are the installed ones, applied to the actual choices with a stopped
history counted as resolved. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

/-- The actual emitted wrong choices before thirty-two consecutive correct
choices; an absent act is neither, and a never-completed criterion keeps
every emitted error. -/
def stoppedErrors (answer : Ω → ℕ → Fin (N a)) : Ω → ℝ≥0∞ :=
  emittedWrongTail (correct E.observed a answer) (wrong E.observed a answer) 32 0

/-- A choice is reached when its preceding act has occurred. -/
def reached (k : ℕ) : Set Ω := {ω | trialStart E.observed a k ω < ⊤}

/-- The actual choices, with a history whose responses have stopped
counted as resolved. -/
def resolvedChoice (answer : Ω → ℕ → Fin (N a)) (k : ℕ) : Set Ω :=
  correct E.observed a answer k ∪ (reached E a k)ᶜ

omit [Fintype J] in
theorem reached_measurable (k : ℕ) :
    MeasurableSet[trialFiltration E.observed a k] (reached E a k) := by
  have hτ := trialStart_stopping (ℱ := ℱ) E.observed a k
  change MeasurableSet[hτ.measurableSpace] _
  have he : reached E a k = ⋃ m : ℕ, {ω | trialStart E.observed a k ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [reached, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      cases hv : trialStart E.observed a k ω with
      | top => rw [hv] at h; exact absurd h (lt_irrefl _)
      | coe r =>
        refine ⟨⌈(r : ℝ)⌉₊, WithTop.coe_le_coe.mpr ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact Nat.le_ceil _
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (WithTop.coe_lt_top _)
  rw [he]
  exact MeasurableSet.iUnion fun m ↦ hτ.measurableSet_le' (m : ℝ≥0)

omit [Fintype J] in
/-- An act is emitted only after every earlier choice has been reached. -/
theorem present_reached {k j : ℕ} (hj : j ≤ k + 1) {ω : Ω}
    (h : actTime E.observed a k ω < ⊤) : ω ∈ reached E a j :=
  lt_of_le_of_lt (trialStart_mono E.observed a hj ω) h

omit [Fintype J] in
theorem correct_reached {answer : Ω → ℕ → Fin (N a)} {k : ℕ} :
    correct E.observed a answer k ⊆ reached E a k :=
  fun _ h ↦ present_reached E a (Nat.le_succ k) (correct_present E.observed a answer h)

omit [Fintype J] in
theorem resolvedChoice_measurable {answer : Ω → ℕ → Fin (N a)}
    (hk : AnswerKnown E.observed a answer) (k : ℕ) :
    MeasurableSet[trialFiltration E.observed a (k + 1)] (resolvedChoice E a answer k) :=
  (correct_trial_measurable E.observed a hk k).union
    (((trialFiltration E.observed a).mono (Nat.le_succ k)) _ (reached_measurable E a k).compl)

omit [Fintype J] in
/-- Counting a stopped history as resolved leaves every emitted error's
count unchanged. -/
theorem resolved_term (answer : Ω → ℕ → Fin (N a)) (k : ℕ) (ω : Ω) :
    emittedWrongTerm (resolvedChoice E a answer) (wrong E.observed a answer) 32 k ω =
      emittedWrongTerm (correct E.observed a answer) (wrong E.observed a answer) 32 k ω := by
  by_cases hw : ω ∈ wrong E.observed a answer k
  · have hreach : ∀ j < k, ω ∈ resolvedChoice E a answer j ↔ ω ∈ correct E.observed a answer j := by
      intro j hj
      have hr : ω ∈ reached E a j :=
        present_reached E a (by omega) (wrong_present E.observed a answer hw)
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd hr h
      · exact Or.inl
    have hf : ω ∈ criterionFinished (resolvedChoice E a answer) 32 k ↔
        ω ∈ criterionFinished (correct E.observed a answer) 32 k := by
      constructor
      · rintro ⟨r, hr, hw', hc⟩
        exact ⟨r, hr, hw', fun j ↦ (hreach _ (by have := j.isLt; omega)).mp (hc j)⟩
      · rintro ⟨r, hr, hw', hc⟩
        exact ⟨r, hr, hw', fun j ↦ (hreach _ (by have := j.isLt; omega)).mpr (hc j)⟩
    simp only [emittedWrongTerm, hf]
  · simp only [emittedWrongTerm, hw, and_false, ↓reduceIte]

omit [Fintype J] in
theorem resolved_tail (answer : Ω → ℕ → Fin (N a)) (K : ℕ) (ω : Ω) :
    emittedWrongTail (resolvedChoice E a answer) (wrong E.observed a answer) 32 K ω =
      emittedWrongTail (correct E.observed a answer) (wrong E.observed a answer) 32 K ω := by
  unfold emittedWrongTail
  simp only [resolved_term]

omit [Fintype J] in
theorem resolved_prefix (answer : Ω → ℕ → Fin (N a)) (K : ℕ) (ω : Ω) :
    emittedWrongPrefix (resolvedChoice E a answer) (wrong E.observed a answer) 32 K ω =
      actualPrefix E a answer K ω := by
  unfold emittedWrongPrefix actualPrefix emittedWrongPrefix
  simp only [resolved_term]

/-- The derived one-step conditional chance at every unresolved history,
with stopped histories resolved. -/
theorem resolved_step {answer : Ω → ℕ → Fin (N a)}
    (Z : ∀ k, ChoiceCertificate E a answer k) (p : ℝ≥0)
    (hp : ∀ k, (p : ℝ) ≤ 1 - (Z k).failure) (hp₁ : p ≤ 1) :
    ∀ k S, MeasurableSet[trialFiltration E.observed a k] S →
      S ⊆ (criterionFinished (resolvedChoice E a answer) 32 k)ᶜ →
      (p : ℝ≥0∞) * μ S ≤ μ (S ∩ resolvedChoice E a answer k) := by
  intro k S hS hsub
  have hR := reached_measurable E a k
  let S₁ := S ∩ reached E a k
  have hfin : criterionFinished (correct E.observed a answer) 32 k ⊆
      criterionFinished (resolvedChoice E a answer) 32 k := by
    rintro ω ⟨r, hr, hw, hc⟩
    exact ⟨r, hr, hw, fun j ↦ Or.inl (hc j)⟩
  have hS₁ : S₁ ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤} :=
    fun ω hω ↦ ⟨fun hf ↦ hsub hω.1 (hfin hf), hω.2⟩
  have hstep := (Z k).step (hS.inter hR) hS₁
  have hS₁m : MeasurableSet S₁ :=
    (trialFiltration E.observed a).le k _ (hS.inter hR)
  have hSm : MeasurableSet S := (trialFiltration E.observed a).le k _ hS
  have hRm : MeasurableSet (reached E a k) := (trialFiltration E.observed a).le k _ hR
  have hreal : (p : ℝ) * μ.real S₁ ≤ μ.real (S₁ ∩ correct E.observed a answer k) :=
    (mul_le_mul_of_nonneg_right (hp k) measureReal_nonneg).trans hstep
  have hen : (p : ℝ≥0∞) * μ S₁ ≤ μ (S₁ ∩ correct E.observed a answer k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S₁),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (S₁ ∩ correct E.observed a answer k)),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul p.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsplit : S ∩ resolvedChoice E a answer k =
      (S₁ ∩ correct E.observed a answer k) ∪ (S \ reached E a k) := by
    ext ω
    simp only [resolvedChoice, S₁, mem_inter_iff, mem_union, mem_compl_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨hs, hc | hr⟩
      · exact Or.inl ⟨⟨hs, correct_reached E a hc⟩, hc⟩
      · exact Or.inr ⟨hs, hr⟩
    · rintro (⟨⟨hs, -⟩, hc⟩ | ⟨hs, hr⟩)
      · exact ⟨hs, Or.inl hc⟩
      · exact ⟨hs, Or.inr hr⟩
  have hdisj : Disjoint (S₁ ∩ correct E.observed a answer k) (S \ reached E a k) := by
    rw [disjoint_left]
    rintro ω ⟨⟨-, hr⟩, -⟩ ⟨-, hn⟩
    exact hn hr
  rw [hsplit, measure_union hdisj (hSm.diff hRm), ← measure_inter_add_sdiff S hRm]
  rw [mul_add]
  refine add_le_add hen ?_
  calc (p : ℝ≥0∞) * μ (S \ reached E a k) ≤ 1 * μ (S \ reached E a k) := by
        gcongr; exact_mod_cast hp₁
    _ = μ (S \ reached E a k) := one_mul _

/-- **The stopped error expectation from the conditional certificates.**
Its emitted errors are integrable; almost surely the criterion is reached
unless the responses stop; and its mean exceeds the first `32 m` choices'
mean by at most the IL5.3 tail `32 (1 - p³²)^m / p³²`. -/
theorem stopped_tail {answer : Ω → ℕ → Fin (N a)} (hk : AnswerKnown E.observed a answer)
    (Z : ∀ k, ChoiceCertificate E a answer k) (p : ℝ≥0) (hp₀ : 0 < p)
    (hp : ∀ k, (p : ℝ) ≤ 1 - (Z k).failure) (m : ℕ) :
    (∀ᵐ ω ∂μ, (∃ k, ω ∈ criterionFinished (correct E.observed a answer) 32 k) ∨
      ∃ k, actTime E.observed a k ω = ⊤) ∧
    (∀ᵐ ω ∂μ, stoppedErrors E a answer ω ≠ ∞) ∧
    Integrable (fun ω ↦ (stoppedErrors E a answer ω).toReal) μ ∧
    (∫ ω, actualPrefix E a answer (32 * m) ω ∂μ) ≤
      (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) ∧
    (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) ≤
      (∫ ω, actualPrefix E a answer (32 * m) ω ∂μ) +
        32 * (1 - (p : ℝ) ^ 32) ^ m / (p : ℝ) ^ 32 := by
  have hp₁ : p ≤ 1 := by
    have h0 := hp 0
    have hf : 0 ≤ (Z 0).failure := le_min zero_le_one
      (add_nonneg (Z 0).ε_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hp1 : (p : ℝ) ≤ 1 := by linarith
    exact_mod_cast hp1
  have ha := answer_measurable E.observed a hk
  have hC := resolvedChoice_measurable E a hk
  have hW := allNativeWrong_measurable E.observed a answer ha
  have hstep := resolved_step E a Z p hp hp₁
  have hfin := criterion_finishes_ae (μ := μ) (trialFiltration E.observed a) _ hC 32 p hp₀ hp₁ hstep
  obtain ⟨hne, hint⟩ := emitted_wrong_integrable (μ := μ) (trialFiltration E.observed a) _ _ hC hW
    32 (by decide) p hp₀ hp₁ hstep
  have hmean := emitted_wrong_mean_interval (μ := μ) (trialFiltration E.observed a) _ _ hC hW
    32 (by decide) p hp₀ hp₁ hstep m
  have htail : ∀ ω, emittedWrongTail (resolvedChoice E a answer) (wrong E.observed a answer) 32 0 ω =
      stoppedErrors E a answer ω := resolved_tail E a answer 0
  have hpre : ∀ ω, emittedWrongPrefix (resolvedChoice E a answer) (wrong E.observed a answer) 32 (32 * m) ω =
      actualPrefix E a answer (32 * m) ω := resolved_prefix E a answer _
  simp only [htail, hpre] at hne hint hmean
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
end MindFormal.A909EvocationLaws
