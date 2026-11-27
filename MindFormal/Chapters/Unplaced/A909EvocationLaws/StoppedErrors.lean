import MindFormal.Run.A909EvocationLaws.StoppedErrors
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A881NativeLaw A897NativeProbability
open scoped NNReal ENNReal BigOperators

theorem prefix_le_tail {Ω : Type*} (C W : ℕ → Set Ω) (K : ℕ) (ω : Ω) :
    ENNReal.ofReal (emittedWrongPrefix C W 32 K ω) ≤ emittedWrongTail C W 32 0 ω := by
  have hfin : ∀ k, emittedWrongTerm C W 32 k ω ≠ ∞ := by
    intro k; unfold emittedWrongTerm; split_ifs <;> simp
  unfold emittedWrongPrefix emittedWrongTail
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hfin _), Nat.zero_add]
  exact ENNReal.sum_le_tsum _

/-- 10.22 clause 1; ORDER L909. P: two complete experiments on EQUATIONS' mind
(finitely many original Brownian sources, activity reflected at zero only,
links and values unbounded, both writers, value learning, native IV and V and
the causal feedback world all moving), the one-feature task `E` and the parity
task `E'`, each with its actual correct label of the `k`-th emitted choice,
known by the time of that act (`known`, `known'`), the declared reference
ensemble's labels of the first `K = 32 m` choices (`reference`, `reference'`) and
`m`. E (the entry's response certificates, IL5.3): `P`, `P'` are the joint
output-sequence certificates of the first `K` choices — one complete-learning
corridor from the entering state with reference read margins on refractory-spaced
windows; the failure of each is its corridor's complete failure `ε_L`. `Z` is the
Type-I tail certificate: at EVERY unresolved history of every choice (the history
at the preceding act), a conditional native-act certificate — a verified noiseless
full-writer reference over a window, the conditional preparation/input allowance,
local writer and row bounds on a state box around the carried state, its box
closure, and read margins for the correct label — with `p ≤ 1 - failure` (32
successive lower bounds `p`, `q_I = p³²`). The common repertoire, feedback-driven
cue selection and the cue acquisition enter through these reference ensembles and
certificates; no act, block event, stopping property or chance is supplied.
C (derived): the one-step conditional chances (conditional innovation prices
through the original state-dependent rows, the window corridor and the native
first-hit rule), the block and survival bounds on the same all-horizon run with no
reset, and the joint output-sequence price. Type I's emitted errors before 32
consecutive correct choices are integrable, almost surely the criterion is reached
unless the responses stop (a stopped history emits no further error), and its mean
is at most `e_I^K + K ε_I + 32 (1 - q_I)^m / q_I`; Type VI's mean is at least
`e_VI^K - K ε_VI` with no tail certificate; hence (IL5.3)
`E𝔈_VI - E𝔈_I ≥ e_VI^K - e_I^K - K(ε_VI + ε_I) - 32(1 - q_I)^m/q_I` whenever Type VI's
mean is finite, and a positive IL5.3 margin gives strictly fewer errors on the
one-feature assignment, finite or not. `e_L^K` is the reference ensemble's truncated
stopped-error expectation. Supplied steps: none. -/
@[clause "10.22" 1]
theorem result_10_22_1_L909
    {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {Ω' A' J' : Type*} [MeasurableSpace Ω'] [Fintype A'] [Finite J']
    {N' n' : A' → ℕ} {V' Λ' : A' → Type*} [∀ a, Fintype (V' a)] [∀ a, Fintype (Λ' a)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 ‹MeasurableSpace Ω'›}
    {B' : J' → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (answer : Ω → ℕ → Fin (N a)) (known : AnswerKnown E.observed a answer)
    (reference : Ω → ℕ → Fin (N a)) (hr : ∀ k, Measurable fun ω ↦ reference ω k) (m : ℕ)
    (P : PrefixCertificate E a reference (32 * m))
    (Z : ∀ k, ChoiceCertificate E a answer k) (p : ℝ≥0) (hp₀ : 0 < p)
    (hp : ∀ k, (p : ℝ) ≤ 1 - (Z k).failure)
    (E' : CompleteExperiment (A := A') (N := N') (n := n') (V := V') (Λ := Λ') hB') (a' : A')
    (answer' : Ω' → ℕ → Fin (N' a')) (known' : AnswerKnown E'.observed a' answer')
    (reference' : Ω' → ℕ → Fin (N' a')) (hr' : ∀ k, Measurable fun ω ↦ reference' ω k)
    (P' : PrefixCertificate E' a' reference' (32 * m)) :
    let eI := ∫ ω, referencePrefix a answer reference (32 * m) ω ∂μ
    let eVI := ∫ ω, referencePrefix a' answer' reference' (32 * m) ω ∂μ'
    let bI := 32 * (1 - (p : ℝ) ^ 32) ^ m / (p : ℝ) ^ 32
    let lower := eVI - eI - (32 * m : ℝ) * (P'.corridor.failure + P.corridor.failure) - bI
    (∀ᵐ ω ∂μ, (∃ k, ω ∈ criterionFinished (correct E.observed a answer) 32 k) ∨
      ∃ k, actTime E.observed a k ω = ⊤) ∧
    Integrable (fun ω ↦ (stoppedErrors E a answer ω).toReal) μ ∧
    (∫⁻ ω, stoppedErrors E a answer ω ∂μ) ≤
      ENNReal.ofReal (eI + (32 * m : ℝ) * P.corridor.failure + bI) ∧
    ENNReal.ofReal (eVI - (32 * m : ℝ) * P'.corridor.failure) ≤
      ∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ' ∧
    ((∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ') ≠ ⊤ →
      lower ≤ (∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ').toReal -
        (∫⁻ ω, stoppedErrors E a answer ω ∂μ).toReal) ∧
    (0 < lower → (∫⁻ ω, stoppedErrors E a answer ω ∂μ) <
      ∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ') := by
  intro eI eVI bI lower
  obtain ⟨hae, hne, hint, -, hhi⟩ := stopped_tail E a known Z p hp₀ hp m
  have hP := P.prefix_price known hr
  have hP' := P'.prefix_price known' hr'
  have hcast : (((32 * m : ℕ) : ℝ)) = (32 * m : ℝ) := by push_cast; ring
  rw [hcast] at hP hP'
  -- nonnegativity of the allowances
  have hf : 0 ≤ P.corridor.failure := by
    obtain ⟨g, -, -, hg, -⟩ := P.corridor.certificate
    linarith [measureReal_le_one (μ := μ) (s := g)]
  have hf' : 0 ≤ P'.corridor.failure := by
    obtain ⟨g, -, -, hg, -⟩ := P'.corridor.certificate
    linarith [measureReal_le_one (μ := μ') (s := g)]
  have hp₁ : (p : ℝ) ≤ 1 := by
    have hz : 0 ≤ (Z 0).failure := le_min zero_le_one
      (add_nonneg (Z 0).ε_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity))
    linarith [hp 0]
  have hb : 0 ≤ bI := by
    have : (p : ℝ) ^ 32 ≤ 1 := pow_le_one₀ p.coe_nonneg hp₁
    have : 0 < (p : ℝ) ^ 32 := pow_pos (by exact_mod_cast hp₀) 32
    positivity
  have heI : 0 ≤ eI := integral_nonneg fun ω ↦
    (emittedWrongPrefix_bounds _ _ 32 (32 * m) ω).1
  -- Type I: the mean from the tail certificates
  have hmeas : Measurable (stoppedErrors E a answer) :=
    emittedWrongTail_measurable (trialFiltration E.observed a) _ _
      (correct_trial_measurable E.observed a known)
      (allNativeWrong_measurable E.observed a answer (answer_measurable E.observed a known)) 32 0
  have hlin : (∫⁻ ω, stoppedErrors E a answer ω ∂μ) =
      ENNReal.ofReal (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  have hupper : (∫ ω, (stoppedErrors E a answer ω).toReal ∂μ) ≤
      eI + (32 * m : ℝ) * P.corridor.failure + bI := by
    have := (abs_le.mp hP).2
    linarith
  have hI : (∫⁻ ω, stoppedErrors E a answer ω ∂μ) ≤
      ENNReal.ofReal (eI + (32 * m : ℝ) * P.corridor.failure + bI) := by
    rw [hlin]; exact ENNReal.ofReal_le_ofReal hupper
  -- Type VI: the mean from the prefix certificate alone
  have hI' : (∫ ω, actualPrefix E' a' answer' (32 * m) ω ∂μ') ≥ eVI - (32 * m : ℝ) * P'.corridor.failure := by
    have := (abs_le.mp hP').1
    linarith
  have hpre' : Integrable (actualPrefix E' a' answer' (32 * m)) μ' :=
    emittedWrongPrefix_integrable (trialFiltration E'.observed a') _ _
      (correct_trial_measurable E'.observed a' known')
      (fun k ↦ allNativeWrong_measurable E'.observed a' answer'
        (answer_measurable E'.observed a' known') k) 32 _
  have hVI : ENNReal.ofReal (eVI - (32 * m : ℝ) * P'.corridor.failure) ≤
      ∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ' := by
    calc ENNReal.ofReal (eVI - (32 * m : ℝ) * P'.corridor.failure)
        ≤ ENNReal.ofReal (∫ ω, actualPrefix E' a' answer' (32 * m) ω ∂μ') :=
          ENNReal.ofReal_le_ofReal hI'
      _ = ∫⁻ ω, ENNReal.ofReal (actualPrefix E' a' answer' (32 * m) ω) ∂μ' :=
          ofReal_integral_eq_lintegral_ofReal hpre' (Filter.Eventually.of_forall fun ω ↦
            (emittedWrongPrefix_bounds _ _ 32 (32 * m) ω).1)
      _ ≤ _ := lintegral_mono fun ω ↦ prefix_le_tail _ _ _ ω
  refine ⟨hae, hint, hI, hVI, ?_, ?_⟩
  · intro hfin
    have h1 : (∫⁻ ω, stoppedErrors E a answer ω ∂μ).toReal ≤
        eI + (32 * m : ℝ) * P.corridor.failure + bI :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hI
    have h2 : eVI - (32 * m : ℝ) * P'.corridor.failure ≤
        (∫⁻ ω, stoppedErrors E' a' answer' ω ∂μ').toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hVI
    simp only [lower]
    linarith
  · intro hpos
    have hlt : eI + (32 * m : ℝ) * P.corridor.failure + bI <
        eVI - (32 * m : ℝ) * P'.corridor.failure := by
      simp only [lower] at hpos
      linarith
    have hpos' : 0 < eVI - (32 * m : ℝ) * P'.corridor.failure := by
      have : 0 ≤ eI + (32 * m : ℝ) * P.corridor.failure + bI := by positivity
      linarith
    exact hI.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos').mpr hlt |>.trans_le hVI)

end
end MindFormal.A909EvocationLaws
