/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1059GeneralNoiseLongRun.Gaps
import MindFormal.Run.A1059GeneralNoiseLongRun.Words
import MindFormal.Run.A1059GeneralNoiseLongRun.Transfer
import MindFormal.Tools.A1043LongRunAttention.MeanGap
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
universe uΩ uT uΛ uJ uData
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

theorem coverTime_empty {n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData 0 n T Λ) (s : ℝ) : coverTime G s = 0 := by
  have h := coverTime_le G (s := s) (t := 0) fun j ↦ j.elim0
  simpa using h

/-- Clause 1: finite conditional mean cover and return times with the explicit exponential tail. -/
def coverLaw : Prop :=
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i]
    (F : (Fin n → T → ℝ) → ℝ) (Fb : ℝ),
    (∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) → (∀ v, |F v| ≤ Fb) →
    (∀ i, 0 < loadNormSq (actRow E i)) →
    iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ →
    (0 < N → 0 < momentStar E ∧ coverTheta E < 1 ∧ 0 < coverPrice E Fb ∧
      0 < tailGamma (coverTheta E) (coverPrice E Fb) ∧
      tailGamma (coverTheta E) (coverPrice E Fb) < 1) ∧
    (∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[E.ground.filtration s] A →
      let B := ENNReal.ofReal (coverLen E) *
        ((∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ) /
            ENNReal.ofReal ((1 - coverTheta E) * momentStar E) +
          ENNReal.ofReal (2 / coverPrice E Fb) * E.ground.μ A)
      (∀ i, ∫⁻ ω in A, returnTime (E.data.toPhysicalNoiseData.globalData ω) s i ∂E.ground.μ ≤
        B) ∧
      ∫⁻ ω in A, coverTime (E.data.toPhysicalNoiseData.globalData ω) s ∂E.ground.μ ≤ B ∧
      (∀ K : ℝ, (∀ ω ∈ A, actMoment E s ω ≤ K) →
        ∫⁻ ω in A, coverTime (E.data.toPhysicalNoiseData.globalData ω) s ∂E.ground.μ < ⊤) ∧
      ∀ m : ℕ, E.ground.μ (A ∩ {ω | ENNReal.ofReal (m * coverLen E) <
          coverTime (E.data.toPhysicalNoiseData.globalData ω) s}) ≤
        ENNReal.ofReal ((1 - tailGamma (coverTheta E) (coverPrice E Fb)) ^ m) *
          (E.ground.μ A + ENNReal.ofReal (tailChi (coverTheta E) (momentStar E) (coverPrice E Fb)) *
            ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ)) ∧
    ∀ᵐ ω ∂E.ground.μ, ∀ s₀ : ℝ, ∀ j : Fin N, ∃ k u,
      (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, j) ∧ s₀ ≤ u

theorem cover_law : coverLaw := by
  intro Ω _ N n T Λ J _ _ _ 𝒩 E _ F Fb hY hF hpos hind
  refine ⟨fun hN ↦ ?_, fun s A hA ↦ ?_, cover_recurrence E F hY hF hpos hind⟩
  · have hL := coverLen_pos E hN
    have hϑ1 : coverTheta E < 1 := Real.exp_lt_one_iff.mpr (by
      have := E.mind.drift.activity.ν_pos
      have : (0 : ℝ) < coverLen E := hL
      change -E.mind.drift.activity.ν * coverLen E < 0
      nlinarith)
    have hp : 0 < coverPrice E Fb := tubePrice_pos hL (tubeRadius_pos E one_pos) _
    exact ⟨momentStar_pos E hN, hϑ1, hp, tailGamma_pos hϑ1 hp,
      tailGamma_lt_one (Real.exp_pos _).le hϑ1 hp⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [coverTime_empty, lintegral_zero, zero_le, true_and]
    refine ⟨fun i ↦ i.elim0, fun _ _ ↦ ENNReal.zero_lt_top, fun m ↦ ?_⟩
    have : A ∩ {ω | ENNReal.ofReal (m * coverLen E) < 0} = ∅ := by
      ext ω; simp
    rw [this, measure_empty]
    exact bot_le
  obtain ⟨hmean, htail⟩ := cover_bounds E F hY hF hpos hind hN s hA
  refine ⟨fun i ↦ (lintegral_mono fun ω ↦ returnTime_le_coverTime _ s i).trans hmean, hmean,
    fun K hK ↦ hmean.trans_lt ?_, htail⟩
  have hL := coverLen_pos E hN
  have hϑ1 : coverTheta E < 1 := Real.exp_lt_one_iff.mpr (by
    have := E.mind.drift.activity.ν_pos
    have : (0 : ℝ) < coverLen E := hL
    change -E.mind.drift.activity.ν * coverLen E < 0
    nlinarith)
  have hd : 0 < (1 - coverTheta E) * momentStar E := mul_pos (by linarith) (momentStar_pos E hN)
  have hAm : MeasurableSet A := E.ground.filtration.le s _ hA
  have hKA : ∫⁻ _ in A, ENNReal.ofReal K ∂E.ground.μ < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint : ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ < ⊤ :=
    (setLIntegral_mono measurable_const fun ω hω ↦ ENNReal.ofReal_le_ofReal (hK ω hω)).trans_lt
      hKA
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.div_lt_top hint.ne (ENNReal.ofReal_pos.mpr hd).ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩)

/-- **P2.5.1, L1059: every complete finite mind with independent positive constant activity
innovations and score `x + F(v)`, bounded monotone `F`, selects each content again in finite
conditional mean time and covers the finite set with the explicit exponential tail, all writers
live.**

On the run of every admitted general-noise experiment with only activity rows constant (any constructed world, any measurable
start; both relation writers, III, D4 and the native IV/V races live; activity reflected at zero
only; links and values signed and unbounded), with `N` contents, every activity loading row of
positive norm `G_i² = ‖row_i‖² > 0`, the loaded activity innovations independent (iIndepFun of
the `N` processes `Σ_j row_i(j)B_j`; other innovations may be correlated with them), and
attention score `Y = x + F(v)` with `|F| ≤ J`, awareness bar `α ≥ 0` and attention bar `ι`
arbitrary:

The constants, all explicit: `ν` the activity rate, `ρ` the focus pause, `T⁺ = 1 − g`;
`𝒳* = Σ_i (T⁺² + G_i²/ν)`, `ℜ = √(2𝒳*)`; the block `𝔏 = N(log 4/ν + ρ)` (one stage per
content, a ramp `log 4/ν` and a plateau `ρ`); the amplitude
`b = ℜ + 4T⁺ + 4N + (4/3)(|α| + |ι| + 2J + 8) + 1`; the cover plan of content `i`'s activity
innovation, slope `+νb` on its own stage and `−νb` on every other; `𝔭 = q(𝔏, r)^{2|J|}
e^{−𝔏 Σ_j K_j²} > 0`, the Cameron–Martin price of the original sources' tube of radius
`r = 1/(1 + Σ_{i,j}|row_i(j)|)` around the source plan whose loaded rows are the cover plan
(`q` the two-term absorbing factor, `K_j` the source plan's Lipschitz constants);
`ϑ = e^{−ν𝔏} < 1`, `𝔡 = (1 − ϑ)𝒳*`, `χ = 𝔭/(2𝔡)`, `γ = 𝔭(1 − ϑ)/(2(1 − ϑ + 𝔭)) ∈ (0, 1)`.

For every origin `s ≥ 0` and every event `A` known at `s` (the conditional form: every finite
specified history at `s`), with `𝒳(s) = Σ_i x_i(s)²`, the cover time `𝔗_cov` (the least `t` by
which every content has a native focus selection in `[s, s + t]`) and the return time `𝔗_i`
of each content (its first selection in `[s, s + t]`) satisfy
`E[1_A 𝔗_i] ≤ E[1_A 𝔗_cov] ≤ 𝔏(E[1_A 𝒳(s)]/𝔡 + 2Pr(A)/𝔭)`, finite whenever `𝒳(s)` is bounded
on `A`, and `Pr(A, 𝔗_cov > m𝔏) ≤ (1 − γ)^m (Pr(A) + χ E[1_A 𝒳(s)])` for every `m`. Almost
surely, after every time, every content is selected again (infinitely many visits; positive
thresholds included: the successful fluctuation makes the chosen content aware). With no
content the cover is immediate.

Limits as stated: a visit is a selection, not a promise that the content stayed usable before
it; the bound may be very conservative and is not a calibrated refresh time; `|F| ≤ J` bounds the
value read, not values or their learning. 
Noise scope of L1059: the experiment is an arbitrary native NoiseExperiment.
ActivityRow fixes only the activity amplitudes and identifies their primitive original
drivers; relation and value innovations may depend on state, input and focus and may be
correlated with activity. No bound on their noise or future growth is imposed, and all
writers remain live. The activity-driver identities on the constructed run and every
probabilistic step are proved on an event of probability one in the general-noise ports.
The activity rows have positive norms and their loaded processes are mutually independent.
-/
@[clause "P2.5" 1]
theorem result_P2_5_1_L1059 : coverLaw := cover_law

/-- Clause 2: arbitrarily long gaps between consecutive selections of every content. -/
def gapLaw : Prop :=
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i]
    (F : (Fin n → T → ℝ) → ℝ) (Fb : ℝ),
    (∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) → (∀ v, |F v| ≤ Fb) →
    (∀ i, 0 < loadNormSq (actRow E i)) →
    iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ →
    2 ≤ N → ∀ i : Fin N,
    (∀ j : Fin N, j ≠ i → ∀ (H₀ s : ℝ≥0) (A : Set Ω), MeasurableSet[E.ground.filtration s] A →
      (∀ ω ∈ A, actMoment E s ω ≤ 2 * momentStar E) →
      0 < planPrice E (omitWLip E Fb j) (omitLen E H₀) ∧
        ENNReal.ofReal (planPrice E (omitWLip E Fb j) (omitLen E H₀)) * E.ground.μ A ≤
          E.ground.μ (A ∩ {ω | ∀ k u,
            (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, i) →
              u ∉ Icc ((s : ℝ) + ramp E.mind.drift.activity.ν)
                ((s : ℝ) + ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true)})) ∧
    (∀ᵐ ω ∂E.ground.μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      (E.data.toPhysicalNoiseData.globalData ω).event true k₁ = some (t₁, i) ∧
      (E.data.toPhysicalNoiseData.globalData ω).event true k₂ = some (t₂, i) ∧ t₁ < t₂ ∧
      D < t₂ - t₁ ∧ ∀ k u, (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, i) →
        u ∉ Ioo t₁ t₂) ∧
    ∀ D : ℝ, E.ground.μ {ω | ∀ k₁ k₂ t₁ t₂,
      (E.data.toPhysicalNoiseData.globalData ω).event true k₁ = some (t₁, i) →
      (E.data.toPhysicalNoiseData.globalData ω).event true k₂ = some (t₂, i) → t₁ < t₂ →
      (∀ k u, (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, i) →
        u ∉ Ioo t₁ t₂) → t₂ - t₁ ≤ D} = 0

theorem gap_law : gapLaw := by
  intro Ω _ N n T Λ J _ _ _ 𝒩 E _ F Fb hY hF hpos hind h2 i
  have h := long_gaps E F hY hF hpos hind h2 i
  refine ⟨fun j hji H₀ s A hA hAX ↦ ?_, h, fun D ↦ ?_⟩
  · obtain ⟨hp, hc⟩ := omit_cylinder E F hY hF hpos hind j H₀ s hA hAX
    refine ⟨hp, hc.trans (measure_mono fun ω hω ↦ ⟨hω.1, fun k u he hu ↦ ?_⟩)⟩
    exact hji (hω.2 k u i he hu).symm
  rw [ae_iff] at h
  refine measure_mono_null (fun ω hω ↦ ?_) h
  simp only [mem_ofPred_eq] at hω ⊢
  intro hall
  obtain ⟨k₁, k₂, t₁, t₂, h₁, h₂, hlt, hgap, hno⟩ := hall D
  exact absurd (hω k₁ k₂ t₁ t₂ h₁ h₂ hlt hno) (not_le.mpr hgap)

/-- **P2.5.2, L1059: with at least two contents in that class, every item has arbitrarily long
interselection gaps almost surely; a mean or tail bound is no maximum-gap or even-tour
guarantee.**

In clause 1's class (complete admitted general-noise run with only activity rows constant, all writers live, activity
reflected at zero only, independent positive activity innovations, score `x + F(v)` with
`|F| ≤ J`, arbitrary bars), with `N ≥ 2`: for every content `i`, almost surely, for every
`D` there are two consecutive native focus selections of `i` (no selection of `i` strictly
between them) more than `D` apart. Hence, for every `D`, the event that every completed gap of
`i` is at most `D` (in particular any perpetual even tour with return time `D`) has probability
zero, although clause 1 gives `i` a finite conditional mean return time and an exponential
cover tail.

The conditional long-gap block, (17): for a content `j ≠ i`, a length `H₀` and every time `s`,
on every event `A` known at `s` on which `𝒳(s) ≤ 2𝒳*`, with conditional chance at least the
explicit `𝔭_{H₀} > 0` (the Cameron–Martin price of the source tube around one stage, a ramp
`log 4/ν` then `H₀ + ρ`, plan slope `+νb` for `j` and `−νb` for every other content, `b` clause
1's amplitude for one stage), `i` is not selected anywhere in
`[s + log 4/ν, s + log 4/ν + H₀ + ρ]`: `j` is IV's qualifying winner throughout. The block
argument reaches such a stretch after every time almost surely; clause 1's recurrence supplies
visits of `i` before and after it.

Limits as stated: the result concerns the native selection schedule, not a calibrated span; no
mechanism is identified that would impose an even schedule. 
Noise scope of L1059: the experiment is an arbitrary native NoiseExperiment.
ActivityRow fixes only the activity amplitudes and identifies their primitive original
drivers; relation and value innovations may depend on state, input and focus and may be
correlated with activity. No bound on their noise or future growth is imposed, and all
writers remain live. The activity-driver identities on the constructed run and every
probabilistic step are proved on an event of probability one in the general-noise ports.
The activity rows have positive norms and their loaded processes are mutually independent.
-/
@[clause "P2.5" 2]
theorem result_P2_5_2_L1059 : gapLaw := gap_law

/-- Clause 3: positive cylinders and almost-sure recurrence of every finite winner word in the
continuously eligible subclass. -/
def wordLaw : Prop :=
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i]
    (F : (Fin n → T → ℝ) → ℝ) (Fb : ℝ),
    (∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) → (∀ v, |F v| ≤ Fb) →
    E.mind.reads.awarenessBar = 0 → E.mind.reads.attentionBar ≤ -Fb →
    (∀ i, 0 < loadNormSq (actRow E i)) →
    iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ →
    (∀ (len : ℕ), 0 < len → ∀ (w : Fin len → Fin N) (m₀ : ℕ) (A : Set Ω),
      MeasurableSet[E.ground.filtration ((m₀ : ℝ≥0) * pauseN E)] A →
      (∀ ω ∈ A, actMoment E ((m₀ : ℝ≥0) * pauseN E) ω ≤ 2 * momentStar E) →
      0 < wordPrice E Fb w ∧
        ENNReal.ofReal (wordPrice E Fb w) * E.ground.μ A ≤ E.ground.μ (A ∩ {ω | ∀ ℓ : Fin len,
          (E.data.toPhysicalNoiseData.globalData ω).event true (m₀ + ℓ + 1) =
            some (((m₀ + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ)})) ∧
    (∀ᵐ ω ∂E.ground.μ, ∀ (len : ℕ) (w : Fin len → Fin N) (m₀ : ℕ), ∃ m, m₀ ≤ m ∧
      ∀ ℓ : Fin len, (E.data.toPhysicalNoiseData.globalData ω).event true (m + ℓ + 1) =
        some (((m + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ)) ∧
    (∀ᵐ ω ∂E.ground.μ, ∀ m₀ : ℕ, ∃ m, m₀ ≤ m ∧
      ∀ ℓ : Fin N, (E.data.toPhysicalNoiseData.globalData ω).event true (m + ℓ + 1) =
        some (((m + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, ℓ)) ∧
    ∀ᵐ ω ∂E.ground.μ, ∀ (len : ℕ) (i : Fin N) (m₀ : ℕ), ∃ m, m₀ ≤ m ∧
      ∀ ℓ : Fin len, (E.data.toPhysicalNoiseData.globalData ω).event true (m + ℓ + 1) =
        some (((m + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, i)

theorem word_law : wordLaw := by
  intro Ω _ N n T Λ J _ _ _ 𝒩 E _ F Fb hY hF hα hι hpos hind
  have hrec := word_recurrence E F hY hF hα hι hpos hind
  refine ⟨fun len hlen w m₀ A hA hAX ↦ word_cylinder E F hY hF hα hι hpos hind hlen w m₀ hA hAX,
    hrec, ?_, ?_⟩
  · filter_upwards [hrec] with ω h m₀
    exact h N id m₀
  · filter_upwards [hrec] with ω h len i m₀
    exact h len (fun _ ↦ i) m₀

/-- **P2.5.3, L1059: in the additionally continuously eligible subclass every finite winner word
recurs at consecutive native releases almost surely, including balanced rounds and arbitrarily
long repetitions.**

In clause 1's class with, additionally, awareness bar `α = 0` and attention bar `ι ≤ −J`
(every content always qualifies, so IV selects at exactly `0, ρ, 2ρ, …`): for every finite word
`w_0, …, w_{n−1}` of contents (`n ≥ 1`), every release `m₀` and every event `A` known at `m₀ρ`
on which `𝒳(m₀ρ) ≤ 2𝒳*`, the word is selected at the consecutive releases `m₀ + 1, …, m₀ + n`
with conditional chance at least the explicit `𝔭_w > 0`: `𝔭_w Pr(A) ≤ Pr(A, word)`.
`𝔭_w` is the Cameron–Martin price of the source tube around the word plan, segment `ℓ` one pause
long with slope `+νb_ℓ` for `w_ℓ` and `−νb_ℓ` for every other content, (19)'s amplitudes
`b_ℓ = T⁺ + 𝔘_ℓϑ/(1 − ϑ) + (9 + 2J)/(1 − ϑ)`, `ϑ = e^{−νρ}`, `𝔘_0 = ℜ`,
`𝔘_{ℓ+1} = max(𝔘_ℓ, T⁺ + b_ℓ) + 4`. Almost surely, every finite word (all words at once) is
selected at consecutive releases after every release; in particular the balanced round
`0, 1, …, N − 1` recurs, and so does every repetition `i, i, …, i` of every length.

Limits as stated: the readout is fixed before the word is chosen; nothing is said about the
words' frequencies, the independence of winners or equal long-run rates. 
Noise scope of L1059: the experiment is an arbitrary native NoiseExperiment.
ActivityRow fixes only the activity amplitudes and identifies their primitive original
drivers; relation and value innovations may depend on state, input and focus and may be
correlated with activity. No bound on their noise or future growth is imposed, and all
writers remain live. The activity-driver identities on the constructed run and every
probabilistic step are proved on an event of probability one in the general-noise ports.
The activity rows have positive norms and their loaded processes are mutually independent.
-/
@[clause "P2.5" 3]
theorem result_P2_5_3_L1059 : wordLaw := word_law

/-- Clause 4: the reference retention test along the actual native visits, the mean-gap control,
and the transfer of a finite certificate to the actual learner. -/
def retentionLaw : Prop :=
  (∀ (ν ρ Toff Tatt x₀ xneed H : ℝ) (V : Set ℝ), 0 < ν → 0 < ρ → (∀ υ ∈ V, 0 ≤ υ) →
    (∀ υ ∈ V, ∀ υ' ∈ V, υ ≠ υ' → ρ ≤ |υ - υ'|) → 0 ≤ Toff → Toff < xneed → xneed ≤ Tatt →
    xneed ≤ x₀ → 0 ≤ H →
    ((∀ t ∈ Icc 0 H, xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) t) ↔
      (∀ υ ∈ V, υ ∈ Icc 0 H → xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) υ) ∧
        xneed ≤ refRet ν Toff Tatt x₀ (visitPulse ρ V) H) ∧
    (∀ υ₁, 0 ≤ υ₁ → (∀ w ∈ V, w ∉ Ico 0 υ₁) →
      refRet ν Toff Tatt x₀ (visitPulse ρ V) υ₁ - Toff = (x₀ - Toff) * Real.exp (-ν * υ₁)) ∧
    (∀ υ ∈ V, ∀ υ' ∈ V, υ < υ' → (∀ w ∈ V, w ∉ Ioo υ υ') →
      refRet ν Toff Tatt x₀ (visitPulse ρ V) υ' - Toff =
        Real.exp (-ν * (υ' - υ)) * (refRet ν Toff Tatt x₀ (visitPulse ρ V) υ - Toff +
          (Tatt - Toff) * (Real.exp (ν * ρ) - 1))) ∧
    ∀ z d, 0 < z → (xneed - Toff ≤ Real.exp (-ν * d) * z ↔
      d ≤ ν⁻¹ * Real.log (z / (xneed - Toff)))) ∧
  (∀ ν ρ : ℝ, 0 < ν → 0 < ρ → Real.exp (-ν * ρ) = 1 / 2 →
    ((∀ k : ℕ, ((k : ℝ) * ρ ∈ balVisits ρ ↔ ((k + 4 : ℕ) : ℝ) * ρ ∈ balVisits ρ) ∧
        ((k : ℝ) * ρ ∈ burVisits ρ ↔ ((k + 4 : ℕ) : ℝ) * ρ ∈ burVisits ρ)) ∧
      ∀ k : ℕ, k < 4 → ((k : ℝ) * ρ ∈ balVisits ρ ↔ k = 0 ∨ k = 2) ∧
        ((k : ℝ) * ρ ∈ burVisits ρ ↔ k = 0 ∨ k = 1)) ∧
    (∀ t, 0 ≤ t → 1 / 6 ≤ refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ (balVisits ρ)) t) ∧
    refRet ν 0 (1 / 2) (1 / 2) (visitPulse ρ (burVisits ρ)) ((8 : ℕ) * ρ) = 13 / 128 ∧
    (13 / 128 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 6) ∧
  (∀ {N n : ℕ} {T : Type uT} {Λ : Type uΛ} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N),
    (∀ υ ∈ selVisits G i, 0 ≤ υ) ∧
    (∀ υ ∈ selVisits G i, ∀ υ' ∈ selVisits G i, υ ≠ υ' → G.pause true ≤ |υ - υ'|) ∧
    (∀ t, 0 ≤ t → G.pulse t i = visitPulse (G.pause true) (selVisits G i) t) ∧
    ∀ (a r Toff Tatt ε h : ℝ), 0 ≤ a → 0 ≤ r →
      (∀ u ∈ Ioc 0 r, |G.target i (a + u) - (Toff + (Tatt - Toff) * G.pulse (a + u) i)| ≤ ε) →
      (∀ u ∈ Icc 0 r, |innov G i a u| ≤ h) →
      expConv G.data.activity.ν (mindActivity (G.state a) i)
            (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) r -
          ε * (1 - Real.exp (-G.data.activity.ν * r)) - 2 * h ≤
          mindActivity (G.state (a + r)) i ∧
        mindActivity (G.state (a + r)) i ≤
          expConv G.data.activity.ν (mindActivity (G.state a) i)
            (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) r +
          ε * (1 - Real.exp (-G.data.activity.ν * r)) + 4 * h) ∧
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (s H : ℝ≥0),
    0 < H → ∀ (Toff Tatt ε h : Fin N → ℝ), (∀ i, 0 < h i) → ∀ (Env : Set Ω),
    (∀ ω ∈ Env, ∀ i, ∀ u ∈ Ioc 0 (H : ℝ),
      |(E.data.toPhysicalNoiseData.globalData ω).target i (s + u) - (Toff i + (Tatt i - Toff i) *
        (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i)| ≤ ε i) →
    ∀ εT : ℝ, E.ground.μ.real Envᶜ ≤ εT →
    1 - εT - ∑ i, 2 * Real.exp (-(h i ^ 2 / (2 * loadNormSq (actRow E i) * H))) ≤
      E.ground.μ.real {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
        expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r -
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) - 2 * h i ≤
            mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ∧
        mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ≤
          expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r +
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) + 4 * h i}

theorem retention_law : retentionLaw := by
  refine ⟨fun ν ρ Toff Tatt x₀ xneed H V hν hρ hV0 hsep hTo0 hTlo hThi hx hH ↦ ?_,
    fun ν ρ hν hρ hhalf ↦ ⟨visit_rates hρ, balanced_kept hν hρ hhalf, burst_lost hν hρ hhalf,
      by norm_num, by norm_num⟩,
    fun G i ↦ ⟨selVisits_nonneg G i, selVisits_separated G i, fun t ht ↦ run_pulse_eq G i ht,
      fun a r Toff Tatt ε h ha hr henv hξ ↦ pulse_transfer G i ha hr henv hξ⟩,
    fun E _ s H hH Toff Tatt ε h hh Env henv εT hεT ↦
      certificate_chance E s H hH Toff Tatt ε h hh henv hεT⟩
  have hV := separated_countable hρ hsep
  refine ⟨refRet_retained_iff hν hρ hsep hV0 (by linarith) (by linarith) hThi hH,
    fun υ₁ h₁ hnone ↦ refRet_first hν hV hV0 h₁ hnone,
    fun υ hυ υ' hυ' hlt hnone ↦ refRet_gap hν hρ hV hsep hυ hυ' hlt hnone,
    fun z d hz ↦ decay_test hν hz (by linarith)⟩

/-- **P2.5.4, L1059: refresh-dependent reference retention is decided by the entering activity,
initial wait, every actual completed gap and terminal interval; full target discrepancy and
original-noise margins transfer a finite certificate to the actual learner without deriving a
schedule.**

The reference (21)–(22), a fixed-target zero-innovation comparison, not a second mind: for any
visit times `V ⊆ [0, ∞)` at least `ρ` apart (every native schedule's own visits are, below), the
pulse `q = 1` on `[υ, υ + ρ)` after each visit, and `x̄` the solution of `x̄' = ν(T̂ − x̄)` from
`x₀` with `T̂ = T_off + (T_att − T_off)q`, `0 ≤ T_off < x_need ≤ T_att`, `x_need ≤ x₀`:
`x̄ ≥ x_need` throughout `[0, H]` exactly when `x̄ ≥ x_need` at every visit in `[0, H]` and at
`H` (during a pulse `x̄` moves toward `T_att`, off pulses it only decays); before the first visit
`υ₁` the surplus is `(x₀ − T_off)e^{−νυ₁}` (24); across consecutive visits `υ < υ'` it obeys
`z' = e^{−ν(υ' − υ)}(z + Γ)`, `Γ = (T_att − T_off)(e^{νρ} − 1)` (23); and a surplus `z > 0`
clears `z_need = x_need − T_off` after a decay `d` exactly when `d ≤ ν⁻¹ log(z/z_need)`. So the
entering activity, the initial wait, every completed gap and the terminal interval decide.

Not by the mean gap (27): with `e^{−νρ} = 1/2`, `T_off = 0`, `T_att = x₀ = 1/2`, `x_need = 1/8`,
the visits `0, 2ρ, 4ρ, …` and `0, ρ, 4ρ, 5ρ, 8ρ, …` both repeat with period `4ρ` with two visits
per period (equal mean gap `2ρ`); the first reference never falls below `1/6 > 1/8`, the second
equals `13/128 < 1/8` at `8ρ`.

The actual visits: on every complete run, each content's native focus selections are at
nonnegative times at least `ρ` apart, and its focus pulse at every `t ≥ 0` is exactly their
visits' pulse; so the tests above apply to the actual gaps, with no schedule supplied.

The transfer (28): on every complete run (every writer live, the actual moving targets), from
every origin `a ≥ 0`, if the actual target stays within `ε` of `T̂` along the run's own pulse on
`(a, a + r]` and the raw activity innovation within `h` on `[a, a + r]`, then
`x̄ − ε(1 − e^{−νr}) − 2h ≤ x ≤ x̄ + ε(1 − e^{−νr}) + 4h` at `a + r`, `x̄` the reference from the
actual `x(a)` along that pulse; so the exact tests at the level raised by `ε + 2h` certify actual
retention on the same event. (29): on every general-noise run with constant activity rows only, from every origin `s` through
`H > 0`, for every event on which each content's target envelope `ε_i` holds and whose failure
chance is at most `ε_T`, all these enclosures hold together with chance at least
`1 − ε_T − 2Σ_i exp(−h_i²/(2G_i²H))`. The envelope's chance is an input of the application, not
a product of the schedule theorem.

Limits as stated: reference targets are comparison data; the certificate is conservative near its
margins and is not a calibrated span. 
Noise scope of L1059: the experiment is an arbitrary native NoiseExperiment.
ActivityRow fixes only the activity amplitudes and identifies their primitive original
drivers; relation and value innovations may depend on state, input and focus and may be
correlated with activity. No bound on their noise or future growth is imposed, and all
writers remain live. The activity-driver identities on the constructed run and every
probabilistic step are proved on an event of probability one in the general-noise ports.
The union-bound certificate does not require independence between activity rows.
-/
@[clause "P2.5" 4]
theorem result_P2_5_4_L1059 : retentionLaw := retention_law

end
end MindFormal.A1059GeneralNoiseLongRun
