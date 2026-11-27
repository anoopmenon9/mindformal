/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.Lock
import MindFormal.Run.A1029AttentionTiming.Pool
import MindFormal.Run.A1029AttentionTiming.Margins
import MindFormal.Chapters.Unplaced.A1029AttentionTiming.WearClocks
import MindFormal.Example.A1029AttentionTiming.ScheduleProb
import MindFormal.Example.A1029AttentionTiming.CommonNoise
import MindTag
set_option linter.style.header false

/-! Paper 2, "Attention can remain on one thought; balanced returns require a changing winner"
(P2.3), on EQUATIONS' mind: finitely many original Brownian sources, activity reflected at zero
only, signed unbounded relations and values, both relation writers, III and D4 live, the native IV
race with its fixed tie order and absolute pause `ρ`. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
universe uΩ uT uΛ uJ uD
open Set MeasureTheory
open scoped NNReal ENNReal

/-- Clause 1: the exact native dwell, its survival and mean, and the endless lock. -/
def dwellLaw : Prop :=
  (∀ {N n : ℕ} {T Λ : Type*} (R : PhysicalNativeReads N n T) (s : PhysicalState N n T Λ)
      (i : Fin N),
      NativeWinner (R.guards true s) (R.scores true s) i ↔
        (R.awarenessBar ≤ mindActivity s.val i ∧
          R.attentionBar ≤ R.attention (physicalReadState i s) ∧
          (∀ j, R.awarenessBar ≤ mindActivity s.val j →
            R.attention (physicalReadState j s) ≤ R.attention (physicalReadState i s)) ∧
          (∀ j, R.awarenessBar ≤ mindActivity s.val j → j < i →
            R.attention (physicalReadState j s) < R.attention (physicalReadState i s)))) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (k : ℕ) (t : ℝ) (i : Fin N), G.event true k = some (t, i) →
      (∀ m : ℕ, (m : ℕ∞) < dwellCount G t i →
        G.event true (k + m) = some (t + m * G.pause true, i)) ∧
      (∀ s : ℝ, 0 ≤ s →
        ENNReal.ofReal s < ENNReal.ofReal (G.pause true) * dwellCount G t i →
          G.pulse (t + s) i = 1) ∧
      pulseDwell G t i = ENNReal.ofReal (G.pause true) * dwellCount G t i ∧
      (∀ M : ℕ, dwellCount G t i = M →
        1 ≤ M ∧ G.pulse (t + M * G.pause true) i = 0 ∧
        ((∃ j, 0 ≤ focusGuard G (t + M * G.pause true) j) → ∃ l, l ≠ i ∧
          G.event true (k + M) = some (t + M * G.pause true, l) ∧
          NativeWinner (focusGuard G (t + M * G.pause true))
            (focusScore G (t + M * G.pause true)) l) ∧
        ((∀ j, focusGuard G (t + M * G.pause true) j < 0) → ∀ s l,
          G.event true (k + M) = some (s, l) → t + M * G.pause true < s))) ∧
  (∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
      [Fintype T] [Fintype Λ] [Fintype J]
      {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uD} Ω (CoordinateIndex (Fin N) n T Λ) J}
      (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N) (P : Measure Ω)
      [IsProbabilityMeasure P],
      (∀ᵐ ω ∂P, ∃ t, (S.globalData ω).event true k = some (t, i)) →
      Measurable (fun ω ↦ slotDwell (S.globalData ω) k i) ∧
      (∀ᵐ ω ∂P, 1 ≤ slotDwell (S.globalData ω) k i) ∧
      (∀ m : ℕ, (∀ ℓ ∈ Finset.Icc 1 m,
          P {ω | (ℓ : ℕ∞) ≤ slotDwell (S.globalData ω) k i} ≠ 0) →
        survival P (fun ω ↦ slotDwell (S.globalData ω) k i) m =
          ∏ ℓ ∈ Finset.Icc 1 m, (1 - hazard P (fun ω ↦ slotDwell (S.globalData ω) k i) ℓ)) ∧
      (∀ m : ℕ, survival P (fun ω ↦ slotDwell (S.globalData ω) k i) m = 0 →
        ∀ m', m ≤ m' → survival P (fun ω ↦ slotDwell (S.globalData ω) k i) m' = 0) ∧
      ∫⁻ ω, pulseDwell (S.globalData ω) (slotTime (S.globalData ω) k) i ∂P =
        ENNReal.ofReal (S.pause true) *
          ∑' m, survival P (fun ω ↦ slotDwell (S.globalData ω) k i) m ∧
      ENNReal.ofReal (S.pause true) ≤
        ∫⁻ ω, pulseDwell (S.globalData ω) (slotTime (S.globalData ω) k) i ∂P ∧
      (∀ π : ℝ≥0∞, (∀ ℓ : ℕ, 1 ≤ ℓ →
          P {ω | (ℓ : ℕ∞) ≤ slotDwell (S.globalData ω) k i} ≠ 0 →
          π ≤ hazard P (fun ω ↦ slotDwell (S.globalData ω) k i) ℓ) →
        ∫⁻ ω, pulseDwell (S.globalData ω) (slotTime (S.globalData ω) k) i ∂P ≤
          ENNReal.ofReal (S.pause true) * π⁻¹) ∧
      (∀ π : ℝ≥0∞, (∀ ℓ : ℕ, 1 ≤ ℓ →
          P {ω | (ℓ : ℕ∞) ≤ slotDwell (S.globalData ω) k i} ≠ 0 →
          hazard P (fun ω ↦ slotDwell (S.globalData ω) k i) ℓ ≤ π) →
        ENNReal.ofReal (S.pause true) * π⁻¹ ≤
          ∫⁻ ω, pulseDwell (S.globalData ω) (slotTime (S.globalData ω) k) i ∂P)) ∧
  (∀ (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε),
      InstanceAdmission (lockMind ρ ε hρ hε) ∧
      (∀ c j, (lockNoise ρ ε hρ hε).matrix c j =
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => if j = c then ε else 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (PageReductions.Flat.Coord 2))
        (hG : CompletedEquationGround G) (s₀ : EquationStart G 2 1 Unit Unit) (ω : Ω),
        let R := (lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
        (∀ t, R.input t = 0) ∧ (∀ k : ℕ, R.event true k = some (k * ρ, 0)) ∧
        dwellCount R 0 0 = ⊤ ∧ pulseDwell R 0 0 = ⊤ ∧ ∀ k t, R.event true k ≠ some (t, 1))

theorem dwell_law : dwellLaw := by
  refine ⟨fun R s i ↦ wins_iff_aware R s i, ?_, ?_, ?_⟩
  · intro N n T Λ _ _ G k t i hk
    refine ⟨fun m hm ↦ run_reselect G hk hm, fun s hs hsN ↦ run_pulse_on G hk hs hsN,
      pulseDwell_eq G hk, fun M hM ↦ run_failure G hk hM⟩
  · intro Ω _ N n T Λ J _ _ _ 𝒩 S k i P _ hsel
    obtain ⟨hD, h1, hmean⟩ := slot_mean_dwell S k i P hsel
    refine ⟨hD, h1, fun m hpos ↦ survival_prod P hD h1 m hpos,
      fun m hm ↦ survival_zero_after P hD hm, hmean, ?_, ?_, ?_⟩
    · rw [hmean, ← mean_eq P hD]
      exact mean_ge P hD h1 _
    · intro π hh
      rw [hmean, ← mean_eq P hD]
      exact (lower_hazard P hD h1 hh _).2
    · intro π hh
      rw [hmean, ← mean_eq P hD]
      exact (upper_hazard P hD h1 hh _).2
  · intro ρ ε hρ hε
    refine ⟨lock_admission ρ ε hρ hε, lock_matrix ρ ε hρ hε, ?_⟩
    intro Ω _ G hG s₀ ω
    obtain ⟨-, hN, hd, hnone⟩ := lock_endless ρ ε hρ hε G hG s₀ ω
    exact ⟨lock_input ρ ε hρ hε G hG s₀ ω, lock_forever ρ ε hρ hε G hG s₀ ω, hN, hd, hnone⟩

/-- **P2.3.1, L1029: the exact native dwell is `ρN`, its survival and mean are (1)–(3), possibly
infinite; complete admitted positive-noise minds under constant input can reselect one thought
forever, so a release does not force a different winner.**

(1) On every physical state, IV's open-race winner test for content `i` (the qualifying set, the
fixed tie order) holds exactly when `i` is aware (`x_i ≥ α`), its score qualifies (`Y_i ≥ ι`), its
score is at least every aware rival's, and it strictly exceeds every aware rival earlier in the
fixed tie order.

(2) On every complete run (every global realization of the five equations: any world, start and
noise case, all writers live), from any native selection of `i` at time `t` (focus slot `k`),
with `N` the first release `t + mρ`, `m ≥ 1`, at which (1) fails for `i` (`N = ⊤` if it never
does): every release before `N` reselects `i` at exactly `t + mρ` (slot `k + m`); the native
pulse of `i` is on throughout `[t, t + ρN)`; the uninterrupted pulse (the first `s ≥ 0` at which
the pulse is off) lasts exactly `ρN`, endlessly when `N = ⊤`. When `N = M` is finite, `M ≥ 1`,
the pulse is off at `t + ρM`; if some content qualifies there, a different content, the race's
qualifying winner, is selected at that very time (the first switch time equals the dwell); if none
qualifies, the next event, if any, is strictly later (IV waits: the pulse ends without a switch).

(3) On the run of every admitted experiment (any noise case), for every slot `k`, content `i` and
every probability law `P` on the sample space concentrated on a selection of `i` at slot `k` (the
conditional law given that selection and any further entering information is one): the dwell
count `N` is a measurable random variable with `N ≥ 1`; `Pr(N > m) = ∏_{ℓ=1}^m (1 − π_ℓ)`, with
`π_ℓ = Pr(N = ℓ)/Pr(N ≥ ℓ)`, whenever each conditioning event has positive probability, and
survival stays zero once it is zero; the mean uninterrupted pulse is `ρ Σ_{m≥0} Pr(N > m)`,
possibly infinite, and at least `ρ`; if every surviving-release hazard is at least `π_*` the mean
is at most `ρ/π_*`, and if every one is at most `π^*` it is at least `ρ/π^*`. No independence or
memoryless approximation is used.

(4) For every refractory period `ρ > 0` and amplitude `ε > 0`, §4's first corner is admitted: two
contents, `ν = σ = 1`, `g = 1/2`, `ψ = [·]₊`, drive `u + q`, positive linear residue `r`, presence
`c(r) = r`, one trace of rate one, one value element with `η = τ = 1`, identity response, both
relation writers at `β = 1/2` with gain one, delivery from content `0`'s input, attention read the
constant `Y ≡ 1` with `α = ι = 0`, output read `x` with bar one; every activity, relation and value
coordinate is loaded on its own independent source at amplitude `ε` (traces carry none). On any
completed ground, from any admitted start, under the constant zero world: on every path the input
is zero at every time, the `k`-th focus event selects content `0` at `kρ` for every `k`, its dwell
count and uninterrupted pulse are infinite, and content `1` is never selected.

Limits as stated: the lock is an existence corner, not a human calibration; constant input does
not determine the hazards. -/
@[clause "P2.3" 1]
theorem result_P2_3_1_L1029 : dwellLaw := dwell_law

/-- Clause 5: the common pool keeps a maintained transformed-input order; qualification and a
change of numerator order have their own tests. -/
def poolLaw : Prop :=
  (∀ {N : ℕ} (σ g : ℝ) (J : Fin N → ℝ), 0 < σ → (∀ k, 0 ≤ J k) → ∀ i j, J j ≤ J i →
      normalizedTarget σ g J j ≤ normalizedTarget σ g J i ∧
      (g ≤ J j / pool σ J →
        normalizedTarget σ g J i - normalizedTarget σ g J j = (J i - J j) / pool σ J) ∧
      ∀ J' : Fin N → ℝ, J' i = J i → J' j = J j → (∀ k, J k ≤ J' k) →
        0 ≤ normalizedTarget σ g J' i - normalizedTarget σ g J' j ∧
        normalizedTarget σ g J' i - normalizedTarget σ g J' j ≤
          normalizedTarget σ g J i - normalizedTarget σ g J j) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (i j : Fin N) (a t₁ : ℝ), 0 ≤ a →
      (∀ s ∈ Icc a t₁, runInput G s j ≤ runInput G s i) →
      mindActivity (G.state a) j ≤ mindActivity (G.state a) i →
      (∀ s ∈ Icc a t₁, G.driver s.toNNReal (.inr (.inl j)) - G.driver a.toNNReal (.inr (.inl j)) =
        G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) →
      (∀ s ∈ Icc a t₁, mindActivity (G.state s) j ≤ mindActivity (G.state s) i) ∧
      ((∀ v, Monotone (fun x : ℝ≥0 ↦ G.reads.attention ⟨(x, v), x.coe_nonneg⟩)) → i < j →
        ((∀ (x : ℝ≥0) v v', G.reads.attention ⟨(x, v), x.coe_nonneg⟩ =
            G.reads.attention ⟨(x, v'), x.coe_nonneg⟩) ∨
          ∀ s ∈ Icc a t₁, mindValue (G.state s) j = mindValue (G.state s) i) →
        (∀ s ∈ Icc a t₁, ¬ NativeWinner (focusGuard G s) (focusScore G s) j) ∧
        ∀ k s, G.event true k = some (s, j) → s ∉ Icc a t₁)) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (i : Fin N) (a t Tp h : ℝ), 0 ≤ a → a ≤ t → 0 ≤ Tp → 0 ≤ h →
      (∀ r ∈ Ioc a t, G.target i r ≤ Tp) →
      (∀ r ∈ Icc a t, |G.driver r.toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ h) →
      mindActivity (G.state t) i ≤
          Tp + (mindActivity (G.state a) i - Tp) * Real.exp (-G.data.activity.ν * (t - a)) +
            4 * h ∧
        (Tp + 4 * h < G.reads.awarenessBar → G.reads.awarenessBar ≤ mindActivity (G.state a) i →
          G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state a) i - Tp) /
            (G.reads.awarenessBar - Tp - 4 * h)) < t - a →
          mindActivity (G.state t) i < G.reads.awarenessBar ∧
            ¬ NativeWinner (focusGuard G t) (focusScore G t) i)) ∧
  (∀ {N n : ℕ} {T Λ : Type*} (d : MindDriftData (Fin N) n T Λ)
      (χ dq : ℝ) (l : Λ), (∀ r, d.residue r = -χ * r l) → (∀ u q v, d.drive u q v = u + dq * q) →
      ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N), u i = u j → q i = 1 →
        q j = 0 →
      let I := rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
        (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s)
      I j - I i = χ * (mindTrace s i l - mindTrace s j l) - dq +
          ∑ k, (mindRelation s j k - mindRelation s i k) * mindActivity s k ∧
        (0 < χ * (mindTrace s i l - mindTrace s j l) - dq +
            ∑ k, (mindRelation s j k - mindRelation s i k) * mindActivity s k →
          I i < I j ∧ assembledInputs d u q s i ≤ assembledInputs d u q s j ∧
          (0 < d.activity.σ →
            normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤
              normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j))) ∧
  (∀ χ : ℝ, InstanceAdmission (PageReductions.Flat.mind (residueParameters χ)) ∧
      (∀ r, (PageReductions.Flat.mind (residueParameters χ)).drift.residue r = -χ * r ()) ∧
      ∀ u q v, (PageReductions.Flat.mind (residueParameters χ)).drift.drive u q v = u + 1 * q)

theorem pool_law : poolLaw := by
  refine ⟨fun σ g J hσ hJ i j hji ↦ ⟨target_mono σ g J hσ hJ hji,
      fun hj ↦ target_sub σ g J hj hji (pool_pos' σ J hσ hJ),
      fun J' hi hj hle ↦ other_inputs σ g J J' hσ hJ hi hj hle hji⟩, ?_, ?_,
    fun d χ dq l hres hdrive u q s i j hu hqi hqj ↦
      input_difference d χ dq l hres hdrive u q s hu hqi hqj,
    fun χ ↦ ⟨residue_admission χ, residue_form χ⟩⟩
  · intro N n T Λ _ _ G i j a t₁ ha hJ hx hξ
    have hord := no_overtake G ha hJ hx hξ
    refine ⟨hord, fun hmono hij hv ↦ ?_⟩
    have hnw : ∀ s ∈ Icc a t₁, ¬ NativeWinner (focusGuard G s) (focusScore G s) j := by
      intro s hs
      exact rival_not_winner G hmono hij (hord s hs) (hv.imp id fun h ↦ h s hs)
    exact ⟨hnw, fun k s he hs ↦ hnw s hs (run_wins_of_event G he)⟩
  · intro N n T Λ _ _ G i a t Tp h ha hat hTp hh hT hξ
    obtain ⟨hup, hloss⟩ := awareness_loss G i ha hat hTp hh hT hξ
    refine ⟨hup, fun hα hx hlog ↦ ?_⟩
    obtain ⟨hxt, hg⟩ := hloss hα hx hlog
    exact ⟨hxt, fun hw ↦ absurd hw.1 (not_le.mpr hg)⟩

/-- **P2.3.5, L1029: the common pool preserves a maintained ordering of transformed inputs and
cannot by itself reverse the winner; loss of qualification and a change of numerator order keep
their own tests.**

(8) For every floor `σ > 0`, bar `g` and nonnegative transformed inputs `J` (the common pool
`P = σ + Σ_k J_k`, every content included, aware or not): `J_j ≤ J_i` gives `T_j ≤ T_i`; when both
targets are positive their difference is `(J_i − J_j)/P`; raising only other pool inputs, `J_i` and
`J_j` fixed, keeps the difference nonnegative and no larger: it may vanish, it is never reversed.

Pathwise, on every complete run, from any time `a ≥ 0` through `t₁`: if `J_j ≤ J_i` throughout (the
run's own complete inputs: drive, residue, links, activities and its native pulse),
`x_j(a) ≤ x_i(a)`, and the two activity innovations have identical increments, then `x_j ≤ x_i`
throughout, the reflection at zero kept. If moreover the attention read is nondecreasing in
activity (as every admitted read is), `i` precedes `j` in the fixed tie order, and the read is
activity-only or the two value contributions coincide, then `j` is never the qualifying winner on
`[a, t₁]` and no native focus event selects `j` there.

(9) On every complete run, an upper bound `T⁺ ≥ 0` on `i`'s actual target over `(a, t]` and a raw
innovation excursion `h` on `[a, t]` give `x_i(t) ≤ T⁺ + (x_i(a) − T⁺)e^{−ν(t−a)} + 4h`; when
`T⁺ + 4h < α ≤ x_i(a)` and `t − a > ν⁻¹ log((x_i(a) − T⁺)/(α − T⁺ − 4h))`, `i` is below awareness
at `t` and is not the qualifying winner there (another aware qualifier may then win; without one IV
is silent).

(10) For every drift with residue `−χ r(λ)` and drive `u + d_q q`, equal external inputs and the
incumbent attended (`q_i = 1`, `q_j = 0`):
`I_j − I_i = χ(r_i − r_j) − d_q + Σ_ℓ (W_{jℓ} − W_{iℓ}) x_ℓ`; a positive right side reverses the
raw order, and then the transformed inputs and the targets are reordered (`J_i ≤ J_j`,
`T_i ≤ T_j`). For every `χ` the flat two-content instance with residue `−χ r` and drive `u + q` is
admitted: this route lies within the locked class, outside the positive-residue choice.

Limits as stated: a switch by the (10) route still needs a positive gated target margin, its
duration and rival eligibility; no automatic alternation follows. -/
@[clause "P2.3" 5]
theorem result_P2_3_5_L1029 : poolLaw := pool_law

/-- Clause 2: the constant-target reference clock (6) and the original-noise margins (4)–(7). -/
def marginLaw : Prop :=
  (∀ (ν Ti Tj : ℝ) (xi xj : ℝ → ℝ), ReferenceEquation ν Ti xi → ReferenceEquation ν Tj xj →
      (∀ t, xi t - xj t = (xi 0 - xj 0 + (Tj - Ti)) * Real.exp (-ν * t) - (Tj - Ti)) ∧
      (0 < ν → 0 < xi 0 - xj 0 → 0 < Tj - Ti → ∀ t,
        (0 < xi t - xj t ↔ t < ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti))) ∧
        (xi t - xj t = 0 ↔ t = ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)))) ∧
      (0 ≤ ν → 0 < xi 0 - xj 0 → Tj - Ti ≤ 0 → ∀ t, 0 ≤ t → 0 < xi t - xj t) ∧
      (0 < ν → 0 < xi 0 - xj 0 → 0 < Tj - Ti → ∀ ρ, 0 < ρ → ∀ m : ℕ, 1 ≤ m →
        (xi (m * ρ) < xj (m * ρ) ↔
          max 1 (⌊ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)) / ρ⌋₊ + 1) ≤ m) ∧
        (xi (m * ρ) ≤ xj (m * ρ) ↔
          max 1 ⌈ν⁻¹ * Real.log (1 + (xi 0 - xj 0) / (Tj - Ti)) / ρ⌉₊ ≤ m))) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (i : Fin N) (a r : ℝ), 0 ≤ a → 0 ≤ r →
      mindActivity (G.state (a + r)) i = targetAvg G i a r + noiseConv G i a r +
        Real.exp (-G.data.activity.ν * r) * regulator G i a r ∧
      ∀ h, (∀ u ∈ Icc 0 r, |innov G i a u| ≤ h) →
        max (targetAvg G i a r - 2 * h) 0 ≤ mindActivity (G.state (a + r)) i ∧
        mindActivity (G.state (a + r)) i ≤ targetAvg G i a r + 4 * h) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (i j : Fin N) (a r hi hj : ℝ), 0 ≤ a → 0 ≤ r →
      (∀ u ∈ Icc 0 r, |innov G i a u| ≤ hi) → (∀ u ∈ Icc 0 r, |innov G j a u| ≤ hj) →
      mindActivity (G.state (a + r)) i - mindActivity (G.state (a + r)) j ≤
        targetAvg G i a r - targetAvg G j a r + (4 * hi + 2 * hj) ∧
      ∀ dT, (∀ u ∈ Icc 0 r, dT ≤ G.target j (a + u) - G.target i (a + u)) →
        mindActivity (G.state (a + r)) i - mindActivity (G.state (a + r)) j ≤
          (mindActivity (G.state a) i - mindActivity (G.state a) j + dT) *
            Real.exp (-G.data.activity.ν * r) - dT + (4 * hi + 2 * hj) ∧
        (4 * hi + 2 * hj < dT →
          0 < mindActivity (G.state a) i - mindActivity (G.state a) j + dT →
          G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state a) i -
            mindActivity (G.state a) j + dT) / (dT - (4 * hi + 2 * hj))) < r →
          mindActivity (G.state (a + r)) i < mindActivity (G.state (a + r)) j)) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ),
      (∀ z, G.reads.attention z = z.val.1) →
      (∀ (i j : Fin N) (s : ℝ), mindActivity (G.state s) i < mindActivity (G.state s) j →
        G.reads.awarenessBar ≤ mindActivity (G.state s) j →
        G.reads.attentionBar ≤ mindActivity (G.state s) j →
        ¬ NativeWinner (focusGuard G s) (focusScore G s) i) ∧
      (∀ (i j : Fin N) (t hi hj dT : ℝ) (m : ℕ), 0 ≤ t → 1 ≤ m →
        (∀ u ∈ Icc 0 (m * G.pause true), dT ≤ G.target j (t + u) - G.target i (t + u)) →
        (∀ u ∈ Icc 0 (m * G.pause true), |innov G i t u| ≤ hi) →
        (∀ u ∈ Icc 0 (m * G.pause true), |innov G j t u| ≤ hj) →
        4 * hi + 2 * hj < dT →
        0 < mindActivity (G.state t) i - mindActivity (G.state t) j + dT →
        G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state t) i -
          mindActivity (G.state t) j + dT) / (dT - (4 * hi + 2 * hj))) < m * G.pause true →
        max G.reads.awarenessBar G.reads.attentionBar ≤
          targetAvg G j t (m * G.pause true) - 2 * hj →
        dwellCount G t i ≤ m) ∧
      (∀ (t : ℝ) (i : Fin N) (m : ℕ) (lo : ℕ → ℝ) (hi : Fin N → ℕ → ℝ),
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → lo ℓ ≤ mindActivity (G.state (t + ℓ * G.pause true)) i) →
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ∀ j, j ≠ i →
          mindActivity (G.state (t + ℓ * G.pause true)) j ≤ hi j ℓ) →
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → max G.reads.awarenessBar G.reads.attentionBar < lo ℓ) →
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ∀ j, j ≠ i → hi j ℓ < lo ℓ) →
        (m : ℕ∞) < dwellCount G t i)) ∧
  (∀ tc ρ : ℝ, 0 ≤ tc → 0 < ρ →
      1 ≤ ⌊tc / ρ⌋₊ + 1 ∧ tc < ((⌊tc / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ∧
        ((⌊tc / ρ⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ tc + ρ) ∧
  (∀ {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
      [Fintype J] (E : AdmittedExperiment Ω N n T Λ J) (s H : ℝ≥0), 0 < H →
      ∀ {D : Type} [Fintype D] (c : D → Fin N) (h G : D → ℝ), (∀ d, 0 < h d) →
      (∀ d, Real.sqrt (loadNormSq (E.constant.matrix (.inr (.inl (c d))))) ≤ G d) →
      1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
        E.ground.μ.real {ω | ∀ d, ∀ r ∈ Icc (0 : ℝ) H,
          |innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r| < h d})

theorem margin_law : marginLaw := by
  refine ⟨fun ν Ti Tj xi xj hi hj ↦ ⟨reference_difference hi hj,
      fun hν hd0 hdT t ↦ reference_crossing hν hi hj hd0 hdT t,
      fun hν hd0 hdT t ht ↦ reference_no_crossing hi hj hd0 hdT t ht hν,
      fun hν hd0 hdT ρ hρ m hm ↦ reference_release hν hρ hi hj hd0 hdT hm⟩,
    fun G i a r ha hr ↦ ⟨window_rep G i ha hr, fun h hh ↦ window_envelope G i ha hr hh⟩,
    fun G i j a r hi hj ha hr hhi hhj ↦ ⟨actual_gap_general G ha hr hhi hhj,
      fun dT hT ↦ ⟨actual_gap G ha hr hT hhi hhj,
        fun hε hd hlog ↦ actual_crossing G ha hr hT hhi hhj hε hd hlog⟩⟩,
    fun G hY ↦ ⟨fun i j s h1 h2 h3 ↦ incumbent_loses G hY h1 h2 h3,
      fun i j t hi hj dT m ht hm hT hhi hhj hε hd hlog hbar ↦
        release_loss G hY ht hm hT hhi hhj hε hd hlog hbar,
      fun t i m lo hi hlo hhi hbar hgap ↦ survival_certificate G hY lo hi hlo hhi hbar hgap⟩,
    fun tc ρ htc hρ ↦ first_grid htc hρ,
    fun E s H hH D _ c h G hh hG ↦ window_excursion E s H hH c h G hh hG⟩

/-- **P2.3.2, L1029: the declared constant-target reference crossing clock (6) and the
original-noise margins (4)–(7) hold with their qualification, release and start branches; they do
not freeze an actual learner.**

(6), a noise-free reference comparison: for any two solutions of I's held-target reference
equation `ẋ = ν(T − x)` with constant targets `T_i, T_j`, the advantage is
`x_i − x_j = (d₀ + d_T)e^{−νt} − d_T`, `d₀ = x_i(0) − x_j(0)`, `d_T = T_j − T_i`. With `ν > 0`,
`d₀ > 0` (the start branch) and `d_T > 0` it is positive before `t* = ν⁻¹ log(1 + d₀/d_T)`, zero at
`t*`, negative after; with `d_T ≤ 0` it stays positive at every finite time. The release branch:
for refractory period `ρ > 0` and every release index `m ≥ 1`, the rival is strictly ahead at
`mρ` exactly when `m ≥ max(1, ⌊t*/ρ⌋ + 1)` (the first losing release when the tie favours the
incumbent) and at least level exactly when `m ≥ max(1, ⌈t*/ρ⌉)` (when it favours the rival).

(4) On every complete run, from every origin `a ≥ 0` (for instance a native selection), with all
writers live: `x_i(a + r) = F(r) + Z(r) + e^{−νr} sup_{0≤u≤r} [−e^{νu}(F + Z)(u)]₊`, where `F` is
the exponential average, from `x_i(a)`, of `i`'s actual moving target and `Z` the exponential
convolution of the raw activity innovation after `a`; reflection is at zero only. (5) A raw
innovation excursion `h` on `[a, a + r]` gives `[F − 2h]₊ ≤ x_i(a + r) ≤ F + 4h`.

(7) With excursions `h_i, h_j`: `x_i − x_j ≤ F_i − F_j + ε_{ij}`, `ε_{ij} = 4h_i + 2h_j` (the mixed
sign form); if the complete targets keep `T_j − T_i ≥ d_T` after the origin, then
`x_i − x_j ≤ (d₀ + d_T)e^{−νr} − d_T + ε_{ij}`, and when `d_T > ε_{ij}` and `d₀ + d_T > 0` every
time later than `ν⁻¹ log[(d₀ + d_T)/(d_T − ε_{ij})]` has `x_j > x_i`. The qualification branch,
with the activity read `Y = x`: a rival strictly ahead whose activity clears both bars makes the
incumbent lose the race, whether the rival or a third content wins; assembled, from a native
selection of `i` at `t`, when the tested release `t + mρ` (`m ≥ 1`) is past that time and (5)'s
lower bound for `j` clears `max(α, ι)` there, the native dwell count is at most `m`. The first
grid point strictly after a time `t_c ≥ 0` is `(⌊t_c/ρ⌋ + 1)ρ`, at most `ρ` later. Conversely,
lower incumbent activity above both bars and above every rival's upper activity at every release
through `m` certifies `m` reselections (`m < N`).

The original-noise confidence: on every admitted constant-noise run, from every origin `s ≥ 0`, for
finitely many activity innovations with amplitude norms at most `G_d`, all excursions stay below
`h_d` through `H` with probability at least `1 − 2Σ_d exp[−h_d²/(2G_d²H)]`.

The actual-run statements hold for every learner: they read its own moving targets, links,
values, traces, input and native pulse; nothing is frozen.

Limits as stated: failure of a sufficient margin is not an impossibility theorem; constant input
supplies neither constant targets nor their ordering. -/
@[clause "P2.3" 2]
theorem result_P2_3_2_L1029 : marginLaw := margin_law

/-- Clause 3: finite mean departure under independent activity noise, (11)–(13), and the lock
under a common activity noise. -/
def departureLaw : Prop :=
  (∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
      [Fintype T] [Fintype Λ] [Fintype J] (E : AdmittedExperiment Ω N n T Λ J) {i j : Fin N}
      {A : Set Ω},
      (∀ z, E.mind.reads.attention z = z.val.1) → E.mind.reads.awarenessBar = 0 →
      E.mind.reads.attentionBar ≤ 0 →
      0 < loadNormSq (E.constant.matrix (.inr (.inl i))) →
      0 < loadNormSq (E.constant.matrix (.inr (.inl j))) →
      ProbabilityTheory.IndepFun
        (fun ω t ↦ loadedSum (E.constant.matrix (.inr (.inl i))) E.ground.brownian t ω)
        (fun ω t ↦ loadedSum (E.constant.matrix (.inr (.inl j))) E.ground.brownian t ω)
        E.ground.μ →
      MeasurableSet[E.ground.filtration 0] A →
      (∀ ω ∈ A, (E.data.toPhysicalNoiseData.globalData ω).event true 0 = some (0, i)) →
      let ρ := E.mind.pause true
      let ν := E.mind.drift.activity.ν
      let Tmax := 1 - E.mind.drift.activity.g
      let ϑ := Real.exp (-ν * ρ)
      let K := Tmax ^ 2 + loadNormSq (E.constant.matrix (.inr (.inl i))) / ν
      let b := (1 - ϑ) * K
      let h := Real.sqrt (loadNormSq (E.constant.matrix (.inr (.inl i)))) *
        Real.sqrt (2 * ρ * Real.log 4)
      let U := ϑ * Real.sqrt (2 * K) + Tmax * (1 - ϑ) + 4 * h
      let V := loadNormSq (E.constant.matrix (.inr (.inl j))) *
        (1 - Real.exp (-2 * ν * ρ)) / (2 * ν)
      let π := 1 / 2 * (ProbabilityTheory.gaussianReal 0 1).real (Ici (U / Real.sqrt V))
      ENNReal.ofReal ρ * E.ground.μ A ≤
          ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ∧
        ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ≤
          ENNReal.ofReal ρ * ((∫⁻ ω in A, ENNReal.ofReal
              (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state 0) i ^ 2)
                ∂E.ground.μ) / ENNReal.ofReal b +
            ENNReal.ofReal (2 / π) * E.ground.μ A) ∧
        ∀ ω ∈ A, ∀ M : ℕ, dwellCount (E.data.toPhysicalNoiseData.globalData ω) 0 i = M →
          ∃ l, l ≠ i ∧
            (E.data.toPhysicalNoiseData.globalData ω).event true M = some (M * ρ, l)) ∧
  (∀ (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε),
      InstanceAdmission (commonMind ρ ε hρ hε) ∧
      (∀ z, (commonMind ρ ε hρ hε).reads.attention z = z.val.1) ∧
      (commonMind ρ ε hρ hε).reads.awarenessBar = 0 ∧
      (commonMind ρ ε hρ hε).reads.attentionBar = 0 ∧
      (commonMind ρ ε hρ hε).activity.σ = 3 ∧ (commonMind ρ ε hρ hε).activity.g = 1 / 2 ∧
      (∀ c j, (PageReductions.NativeBit.constantNoise (commonParameters ρ ε hρ hε)).matrix c j =
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => if j = commonSource c then ε else 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (PageReductions.NativeBit.Coord 2))
        (hG : CompletedEquationGround G) (s₀ : EquationStart G 2 2 Unit Unit),
        (∀ ω, mindActivity (s₀.state ω).val 0 = mindActivity (s₀.state ω).val 1) → ∀ ω : Ω,
        let R := (commonExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω
        (∀ t, R.input t = 0) ∧ (∀ k t, R.target k t = 0) ∧
        (∀ t, mindActivity (R.state t) 1 = mindActivity (R.state t) 0) ∧
        (∀ k : ℕ, R.event true k = some (k * ρ, 0)) ∧ dwellCount R 0 0 = ⊤ ∧
        pulseDwell R 0 0 = ⊤ ∧ ∀ k t, R.event true k ≠ some (t, 1))

theorem departure_law : departureLaw := by
  refine ⟨?_, ?_⟩
  · intro Ω _ N n T Λ J _ _ _ E i j A hY hα hι hGi hGj hind hA hsel
    have h := departure_mean E hY hα hι hGi hGj hind hA hsel
    exact ⟨h.1, h.2, fun ω hω M hM ↦ departure_other E hY hα hι (hsel ω hω) hM⟩
  · intro ρ ε hρ hε
    refine ⟨PageReductions.NativeBit.admission _, fun _ ↦ rfl, rfl, rfl, rfl, rfl,
      common_matrix ρ ε hρ hε, ?_⟩
    intro Ω _ G hG s₀ hstart ω
    obtain ⟨hin, -, hN, hd, hnone⟩ := common_endless ρ ε hρ hε G hG s₀ hstart ω
    exact ⟨hin, fun k t ↦ common_target ρ ε hρ hε G hG s₀ ω k t,
      common_equal ρ ε hρ hε G hG s₀ hstart ω, common_forever ρ ε hρ hε G hG s₀ hstart ω,
      hN, hd, hnone⟩

/-- **P2.3.3, L1029: in the continuously eligible activity-read subclass with independent
positive constant activity innovations, departure has the explicit finite conditional mean bound
(13) from each finite specified state; nonzero coordinate noise alone does not suffice.**

(11)–(13) On the run of every admitted constant-noise experiment (any constructed world, any
measurable start, every constant loading of the original sources, all writers live, activity
reflected at zero only) in the continuously eligible activity-read subclass, attention read
`Y = x`, awareness bar `α = 0` and attention bar `ι ≤ 0` (every content is always eligible and
every release `mρ` is an event): let the incumbent `i` and a rival `j` have activity loading rows
of positive norms `G_i, G_j` whose loaded drivers are independent; other noises may be
correlated with them. With `ρ` the focus pause, `ϑ = e^{−νρ}`, `T_max = 1 − g`,
`K_i = T_max² + G_i²/ν`, `b_i = (1 − ϑ)K_i`, `R_i = √(2K_i)`, `h_i = G_i√(2ρ log 4)`,
`U_i = ϑR_i + T_max(1 − ϑ) + 4h_i`, `V_j = G_j²(1 − e^{−2νρ})/(2ν)` and
`π_i^switch = ½Φ̄(U_i/√V_j)`, `Φ̄` the standard normal upper tail: conditional on the state and
history at the initial selection, that is, for every event `A` known at time zero on which `i` is
the time-zero selection, the uninterrupted dwell `d_i = ρN` satisfies
`ρ Pr(A) ≤ E[1_A d_i] ≤ ρ(E[1_A x_i(0)²]/b_i + 2 Pr(A)/π_i^switch)`, finite whenever
`E[1_A x_i(0)²]` is; from a specified state (`A` the whole space)
`ρ ≤ E d_i ≤ ρ(x_i(0)²/b_i + 2/π_i^switch) < ∞`. The first other selection is at the dwell's
end: when `N = M` is finite, the release `Mρ` selects a content `l ≠ i`, so `d^other = d^pulse`.

Nonzero coordinate noise alone does not suffice (§4's second corner): for every pause `ρ > 0` and
amplitude `ε > 0`, the admitted two-content mind with `Y = x`, `α = ι = 0`, bounded transform
`ψ(z) = [z]₊/(1 + [z]₊)`, `σ = 3`, `g = 1/2`, zero world, every activity, relation and value
coordinate loaded at amplitude `ε` and both activity coordinates on one common source: on every
complete run (any ground, any start with equal initial activities, every path) the input is
zero, both targets are zero, the two activity paths coincide, content `0` is selected at every
release `kρ`, its dwell count and uninterrupted pulse are infinite, and content `1` is never
selected. -/
@[clause "P2.3" 3]
theorem result_P2_3_3_L1029 : departureLaw := departure_law

/-- Clause 4: value wear with every other term retained, (14)–(21). -/
def wearLaw : Prop :=
  (∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N : ℕ} {Λ : Type uΛ} {J : Type uJ} [Fintype Λ]
      [Fintype J] {𝒩 : NoiseCase.{uΩ, max uΛ 0, uJ, uD} Ω (CoordinateIndex (Fin N) 1 Unit Λ) J}
      (E : NoiseExperiment Ω N 1 Unit Λ J 𝒩), (∀ δ, E.mind.response δ = δ) →
      ∀ (ω : Ω) (i : Fin N) (a : ℝ), 0 ≤ a →
      let G := E.data.toPhysicalNoiseData.globalData ω
      (∀ s, 0 ≤ s → val G i (a + s) = val G i a +
        (∫ u in (0 : ℝ)..s, (G.data.η 0 * pres G i (a + u) *
          (presRate G i (a + u) - pres G i (a + u) / G.data.τ ()) * val G i (a + u) +
            G.data.η 0 * pres G i (a + u) * otherForcing G i (a + u))) + valInnov G i a s) ∧
      ∀ t Cp hv, 0 ≤ t → (∀ s ∈ Icc 0 t, pres G i (a + s) ≤ Cp) →
        (∀ s ∈ Icc 0 t, |valueInnovation (G.data.η 0) (fun u ↦ pres G i (a + u))
          (fun u ↦ presRate G i (a + u)) (valInnov G i a) s| ≤ hv) →
        |val G i (a + t)| ≤ Real.exp (G.data.η 0 * (Cp ^ 2 - pres G i a ^ 2) / 2) * |val G i a| *
            Real.exp (-(G.data.η 0 / G.data.τ ()) * ∫ s in (0 : ℝ)..t, pres G i (a + s) ^ 2) +
          Real.exp (G.data.η 0 * Cp ^ 2 / 2) *
            (G.data.η 0 * (∫ s in (0 : ℝ)..t, pres G i (a + s) * |otherForcing G i (a + s)|) +
              2 * hv)) ∧
  (∀ (η τ : ℝ) (C Cd v : ℝ → ℝ), (∀ s, HasDerivAt C (Cd s) s) →
      (∀ s, HasDerivAt v (η * (C s * Cd s - C s ^ 2 / τ) * v s) s) → ∀ t,
      v t = v 0 * Real.exp (η / 2 * (C t ^ 2 - C 0 ^ 2) - η / τ * ∫ s in (0 : ℝ)..t, C s ^ 2)) ∧
  (∀ X χ Γ v0 E η τ L P x v : ℝ, 0 < η → 0 < τ → x ≤ X →
      |v| ≤ Γ * |v0| * Real.exp (-(η / τ) * P) + E → 0 ≤ Γ → 0 < L - X - |χ| * E →
      (0 < |χ| * Γ * |v0| → τ / η * Real.log (|χ| * Γ * |v0| / (L - X - |χ| * E)) ≤ P) →
      x + χ * v ≤ L) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (i : Fin N) (l : Λ), 0 < G.data.rate l → ∀ a t, 0 ≤ a → 0 ≤ t →
      mindTrace (G.state a) i l ^ 2 / (2 * G.data.rate l) *
          (1 - Real.exp (-2 * G.data.rate l * t))
        ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2 ∧
      (∀ Q, 0 < Q → 0 < mindTrace (G.state a) i l →
        Q < mindTrace (G.state a) i l ^ 2 / (2 * G.data.rate l) →
        exposureClock (G.data.rate l) (mindTrace (G.state a) i l) Q ≤ t →
        Q ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2) ∧
      (∀ Q Cm, 0 < Cm → (∀ s ∈ Icc 0 t, Cm ≤ mindTrace (G.state (a + s)) i l) → Q / Cm ^ 2 ≤ t →
        Q ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2)) ∧
  (∀ {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (k : ℕ) (t : ℝ) (i : Fin N) (m : ℕ), G.event true k = some (t, i) → 1 ≤ m →
      G.reads.attention (physicalReadState i (G.realPath (t + m * G.pause true))) <
        G.reads.attentionBar →
      (∀ ℓ, 1 ≤ ℓ → ℓ < m → releaseWins G t i ℓ) →
      dwellCount G t i = m ∧
      ((∃ j, 0 ≤ focusGuard G (t + m * G.pause true) j) → ∃ l, l ≠ i ∧
        G.event true (k + m) = some (t + m * G.pause true, l)) ∧
      ((∀ j, focusGuard G (t + m * G.pause true) j < 0) → ∀ s l,
        G.event true (k + m) = some (s, l) → t + m * G.pause true < s)) ∧
  (∀ (η τ C0 κ0 X χ L : ℝ) (v : ℝ → ℝ), 0 < η → 0 < τ → 0 < C0 →
      (∀ s, HasDerivAt v (η * C0 * (κ0 - C0 * v s / τ)) s) →
      (∀ t, v t = τ * κ0 / C0 + (v 0 - τ * κ0 / C0) * Real.exp (-(η * C0 ^ 2 / τ) * t)) ∧
      (L ≤ X + χ * (τ * κ0 / C0) → L < X + χ * v 0 → ∀ t, 0 ≤ t → L < X + χ * v t) ∧
      (X + χ * (τ * κ0 / C0) < L → L < X + χ * v 0 →
        X + χ * v ((η * C0 ^ 2 / τ)⁻¹ * Real.log ((X + χ * v 0 - (X + χ * (τ * κ0 / C0))) /
          (L - (X + χ * (τ * κ0 / C0))))) = L)) ∧
  (∀ (M : ℕ) (η τ : ℝ) (C : Fin M → ℝ) (v : Fin M → ℝ → ℝ), 0 < τ →
      (∀ i s, HasDerivAt (v i) (η * C i * (-(∑ j, C j * v j s) / τ)) s) →
      (0 < ∑ j, C j ^ 2 → ∀ i t, v i t = v i 0 - C i * (∑ j, C j * v j 0) / (∑ j, C j ^ 2) *
        (1 - Real.exp (-(η / τ * ∑ j, C j ^ 2) * t))) ∧
      (∀ c : ℝ, c ≠ 0 → 0 < M → (∀ j, C j = c) → ∀ i j t, v i t - v j t = v i 0 - v j 0)) ∧
  (∀ (η τ : ℝ) (v : Fin 2 → ℝ → ℝ), 0 < τ →
      (∀ i s, HasDerivAt (v i) (η * 1 * (-(∑ j, 1 * v j s) / τ)) s) →
      v 0 0 = 2 → v 1 0 = -2 → ∀ i t, v i t = v i 0)

theorem wear_law : wearLaw := by
  refine ⟨?_, fun η τ C Cd v hC hv t ↦ wear_reference hC hv t,
    fun X χ Γ v0 E η τ L P x v hη hτ hx hv hΓ hm hP ↦ score_clock hη hτ hx hv hΓ hm hP,
    fun G i l hlam a t ha ht ↦ exposure_window G i l hlam ha ht,
    fun G k t i m hk hm hY hprev ↦ wear_ending G hk hm hY hprev,
    fun η τ C0 κ0 X χ L v hη hτ hC0 hv ↦ ⟨delivery_reference hτ hC0 hv,
      (delivery_prevents hη hτ hC0 hv).1, (delivery_prevents hη hτ hC0 hv).2⟩,
    fun M η τ C v hτ hv ↦ ⟨fun hC i t ↦ shared_reference hτ C v hv hC i t,
      fun c hc hM hCc i j t ↦ by
        have hv' : ∀ i s, HasDerivAt (v i) (η * c * (-(∑ j, c * v j s) / τ)) s := by
          intro i s; simpa [hCc] using hv i s
        exact shared_reference_equal hτ hc hM v hv' i j t⟩,
    fun η τ v hτ hv h0 h1 i t ↦ shared_reference_example hτ v hv h0 h1 i t⟩
  intro Ω _ N Λ J _ _ 𝒩 E hresp ω i a ha
  obtain ⟨hc, hp0⟩ := admitted_presence E
  refine ⟨fun s hs ↦ value_window _ hresp i ha hs, fun t Cp hv ht hCp hN ↦ ?_⟩
  exact value_wear_run _ hresp hc hp0 (E.admission.learning_positive 0)
    (E.admission.horizon_positive ()) i ha ht hCp hN

/-- **P2.3.4, L1029: the full value-wear identity and (17)–(20) retain primary deliveries, every
other prediction, presence and original noise; an end of a lock becomes a switch only with another
eligible thought, and wear may be prevented by those other terms.**

(14)–(15) On the run of every admitted experiment (any noise case) in the scalar class (one value
element, one horizon, identity response), for every content `i` and every origin `a ≥ 0` (for
instance a native selection), with every writer live and no content deleted:
`v_i(a + s) = v_i(a) + ∫₀^s [η C_i(Ċ_i − C_i/τ) v_i + η C_i Ω_i] + ξ^v_i`, where `C_i = c(r_i)` is
the actual presence, `Ċ_i` its rate through D4, `ξ^v_i` the original value innovation, and
`Ω_i = κ(u_B) + Σ_{j≠i}(Ċ_j − C_j/τ) v_j` the primary delivery plus every other content's
prediction. (16)–(17) If `C_i ≤ C₊` and the transformed innovation `N_i = ∫ e^{−ηC_i²/2} dξ^v_i`
stays within `h_v` on `[a, a + t]`:
`|v_i(a + t)| ≤ e^{η(C₊² − C_i(a)²)/2} |v_i(a)| e^{−(η/τ)∫C_i²} + e^{ηC₊²/2}(η∫C_i|Ω_i| + 2h_v)`.

(18) The noise-free one-content, zero-delivery reference: every solution of `v̇ = η(CĊ − C²/τ)v`
is `v(0) exp[η(C(t)² − C(0)²)/2 − (η/τ)∫₀^t C²]`, initial amplification included. (19) With
`x ≤ X⁺`, that bound and a positive margin `L − X⁺ − |χ|E`, exposure `∫C² ≥ Q = (τ/η) log(|χ|Γ|v(0)|
/(L − X⁺ − |χ|E))` gives `Y = x + χv ≤ L` (immediately when the numerator vanishes). (20) On every
complete run, with presence `c(r) = r(λ)`, `λ > 0`: the exposure from `a` is at least
`C_i(a)²/(2λ)(1 − e^{−2λt})`, reaching `Q ∈ (0, C_i(a)²/(2λ))` by
`t_wear = −log(1 − 2λQ/C_i(a)²)/(2λ)`; a verified floor `C_i ≥ C₋ > 0` reaches `Q` by `Q/C₋²`.

An ending is not a switch: from a native selection of `i` at `t`, if `i` won every earlier release
and its score is below `ι` at `t + mρ`, its dwell count is exactly `m`; a different content is
selected at that release exactly when some content qualifies there; otherwise the next event, if
any, is strictly later.

The other terms can prevent wear (reference comparisons): with constant presence `C₀ > 0` and
constant delivery `κ₀`, `v(t) = v_∞ + (v(0) − v_∞)e^{−μt}`, `μ = ηC₀²/τ`, `v_∞ = τκ₀/C₀`; with
frozen activity, a limit `X + χv_∞` at or above `L` and a start above `L` keep `Y` above `L` at
every time, and when `Y(0) > L > Y_∞` the equality time is `μ⁻¹ log((Y(0) − Y_∞)/(L − Y_∞))`.
(21) With constant presences and zero delivery,
`v_i(t) = v_i(0) − C_i S_v(0)/ΣC_j² · (1 − e^{−(η/τ)ΣC_j² t})`; with equal presences every
value difference is constant, and presences `(1, 1)` with values
`(2, −2)` discount neither value.

Limits as stated: sufficient times, not exact first switches; the scalar identity-response class is
the one the formulas need. -/
@[clause "P2.3" 4]
theorem result_P2_3_4_L1029 : wearLaw := wear_law

/-- Clause 6: the visit tests are needed and are jointly consistent with the locked class. -/
def scheduleLaw : Prop :=
  (∀ {N : ℕ} (g f : ℝ → Fin N → ℝ) (H ρ : ℝ) (Sch : NativeSchedule g f H ρ),
      Sch.release 0 = 0 ∧
      (∀ n t' w', (Sch.search n).event = some (t', w') → Sch.release (n + 1) = t' + ρ) ∧
      ∀ n t w, t ≤ H → ((Sch.search n).event = some (t, w) ↔
        Sch.release n ≤ t ∧ NativeWinner (g t) (f t) w ∧
          ∀ s, Sch.release n ≤ s → s < t → ∀ j, g s j < 0)) ∧
  (∀ (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε), InstanceAdmission (lockMind ρ ε hρ hε) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (PageReductions.Flat.Coord 2))
        (hG : CompletedEquationGround G) (s₀ : EquationStart G 2 1 Unit Unit) (ω : Ω) (k : ℕ)
        (t : ℝ), ((lockExperiment ρ ε hρ hε G hG s₀).data.toPhysicalNoiseData.globalData ω).event
          true k ≠ some (t, 1)) ∧
  (∀ S : Schedule, InstanceAdmission S.mind ∧
      (∀ c j, S.noise.matrix c j =
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => if j = c then S.parameters.noise c else 0) ∧
      (∀ c, 0 < S.parameters.noise c) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
        (hG : CompletedEquationGround G),
        (∀ ω t, (S.run G hG ω).input t = 0) ∧
        (∀ ω, S.Corridor G hG ω → ∀ m : Fin (S.ms + 1),
          (S.run G hG ω).event true m = some (m * S.ρ, S.word m) ∧
          (∀ j, j ≠ S.word m → S.runScore G hG ω j (m * S.ρ) + 1 / 2 <
            S.runScore G hG ω (S.word m) (m * S.ρ)) ∧
          S.bar + 7 / 4 < S.runScore G hG ω (S.word m) (m * S.ρ)) ∧
        (∀ ω, S.Corridor G hG ω → ∀ i, ∀ t ∈ Icc 0 S.horizon,
          S.α + 1 / 2 ≤ mindActivity ((S.run G hG ω).state t) i) ∧
        1 - (2 * S.count * Real.exp (-((1 / 4) ^ 2 / (2 * S.Gx ^ 2 * S.horizon))) +
            4 * S.count * Real.exp (-(S.hv ^ 2 / (2 * S.Gv ^ 2 * S.horizon)))) ≤
          G.μ.real {ω | S.Corridor G hG ω} ∧
        ∀ ε (hε : 0 < ε) (hε1 : ε < 1),
          1 - ε ≤ G.μ.real {ω | (S.tuned ε hε hε1).Corridor G hG ω})

theorem schedule_law : scheduleLaw := by
  refine ⟨fun g f H ρ Sch ↦ ⟨Sch.initial_release, fun n t' w' he ↦ Sch.next_release n t' w' he,
      fun n t w htH ↦ event_iff Sch htH⟩,
    fun ρ ε hρ hε ↦ ⟨lock_admission ρ ε hρ hε, fun G hG s₀ ω k t ↦
      (lock_endless ρ ε hρ hε G hG s₀ ω).2.2.2 k t⟩, fun S ↦ ?_⟩
  refine ⟨S.admission, fun c j ↦ ?_, S.parameters.noise_pos, fun G hG ↦ ?_⟩
  · rcases c with c | (c | (c | c)) <;> rfl
  · refine ⟨S.run_input G hG, fun ω hc m ↦ ?_, fun ω hc i t ht ↦ S.aware G hG hc i ht,
      S.corridor_probability G hG, fun ε hε hε1 ↦ S.tuned_probability G hG hε hε1⟩
    obtain ⟨-, hgap, hbar⟩ := S.winner G hG hc m
    exact ⟨S.schedule_events G hG hc m, hgap, hbar⟩

/-- **P2.3.6, L1029: balanced return does not follow from I–V: the complete winner, availability
and timing tests of 05.26 are needed. They are jointly consistent with the original class,
including zero constant input and positive noise, by a finite native schedule construction with the
checked margins and confidence.**

The tests (05.26's native premise, necessary and sufficient). For every native schedule (any
guards and scores, horizon `H`, pause `ρ`): the first slot opens at zero and each later slot `ρ`
after the actual preceding event; and a slot's event is the proposed visit `(t, w)`, `t ≤ H`,
exactly when the slot is open by `t`, `w` passes (1) at `t` (aware, qualifying, maximal, first in
the fixed tie order among equals), and no content qualifies anywhere between the slot's release
and `t`. A proposed sequence of visits is realized exactly when this holds visit by visit; the
waiting condition is vacuous at spacing `ρ`.

Not from I–V: in the admitted constant-read corner (every required noise present, every writer
live, constant zero input), content `1` is never selected on any path, so no balanced return
follows from the equations.

The construction (22)–(26). For every schedule datum (any `N = k + 2 ≥ 2` contents, any
`ms ≥ 1`, any prescribed winner word `w_0, …, w_ms` (balanced rounds included), any refractory
period `ρ > 0`, any awareness bar `α ≥ 0`, any positive activity and value amplitudes): the
instance is admitted (two value elements, one horizon `τ = 1`, one trace of rate one, the cubic
presence with plateau `c = 1` above trace one, learning rate `η = 1/(4N²H)`, `H = msρ`, identity
response, drive `u + q`, positive residue, both relation writers at `β = 1/2`, the readout (24)
for the word's data (22)–(23), threshold `ι = −3ms − 1`); every activity, relation and value
coordinate is loaded on its own independent source at a positive amplitude; the world supplies
zero input at every time. On the corridor event (every activity innovation within `1/4`, every value
innovation within `h_v = 1/(64 L_Y)` through `H`), on every ground: the `m`-th focus event of the
actual run selects `w_m` at `mρ` for every `m ≤ ms`, every rival's score is more than `1/2` below
the winner's and the winner's score exceeds `ι` by more than `7/4`, and every content stays above
`α + 1/2` throughout `[0, H]`. The corridor event has probability at least
`1 − 2N e^{−(1/4)²/(2G_x²H)} − 4N e^{−h_v²/(2G_v²H)}`, and for every failure allowance
`ε ∈ (0, 1)` the amplitudes `G_x = (1/4)/√(2H log(6N/ε))`, `G_v = h_v/√(2H log(6N/ε))` give
probability at least `1 − ε`.

Limits as stated: ordered initial values, the presence plateau, the chosen readout, the finite
horizon and the noise margins are declared resources; repeating the construction for longer
horizons does not give one fixed noisy mind an infinite exact tour. -/
@[clause "P2.3" 6]
theorem result_P2_3_6_L1029 : scheduleLaw := schedule_law

end
end MindFormal.A1029AttentionTiming
