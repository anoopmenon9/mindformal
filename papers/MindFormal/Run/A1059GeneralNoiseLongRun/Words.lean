/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Words
import MindFormal.Run.A1059GeneralNoiseLongRun.Cover

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The word block length `nρ`. -/
def wordLen (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (len : ℕ) : ℝ≥0 := len * pauseN E

/-- The word plan of the run's activity innovations. -/
def wordW (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N)
    (i : Fin N) : ℝ → ℝ :=
  wordPath E.mind.drift.activity.ν (E.mind.pause true) (coverR E) (1 - E.mind.drift.activity.g)
    Fb w i

/-- Its Lipschitz constants. -/
def wordWLip (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N)
    (i : Fin N) : ℝ≥0 :=
  planLip E.mind.drift.activity.ν len
    (fun ℓ ↦ wordAmp (1 - E.mind.drift.activity.g) Fb
      (Real.exp (-E.mind.drift.activity.ν * E.mind.pause true))
      (wordM (coverR E) (1 - E.mind.drift.activity.g) Fb
        (Real.exp (-E.mind.drift.activity.ν * E.mind.pause true)) ℓ))
    (fun ℓ ↦ wordDir w ℓ i)

/-- The word's cylinder price. -/
def wordPrice (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N) :
    ℝ := planPrice E (wordWLip E Fb w) (wordLen E len)

theorem wordLen_pos (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] {len : ℕ} (hlen : 0 < len) :
    0 < wordLen E len := by
  unfold wordLen
  exact mul_pos (by exact_mod_cast hlen) (pauseN_pos E)

theorem wordW_lipschitz (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) {len : ℕ}
    (w : Fin len → Fin N) (i : Fin N) : LipschitzWith (wordWLip E Fb w i) (wordW E Fb w i) :=
  planPath_lipschitz _ _ _ _ _

theorem wordW_zero (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) {len : ℕ}
    (w : Fin len → Fin N) (i : Fin N) : wordW E Fb w i 0 = 0 :=
  planPath_zero (E.admission.pause_positive true).le _ _ _

/-- A successful word block from release `m` selects the word at releases `m + 1, …, m + n`. -/
theorem word_success (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : E.mind.reads.awarenessBar = 0) (hι : E.mind.reads.attentionBar ≤ -Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    {len : ℕ} (hlen : 0 < len) (w : Fin len → Fin N) (m₀ k : ℕ) {ω : Ω}
    (hg : ActivityGood E ω)
    (hS : ω ∈ planS E (wordW E Fb w) (wordLen E len) ((m₀ : ℝ≥0) * pauseN E) k) :
    ∀ ℓ : Fin len, (E.data.toPhysicalNoiseData.globalData ω).event true (m₀ + k * len + ℓ + 1) =
      some (((m₀ + k * len + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ) := by
  have hN : 0 < N := Fin.pos (w ⟨0, hlen⟩)
  obtain ⟨-, -, -, -, hpath⟩ := plan_blocks E hpos hind hN (wordW E Fb w) (wordWLip E Fb w)
    (wordW_lipschitz E Fb w) (wordW_zero E Fb w) (wordLen_pos E hlen) ((m₀ : ℝ≥0) * pauseN E)
  obtain ⟨hx, hξ⟩ := hpath ω hg k hS
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hp : ((pauseN E : ℝ≥0) : ℝ) = G.pause true := rfl
  have hcast : (((m₀ : ℝ≥0) * pauseN E + k * wordLen E len : ℝ≥0) : ℝ) =
      ((m₀ + k * len : ℕ) : ℝ) * G.pause true := by
    simp only [wordLen, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hp]; push_cast; ring
  have hL : ((wordLen E len : ℝ≥0) : ℝ) = len * G.pause true := by
    simp only [wordLen, NNReal.coe_mul, NNReal.coe_natCast, hp]
  rw [hcast, hL] at hξ
  have hY' : ∀ z, G.reads.attention z = z.val.1 + F z.val.2 := hY
  have hx' : ∀ i, mindActivity (G.state (((m₀ + k * len : ℕ) : ℝ) * G.pause true)) i ≤
      coverR E := fun i ↦ by
    have := hx i
    unfold act at this
    rwa [hcast] at this
  exact word_pathwise G F hY' hF hα hι w (Real.sqrt_nonneg _) hx' hξ

/-- **Positive conditional cylinders.** From every release `m` with activity moment at most
`2𝒳*`, every event known there contains the word at the next `n` releases with conditional
chance at least the explicit `𝔭_w > 0`. -/
theorem word_cylinder (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : E.mind.reads.awarenessBar = 0) (hι : E.mind.reads.attentionBar ≤ -Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    {len : ℕ} (hlen : 0 < len) (w : Fin len → Fin N) (m₀ : ℕ) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration ((m₀ : ℝ≥0) * pauseN E)] A)
    (hAX : ∀ ω ∈ A, actMoment E ((m₀ : ℝ≥0) * pauseN E) ω ≤ 2 * momentStar E) :
    0 < wordPrice E Fb w ∧
      ENNReal.ofReal (wordPrice E Fb w) * E.ground.μ A ≤ E.ground.μ (A ∩ {ω | ∀ ℓ : Fin len,
        (E.data.toPhysicalNoiseData.globalData ω).event true (m₀ + ℓ + 1) =
          some (((m₀ + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ)}) := by
  have hN : 0 < N := Fin.pos (w ⟨0, hlen⟩)
  obtain ⟨-, -, -, hmin, -⟩ := plan_blocks E hpos hind hN (wordW E Fb w) (wordWLip E Fb w)
    (wordW_lipschitz E Fb w) (wordW_zero E Fb w) (wordLen_pos E hlen) ((m₀ : ℝ≥0) * pauseN E)
  refine ⟨tubePrice_pos (wordLen_pos E hlen) (tubeRadius_pos E one_pos) _,
    (hmin A hA hAX).trans (measure_mono_ae ?_)⟩
  filter_upwards [activity_good_ae E] with ω hg hω
  refine ⟨hω.1, fun ℓ ↦ ?_⟩
  have h := word_success E F hY hF hα hι hpos hind hlen w m₀ 0 hg (by simpa using hω.2) ℓ
  simpa using h

/-- **Every finite word recurs, (19).** In the continuously eligible subclass, almost surely, every
finite word of contents is selected at consecutive native releases after every release. -/
theorem word_recurrence (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : E.mind.reads.awarenessBar = 0) (hι : E.mind.reads.attentionBar ≤ -Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ (len : ℕ) (w : Fin len → Fin N) (m₀ : ℕ), ∃ m, m₀ ≤ m ∧
      ∀ ℓ : Fin len, (E.data.toPhysicalNoiseData.globalData ω).event true (m + ℓ + 1) =
        some (((m + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ) := by
  have hgood := activity_good_ae E
  rw [ae_all_iff]; intro len
  rcases Nat.eq_zero_or_pos len with h0 | hlen
  · subst h0
    exact Filter.Eventually.of_forall fun ω w m₀ ↦ ⟨m₀, le_rfl, fun ℓ ↦ ℓ.elim0⟩
  rw [ae_all_iff]; intro w
  rw [ae_all_iff]; intro m₀
  have hN : 0 < N := Fin.pos (w ⟨0, hlen⟩)
  have h0 := (plan_blocks E hpos hind hN (wordW E Fb w) (wordWLip E Fb w)
    (wordW_lipschitz E Fb w) (wordW_zero E Fb w) (wordLen_pos E hlen)
    ((m₀ : ℝ≥0) * pauseN E)).2.1
  have hall : ∀ᵐ ω ∂E.ground.μ, ∃ M, ω ∉ unfinished univ
      (planS E (wordW E Fb w) (wordLen E len) ((m₀ : ℝ≥0) * pauseN E)) M := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simp only [not_exists, not_not, mem_ofPred_eq] at hω
    exact mem_iInter.mpr hω
  filter_upwards [hgood, hall] with ω hg hω
  obtain ⟨M, hM⟩ := hω
  obtain ⟨k, -, hS⟩ := exists_success (mem_univ ω) hM
  exact ⟨m₀ + k * len, by omega, word_success E F hY hF hα hι hpos hind hlen w m₀ k hg hS⟩


end
end MindFormal.A1059GeneralNoiseLongRun
