/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Cover
set_option linter.style.header false

/-! Paper 2, long-run attention, (19): every finite winner word in the continuously eligible
subclass (`α = 0`, `ι ≤ −J`). There every content always qualifies, so IV selects at exactly
`0, ρ, 2ρ, …`. Segment `ℓ` of a word block lasts one pause; its plan raises the activity
innovation of the word's `ℓ`-th letter with slope `νb_ℓ` and lowers every other. The amplitudes
grow with the activity bound carried from segment to segment, (19)'s recursion. On the block's
success the word is selected at the block's consecutive releases. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Segment `ℓ`'s sign for content `i` in the word `w`. -/
def wordDir {len : ℕ} (w : Fin len → Fin N) (ℓ : ℕ) (i : Fin N) : ℝ :=
  if h : ℓ < len then (if i = w ⟨ℓ, h⟩ then 1 else -1) else 0

/-- (19)'s amplitude for an activity bound `M`: `b = T⁺ + Mϑ/(1 − ϑ) + (9 + 2J)/(1 − ϑ)`. -/
def wordAmp (Tp Fb ϑ M : ℝ) : ℝ := Tp + M * ϑ / (1 - ϑ) + (9 + 2 * Fb) / (1 - ϑ)

/-- (19)'s activity bound before segment `ℓ`: `𝔘_0 = ℜ`, `𝔘_{ℓ+1} = max(𝔘_ℓ, T⁺ + b_ℓ) + 4`. -/
def wordM (R Tp Fb ϑ : ℝ) : ℕ → ℝ
  | 0 => R
  | ℓ + 1 => max (wordM R Tp Fb ϑ ℓ) (Tp + wordAmp Tp Fb ϑ (wordM R Tp Fb ϑ ℓ)) + 4

theorem wordM_nonneg {R Tp Fb ϑ : ℝ} (hR : 0 ≤ R) (ℓ : ℕ) : 0 ≤ wordM R Tp Fb ϑ ℓ := by
  induction ℓ with
  | zero => exact hR
  | succ ℓ ih =>
    simp only [wordM]
    have := le_max_left (wordM R Tp Fb ϑ ℓ) (Tp + wordAmp Tp Fb ϑ (wordM R Tp Fb ϑ ℓ))
    linarith

/-- The word plan of content `i`'s activity innovation. -/
def wordPath (ν ρ R Tp Fb : ℝ) {len : ℕ} (w : Fin len → Fin N) (i : Fin N) : ℝ → ℝ :=
  planPath ν ρ len
    (fun ℓ ↦ wordAmp Tp Fb (Real.exp (-ν * ρ)) (wordM R Tp Fb (Real.exp (-ν * ρ)) ℓ))
    (fun ℓ ↦ wordDir w ℓ i)

/-- **The word block selects the word at its consecutive releases.** -/
theorem word_pathwise (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : G.reads.awarenessBar = 0) (hι : G.reads.attentionBar ≤ -Fb) {len : ℕ}
    (w : Fin len → Fin N) {m₀ : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, mindActivity (G.state (m₀ * G.pause true)) i ≤ R)
    (hξ : ∀ i, ∀ r ∈ Icc (m₀ * G.pause true) (m₀ * G.pause true + len * G.pause true),
      |G.driver r.toNNReal (.inr (.inl i)) -
        G.driver (m₀ * G.pause true).toNNReal (.inr (.inl i)) -
        wordPath G.data.activity.ν (G.pause true) R (1 - G.data.activity.g) Fb w i
          (r - m₀ * G.pause true)| ≤ 1) :
    ∀ ℓ : Fin len, G.event true (m₀ + ℓ + 1) =
      some (((m₀ + ℓ + 1 : ℕ) : ℝ) * G.pause true, w ℓ) := by
  set ν := G.data.activity.ν
  set ρ := G.pause true
  set Tp := 1 - G.data.activity.g
  set ϑ := Real.exp (-ν * ρ)
  have hν : 0 < ν := G.data.activity.ν_pos
  have hρ : 0 < ρ := G.pause_pos true
  have hTp : 0 < Tp := by simp only [Tp]; linarith [G.data.activity.g_lt_one]
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hF 0)
  have hϑ0 : 0 < ϑ := Real.exp_pos _
  have hϑ1 : ϑ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ϑ : 0 < 1 - ϑ := by linarith
  set M := wordM R Tp Fb ϑ
  set b : ℕ → ℝ := fun ℓ ↦ wordAmp Tp Fb ϑ (M ℓ)
  have hM0 : ∀ ℓ, 0 ≤ M ℓ := wordM_nonneg hR
  have hb0 : ∀ ℓ, 0 ≤ b ℓ := fun ℓ ↦ by
    simp only [b, wordAmp]; have := hM0 ℓ; positivity
  set a : ℕ → ℝ := fun ℓ ↦ m₀ * ρ + ℓ * ρ
  have ha0 : ∀ ℓ, 0 ≤ a ℓ := fun ℓ ↦ by simp only [a]; positivity
  have hstage : ∀ ℓ (hℓ : ℓ < len), ∀ i, ∀ r ∈ Icc (a ℓ) (a ℓ + ρ),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver (a ℓ).toNNReal (.inr (.inl i)) -
        stageSign (w ⟨ℓ, hℓ⟩) i * (ν * b ℓ) * (r - a ℓ)| ≤ 2 := by
    intro ℓ hℓ i r hr
    have hlen : (ℓ : ℝ) * ρ + ρ ≤ len * ρ := by
      have : (ℓ : ℝ) + 1 ≤ len := by exact_mod_cast hℓ
      nlinarith
    have hr1 := hξ i r
      ⟨by simp only [a] at hr; nlinarith [hr.1], by simp only [a] at hr; linarith [hr.2]⟩
    have hr2 := hξ i (a ℓ) ⟨by simp only [a]; nlinarith, by simp only [a]; nlinarith⟩
    have hstep := planPath_step (ν := ν) hρ.le hℓ b (fun ℓ' ↦ wordDir w ℓ' i)
      (v := r - a ℓ) (by linarith [hr.1]) (by linarith [hr.2])
    have he1 : (ℓ : ℝ) * ρ + (r - a ℓ) = r - m₀ * ρ := by simp only [a]; ring
    have he2 : (ℓ : ℝ) * ρ = a ℓ - m₀ * ρ := by simp only [a]; ring
    rw [he1, he2] at hstep
    have hsign : stageSign (w ⟨ℓ, hℓ⟩) i * (ν * b ℓ) = ν * b ℓ * wordDir w ℓ i := by
      unfold stageSign wordDir
      simp only [hℓ, ↓reduceDIte]
      split_ifs <;> ring
    rw [hsign]
    change |_ - _ - planPath ν ρ len b (fun ℓ' ↦ wordDir w ℓ' i) (r - m₀ * ρ)| ≤ 1 at hr1
    change |_ - _ - planPath ν ρ len b (fun ℓ' ↦ wordDir w ℓ' i) (a ℓ - m₀ * ρ)| ≤ 1 at hr2
    have : G.driver r.toNNReal (.inr (.inl i)) - G.driver (a ℓ).toNNReal (.inr (.inl i)) -
        ν * b ℓ * wordDir w ℓ i * (r - a ℓ) =
      (G.driver r.toNNReal (.inr (.inl i)) - G.driver (m₀ * ρ).toNNReal (.inr (.inl i)) -
          planPath ν ρ len b (fun ℓ' ↦ wordDir w ℓ' i) (r - m₀ * ρ)) -
        (G.driver (a ℓ).toNNReal (.inr (.inl i)) - G.driver (m₀ * ρ).toNNReal (.inr (.inl i)) -
          planPath ν ρ len b (fun ℓ' ↦ wordDir w ℓ' i) (a ℓ - m₀ * ρ)) := by
      rw [← hstep]; ring
    rw [this]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hr1 hr2
      _ = 2 := by norm_num
  have hbound : ∀ ℓ, ℓ ≤ len → ∀ i, mindActivity (G.state (a ℓ)) i ≤ M ℓ := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ i
      simp only [a, Nat.cast_zero, zero_mul, add_zero]
      exact hx i
    | succ ℓ ih =>
      intro hk i
      have hk' : ℓ < len := by omega
      have h := (stage_bounds G (ha0 ℓ) (hb0 ℓ) (by norm_num : (0 : ℝ) ≤ 2) (w ⟨ℓ, hk'⟩)
        (ih hk'.le) (hstage ℓ hk') (u := ρ) ⟨hρ.le, le_rfl⟩).2.2 i
      have hak : a ℓ + ρ = a (ℓ + 1) := by simp only [a]; push_cast; ring
      rw [hak] at h
      simp only [M, wordM]
      linarith
  have hq : ∀ t, 0 ≤ t → ∀ j, 0 ≤ focusGuard G t j := by
    intro t _ j
    rw [guard_eq G F hY, hα]
    have hx0 : 0 ≤ mindActivity (G.state t) j := (G.realPath t).property.1 j
    have := (abs_le.mp (hF (mindValue (G.state t) j))).1
    exact le_min (by linarith) (by linarith)
  intro ℓ
  have hne : Nonempty (Fin N) := ⟨w ℓ⟩
  obtain ⟨l, he, hl⟩ := eligible_events G hq hne (m₀ + ℓ + 1)
  have ht : ((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ = a ℓ + ρ := by simp only [a]; push_cast; ring
  have hb := stage_bounds G (ha0 ℓ) (hb0 ℓ) (by norm_num : (0 : ℝ) ≤ 2) (w ℓ)
    (hbound ℓ ℓ.isLt.le) (hstage ℓ ℓ.isLt) (u := ρ) ⟨hρ.le, le_rfl⟩
  obtain ⟨hlow, hoth, -⟩ := hb
  rw [← ht] at hlow hoth
  have hkey : b ℓ * (1 - ϑ) = Tp * (1 - ϑ) + M ℓ * ϑ + (9 + 2 * Fb) := by
    simp only [b, wordAmp]; field_simp
  have hxj : 5 + 2 * Fb ≤ mindActivity (G.state (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ)) (w ℓ) := by
    have := mul_nonneg (hM0 ℓ) hϑ0.le
    have := mul_nonneg hTp.le h1ϑ.le
    change b ℓ * (1 - ϑ) - 2 * 2 ≤ _ at hlow
    linarith
  have hxo : ∀ o, o ≠ w ℓ → mindActivity (G.state (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ)) o ≤ 4 := by
    intro o ho
    have h := hoth o ho
    have hneg : Tp - b ℓ + (M ℓ - (Tp - b ℓ)) * ϑ ≤ 0 := by nlinarith
    change _ ≤ max (Tp - b ℓ + (M ℓ - (Tp - b ℓ)) * ϑ) 0 + 2 * 2 at h
    rw [max_eq_right hneg] at h
    linarith
  have hw : NativeWinner (focusGuard G (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ))
      (focusScore G (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ)) (w ℓ) := by
    have hFj := abs_le.mp (hF (mindValue (G.state (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ)) (w ℓ)))
    refine dominant_wins G F hY _ (w ℓ) ?_ ?_ fun o ho ↦ ?_
    · rw [hα]; linarith
    · linarith
    · have hFo := abs_le.mp (hF (mindValue (G.state (((m₀ + ℓ + 1 : ℕ) : ℝ) * ρ)) o))
      have := hxo o ho
      linarith
  rw [nativeWinner_unique hl hw] at he
  exact he

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- The word block length `nρ`. -/
def wordLen (E : AdmittedExperiment Ω N n T Λ J) (len : ℕ) : ℝ≥0 := len * pauseN E

/-- The word plan of the run's activity innovations. -/
def wordW (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N)
    (i : Fin N) : ℝ → ℝ :=
  wordPath E.mind.drift.activity.ν (E.mind.pause true) (coverR E) (1 - E.mind.drift.activity.g)
    Fb w i

/-- Its Lipschitz constants. -/
def wordWLip (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N)
    (i : Fin N) : ℝ≥0 :=
  planLip E.mind.drift.activity.ν len
    (fun ℓ ↦ wordAmp (1 - E.mind.drift.activity.g) Fb
      (Real.exp (-E.mind.drift.activity.ν * E.mind.pause true))
      (wordM (coverR E) (1 - E.mind.drift.activity.g) Fb
        (Real.exp (-E.mind.drift.activity.ν * E.mind.pause true)) ℓ))
    (fun ℓ ↦ wordDir w ℓ i)

/-- The word's cylinder price. -/
def wordPrice (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) {len : ℕ} (w : Fin len → Fin N) :
    ℝ := planPrice E (wordWLip E Fb w) (wordLen E len)

theorem wordLen_pos (E : AdmittedExperiment Ω N n T Λ J) {len : ℕ} (hlen : 0 < len) :
    0 < wordLen E len := by
  unfold wordLen
  exact mul_pos (by exact_mod_cast hlen) (pauseN_pos E)

theorem wordW_lipschitz (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) {len : ℕ}
    (w : Fin len → Fin N) (i : Fin N) : LipschitzWith (wordWLip E Fb w i) (wordW E Fb w i) :=
  planPath_lipschitz _ _ _ _ _

theorem wordW_zero (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) {len : ℕ}
    (w : Fin len → Fin N) (i : Fin N) : wordW E Fb w i 0 = 0 :=
  planPath_zero (E.admission.pause_positive true).le _ _ _

/-- A successful word block from release `m` selects the word at releases `m + 1, …, m + n`. -/
theorem word_success (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : E.mind.reads.awarenessBar = 0) (hι : E.mind.reads.attentionBar ≤ -Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    {len : ℕ} (hlen : 0 < len) (w : Fin len → Fin N) (m₀ k : ℕ) {ω : Ω}
    (hg : E.data.toPhysicalNoiseData.Good ω)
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
theorem word_cylinder (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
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
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData] with ω hg hω
  refine ⟨hω.1, fun ℓ ↦ ?_⟩
  have h := word_success E F hY hF hα hι hpos hind hlen w m₀ 0 hg (by simpa using hω.2) ℓ
  simpa using h

/-- **Every finite word recurs, (19).** In the continuously eligible subclass, almost surely, every
finite word of contents is selected at consecutive native releases after every release. -/
theorem word_recurrence (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hα : E.mind.reads.awarenessBar = 0) (hι : E.mind.reads.attentionBar ≤ -Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ (len : ℕ) (w : Fin len → Fin N) (m₀ : ℕ), ∃ m, m₀ ≤ m ∧
      ∀ ℓ : Fin len, (E.data.toPhysicalNoiseData.globalData ω).event true (m + ℓ + 1) =
        some (((m + ℓ + 1 : ℕ) : ℝ) * E.mind.pause true, w ℓ) := by
  have hgood := physicalBrownian_good_ae E.data.toPhysicalNoiseData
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
end MindFormal.A1043LongRunAttention
