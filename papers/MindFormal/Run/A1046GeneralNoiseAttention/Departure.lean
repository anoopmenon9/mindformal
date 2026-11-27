/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.MomentBound
import MindFormal.Run.A1046GeneralNoiseAttention.Switch
import MindFormal.Tools.BrownianLinearTube
import MindFormal.Tools.A1029AttentionTiming.Survival
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (13): in the continuously eligible activity-read subclass
(`Y = x`, `α = 0`, `ι ≤ 0`), with independent positive constant activity innovations for the
incumbent and a rival, the dwell after an initial selection has conditional mean at most
`ρ(x_i(0)²/b_i + 2/π_i^switch)`. The killed second moment (12) is telescoped over the releases:
a surviving release with `x_i > R_i` pays at least `b_i`, and the releases with `x_i ≤ R_i` number
at most `1/π_i^switch` in mean, since each first switches with at least that probability. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MindFormal.A1029AttentionTiming
open Set MeasureTheory ProbabilityTheory Filter A695LearningValue
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The focus pause `ρ` as a nonnegative real. -/
def pauseN (E : NoiseExperiment Ω N n T Λ J 𝒩) : ℝ≥0 :=
  ⟨E.mind.pause true, (E.admission.pause_positive true).le⟩

theorem pauseN_pos (E : NoiseExperiment Ω N n T Λ J 𝒩) : 0 < pauseN E :=
  E.admission.pause_positive true

/-- **The subclass win test.** With `Y = x`, `α = 0` and `ι ≤ 0`, every content qualifies, and
`i` wins a release exactly when no activity exceeds its own and none earlier in the tie order
equals it. -/
theorem subclass_wins (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) (ω : Ω) (t : ℝ) (i : Fin N) :
    NativeWinner (focusGuard (E.data.toPhysicalNoiseData.globalData ω) t)
        (focusScore (E.data.toPhysicalNoiseData.globalData ω) t) i ↔
      (∀ j, mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state t) j ≤
          mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state t) i) ∧
        ∀ j, j < i → mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state t) j <
          mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state t) i := by
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hw := wins_iff_aware G.reads (G.realPath t) i
  have hY' : ∀ z, G.reads.attention z = z.val.1 := hY
  have hα' : G.reads.awarenessBar = 0 := hα
  have hι' : G.reads.attentionBar ≤ 0 := hι
  have hnn : ∀ j, 0 ≤ mindActivity (G.realPath t).val j := fun j ↦ (G.realPath t).property.1 j
  change NativeWinner (G.reads.guards true (G.realPath t)) (G.reads.scores true (G.realPath t))
    i ↔ _
  rw [hw]
  simp only [hY', hα']
  change (0 ≤ mindActivity (G.realPath t).val i ∧ _ ≤ mindActivity (G.realPath t).val i ∧
    (∀ j, 0 ≤ mindActivity (G.realPath t).val j → mindActivity (G.realPath t).val j ≤
      mindActivity (G.realPath t).val i) ∧
    ∀ j, 0 ≤ mindActivity (G.realPath t).val j → j < i →
      mindActivity (G.realPath t).val j < mindActivity (G.realPath t).val i) ↔ _
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun j ↦ h1 j (hnn j), fun j hj ↦ h2 j (hnn j) hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hnn i, hι'.trans (hnn i), fun j _ ↦ h1 j, fun j _ hj ↦ h2 j hj⟩

/-- `m < N` exactly when `i` wins every release `1, …, m`. -/
theorem dwell_gt_iff {N' n' : ℕ} {T' Λ' : Type*} [Fintype T'] [Fintype Λ']
    (G : PhysicalGlobalData N' n' T' Λ') (t : ℝ) (i : Fin N') (m : ℕ) :
    (m : ℕ∞) < dwellCount G t i ↔ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → releaseWins G t i ℓ := by
  rcases dwellCount_spec G t i with ⟨h, hw⟩ | ⟨M, hM, hM1, hf, hw⟩
  · rw [h]
    exact ⟨fun _ ℓ h1 _ ↦ hw ℓ h1, fun _ ↦ ENat.natCast_lt_top m⟩
  · rw [hM, Nat.cast_lt]
    constructor
    · intro hm ℓ h1 h2
      exact hw ℓ h1 (lt_of_le_of_lt h2 hm)
    · intro h
      by_contra hn
      exact hf (h M hM1 (not_lt.mp hn))

/-- The `m`-th release time `mρ`. -/
def relTime (E : NoiseExperiment Ω N n T Λ J 𝒩) (m : ℕ) : ℝ≥0 := m * pauseN E

theorem relTime_coe (E : NoiseExperiment Ω N n T Λ J 𝒩) (m : ℕ) :
    (relTime E m : ℝ) = 0 + m * (E.data.toPhysicalNoiseData.globalData ω).pause true := by
  rw [relTime, NNReal.coe_mul, NNReal.coe_natCast, zero_add]
  rfl

theorem relTime_succ (E : NoiseExperiment Ω N n T Λ J 𝒩) (m : ℕ) :
    relTime E (m + 1) = relTime E m + pauseN E := by
  simp [relTime]; ring

/-- The draws in `A` on which `i` survives every release `1, …, m`. -/
def survSet (E : NoiseExperiment Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N) (m : ℕ) : Set Ω :=
  A ∩ {ω | (m : ℕ∞) < dwellCount (E.data.toPhysicalNoiseData.globalData ω) 0 i}

theorem survSet_measurable (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration 0] A) (i : Fin N) (m : ℕ) :
    MeasurableSet[E.ground.filtration (relTime E m)] (survSet E A i m) := by
  have hwin : ∀ ℓ, ℓ ≤ m → MeasurableSet[E.ground.filtration (relTime E m)]
      {ω | releaseWins (E.data.toPhysicalNoiseData.globalData ω) 0 i ℓ} := by
    intro ℓ hℓ
    have hle : relTime E ℓ ≤ relTime E m := by
      unfold relTime; gcongr
    have hm : ∀ j, Measurable[E.ground.filtration (relTime E m)] (act E j (relTime E ℓ)) :=
      fun j ↦ ((act_adapted E j (relTime E ℓ)).mono (E.ground.filtration.mono hle)).measurable
    have he : {ω | releaseWins (E.data.toPhysicalNoiseData.globalData ω) 0 i ℓ} =
        {ω | (∀ j, act E j (relTime E ℓ) ω ≤ act E i (relTime E ℓ) ω) ∧
          ∀ j, j < i → act E j (relTime E ℓ) ω < act E i (relTime E ℓ) ω} := by
      ext ω
      simp only [mem_ofPred_eq, releaseWins]
      rw [subclass_wins E hY hα hι ω, ← relTime_coe E ℓ (ω := ω)]
      rfl
    have hs : {ω | (∀ j, act E j (relTime E ℓ) ω ≤ act E i (relTime E ℓ) ω) ∧
          ∀ j, j < i → act E j (relTime E ℓ) ω < act E i (relTime E ℓ) ω} =
        (⋂ j, {ω | act E j (relTime E ℓ) ω ≤ act E i (relTime E ℓ) ω}) ∩
          ⋂ j, ⋂ (_ : j < i), {ω | act E j (relTime E ℓ) ω < act E i (relTime E ℓ) ω} := by
      ext ω; simp
    rw [he, hs]
    refine (MeasurableSet.iInter fun j ↦ measurableSet_le (hm j) (hm i)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hm j) (hm i))
  have he : survSet E A i m = A ∩ ⋂ ℓ ∈ Finset.Icc 1 m,
      {ω | releaseWins (E.data.toPhysicalNoiseData.globalData ω) 0 i ℓ} := by
    ext ω
    simp only [survSet, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_Icc,
      dwell_gt_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ℓ hℓ ↦ h2 ℓ hℓ.1 hℓ.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun ℓ h1' h2' ↦ h2 ℓ ⟨h1', h2'⟩⟩⟩
  rw [he]
  exact ((E.ground.filtration.mono bot_le) A hA).inter
    (Finset.measurableSet_biInter _ fun ℓ hℓ ↦ hwin ℓ (Finset.mem_Icc.mp hℓ).2)

theorem survSet_succ (E : NoiseExperiment Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N) (m : ℕ) :
    survSet E A i (m + 1) ⊆ survSet E A i m := by
  rintro ω ⟨hA, h⟩
  refine ⟨hA, ?_⟩
  simp only [mem_ofPred_eq] at h ⊢
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ m)) h

/-- The killed second moment `E[1_A I_m x_i(mρ)²]`. -/
def killed (E : NoiseExperiment Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω in survSet E A i m, ENNReal.ofReal (act E i (relTime E m) ω ^ 2) ∂E.ground.μ

/-- (11)'s `b_i = (1 − ϑ)K_i`. -/
def bConst (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] : ℝ :=
  (1 - theta E (pauseN E)) * capK E i

/-- **(12) along the releases.** -/
theorem killed_step (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration 0] A) (i : Fin N) [ActivityRow E i] (m : ℕ) :
    killed E A i (m + 1) ≤ ENNReal.ofReal (theta E (pauseN E)) * killed E A i m +
      ENNReal.ofReal (bConst E i) * E.ground.μ (survSet E A i m) := by
  have h := act_moment E i (relTime E m) (pauseN E) (survSet_measurable E hY hα hι hA i m)
  rw [← relTime_succ] at h
  refine (lintegral_mono_set (survSet_succ E A i m)).trans (h.trans_eq ?_)
  rfl

/-- **A large surviving activity pays.** `R_i² Pr(A, N > m, x_i > R_i) ≤ E[1_A I_m x_i²]`. -/
theorem killed_large (E : NoiseExperiment Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N)
    [ActivityRow E i] (m : ℕ)
    (hs : MeasurableSet (survSet E A i m)) :
    ENNReal.ofReal (2 * capK E i) * E.ground.μ (survSet E A i m ∩
        {ω | Real.sqrt (2 * capK E i) < act E i (relTime E m) ω}) ≤ killed E A i m := by
  calc ENNReal.ofReal (2 * capK E i) * E.ground.μ (survSet E A i m ∩
        {ω | Real.sqrt (2 * capK E i) < act E i (relTime E m) ω})
      = ∫⁻ _ in survSet E A i m ∩ {ω | Real.sqrt (2 * capK E i) < act E i (relTime E m) ω},
          ENNReal.ofReal (2 * capK E i) ∂E.ground.μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in survSet E A i m ∩ {ω | Real.sqrt (2 * capK E i) < act E i (relTime E m) ω},
          ENNReal.ofReal (act E i (relTime E m) ω ^ 2) ∂E.ground.μ := by
        refine setLIntegral_mono' (hs.inter (measurableSet_lt measurable_const
          (act_measurable E i _))) fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 := hω.2
        simp only [mem_ofPred_eq] at h1
        have h0 := Real.sqrt_nonneg (2 * capK E i)
        have hK : 0 ≤ 2 * capK E i := by
          unfold capK
          have := div_nonneg (loadNormSq_nonneg (actRow E i)) E.mind.drift.activity.ν_pos.le
          nlinarith [sq_nonneg (1 - E.mind.drift.activity.g)]
        rw [← Real.sq_sqrt hK]
        nlinarith
    _ ≤ killed E A i m := lintegral_mono_set inter_subset_left

/-- **The switch at a release.** A surviving release with `x_i ≤ R_i` is the last with at least
probability `π_i^switch`. -/
theorem killed_switch (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) {i j : Fin N} [ActivityRow E i] [ActivityRow E j]
    (hGi : 0 < loadNormSq (actRow E i)) (hGj : 0 < loadNormSq (actRow E j))
    (hind : IndepFun (fun ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω)
      (fun ω t ↦ loadedSum (actRow E j) E.ground.brownian t ω) E.ground.μ) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration 0] A) (m : ℕ) :
    ENNReal.ofReal (switchProb E i j (pauseN E)) * E.ground.μ (survSet E A i m ∩
        {ω | act E i (relTime E m) ω ≤ Real.sqrt (2 * capK E i)}) ≤
      E.ground.μ (survSet E A i m \ survSet E A i (m + 1)) := by
  refine (switch_step E hGi hGj hind (relTime E m) (pauseN E) (pauseN_pos E)
    (survSet_measurable E hY hα hι hA i m)).trans (measure_mono ?_)
  rintro ω ⟨⟨hP, -⟩, hsw⟩
  refine ⟨hP, fun hP' ↦ ?_⟩
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hw := (dwell_gt_iff G 0 i (m + 1)).mp hP'.2 (m + 1) (by omega) le_rfl
  have hY' : ∀ z, G.reads.attention z = z.val.1 := hY
  have ht : ((relTime E m + pauseN E : ℝ≥0) : ℝ) = 0 + ((m + 1 : ℕ) : ℝ) * G.pause true := by
    rw [← relTime_succ]; exact relTime_coe E (m + 1)
  have hsw' : mindActivity (G.state (0 + ((m + 1 : ℕ) : ℝ) * G.pause true)) i <
      mindActivity (G.state (0 + ((m + 1 : ℕ) : ℝ) * G.pause true)) j := by
    have := hsw
    simp only [mem_ofPred_eq, act] at this
    rwa [ht] at this
  have hj0 : 0 ≤ mindActivity (G.state (0 + ((m + 1 : ℕ) : ℝ) * G.pause true)) j :=
    (G.realPath _).property.1 j
  have hα' : G.reads.awarenessBar = 0 := hα
  have hι' : G.reads.attentionBar ≤ 0 := hι
  exact incumbent_loses G hY' hsw' (by rw [hα']; exact hj0) (hι'.trans hj0) hw

/-- The real telescoping of (12) against the switch bound. -/
theorem telescope {α p q : ℕ → ℝ} {ϑ b R2 π : ℝ} (hb : 0 < b) (hπ : 0 < π)
    (hR : (1 - ϑ) * R2 = 2 * b) (hθ : ϑ ≤ 1) (hα0 : ∀ m, 0 ≤ α m) (hp0 : ∀ m, 0 ≤ p m)
    (h3 : ∀ m, α (m + 1) ≤ ϑ * α m + b * p m) (h4 : ∀ m, R2 * (p m - q m) ≤ α m)
    (h2 : ∀ m, π * q m ≤ p m - p (m + 1)) (M : ℕ) :
    ∑ m ∈ Finset.range M, p m ≤ α 0 / b + 2 * p 0 / π := by
  have c1 : ∀ M, b * ∑ m ∈ Finset.range M, p m + α M ≤
      α 0 + 2 * b * ∑ m ∈ Finset.range M, q m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := h3 M
      have h4' := mul_le_mul_of_nonneg_left (h4 M) (sub_nonneg.mpr hθ)
      have h4'' : 2 * b * (p M - q M) ≤ (1 - ϑ) * α M := by
        have e : (1 - ϑ) * (R2 * (p M - q M)) = 2 * b * (p M - q M) := by rw [← hR]; ring
        linarith
      linarith
  have c2 : ∀ M, π * ∑ m ∈ Finset.range M, q m ≤ p 0 - p M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [h2 M]
  have h1 := c1 M
  have h2' := c2 M
  have hq : ∑ m ∈ Finset.range M, q m ≤ p 0 / π := by
    rw [le_div_iff₀ hπ]; linarith [hp0 M]
  have : b * ∑ m ∈ Finset.range M, p m ≤ α 0 + 2 * b * (p 0 / π) := by
    nlinarith [hα0 M]
  rw [div_add_div _ _ hb.ne' hπ.ne', le_div_iff₀ (mul_pos hb hπ)]
  have e : α 0 + 2 * b * (p 0 / π) = (α 0 * π + b * (2 * p 0)) / π := by
    field_simp
  rw [e, le_div_iff₀ hπ] at this
  nlinarith

theorem upperNormal_pos (z : ℝ) : 0 < upperNormal z := by
  unfold upperNormal
  have h := BrownianTube.gaussian_Ioo_pos (v := 1) one_pos (lt_add_one z)
  rw [measureReal_def]
  exact ENNReal.toReal_pos ((h.trans_le (measure_mono fun x hx ↦ le_of_lt hx.1)).ne')
    (measure_ne_top _ _)

theorem dwell_ge_one {N' n' : ℕ} {T' Λ' : Type*} [Fintype T'] [Fintype Λ']
    (G : PhysicalGlobalData N' n' T' Λ') (t : ℝ) (i : Fin N') : 1 ≤ dwellCount G t i := by
  rcases dwellCount_spec G t i with ⟨h, -⟩ | ⟨M, hM, hM1, -⟩
  · rw [h]; exact le_top
  · rw [hM]; exact_mod_cast hM1

theorem survSet_zero (E : NoiseExperiment Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N) :
    survSet E A i 0 = A := by
  ext ω
  simp only [survSet, mem_inter_iff, mem_ofPred_eq, Nat.cast_zero, and_iff_left_iff_imp]
  exact fun _ ↦ lt_of_lt_of_le zero_lt_one (dwell_ge_one _ 0 i)

theorem bConst_pos (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i]
    (hGi : 0 < loadNormSq (actRow E i)) : 0 < bConst E i := by
  have hν := E.mind.drift.activity.ν_pos
  have hθ : theta E (pauseN E) < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0 : ℝ) < pauseN E := pauseN_pos E
    nlinarith)
  unfold bConst capK
  have := div_pos hGi hν
  have := sq_nonneg (1 - E.mind.drift.activity.g)
  exact mul_pos (by linarith) (by linarith)

/-- **(13).** In the continuously eligible activity-read subclass, with independent positive
constant activity innovations for the incumbent `i` and a rival `j`: on every event `A` known at
time zero on which `i` is the initial selection,
`ρ Pr(A) ≤ E[1_A d_i] ≤ ρ (E[1_A x_i(0)²]/b_i + 2 Pr(A)/π_i^switch)`. -/
theorem departure_mean (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) {i j : Fin N} [ActivityRow E i] [ActivityRow E j]
    (hGi : 0 < loadNormSq (actRow E i)) (hGj : 0 < loadNormSq (actRow E j))
    (hind : IndepFun (fun ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω)
      (fun ω t ↦ loadedSum (actRow E j) E.ground.brownian t ω) E.ground.μ) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration 0] A)
    (hsel : ∀ ω ∈ A, (E.data.toPhysicalNoiseData.globalData ω).event true 0 = some (0, i)) :
    ENNReal.ofReal (E.mind.pause true) * E.ground.μ A ≤
        ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ∧
      ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ≤
        ENNReal.ofReal (E.mind.pause true) *
          ((∫⁻ ω in A, ENNReal.ofReal (act E i 0 ω ^ 2) ∂E.ground.μ) /
              ENNReal.ofReal (bConst E i) +
            ENNReal.ofReal (2 / switchProb E i j (pauseN E)) * E.ground.μ A) := by
  set μ := E.ground.μ
  set ρ := E.mind.pause true
  set Nd := fun ω ↦ dwellCount (E.data.toPhysicalNoiseData.globalData ω) 0 i
  have hAm : MeasurableSet A := E.ground.filtration.le 0 A hA
  have hpd : ∀ ω ∈ A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i =
      ENNReal.ofReal ρ * (Nd ω : ℝ≥0∞) := fun ω hω ↦ pulseDwell_eq _ (hsel ω hω)
  have hint : ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂μ =
      ENNReal.ofReal ρ * ∫⁻ ω in A, (Nd ω : ℝ≥0∞) ∂μ := by
    rw [setLIntegral_congr_fun hAm hpd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hAm fun ω hω ↦ ?_
    rw [hpd ω hω]
    calc ENNReal.ofReal ρ = ENNReal.ofReal ρ * 1 := (mul_one _).symm
      _ ≤ _ := by
        gcongr
        exact_mod_cast dwell_ge_one _ 0 i
  rw [hint]
  gcongr
  have hb := bConst_pos E i hGi
  set π := switchProb E i j (pauseN E)
  have hπ : 0 < π := by
    have := upperNormal_pos (level E i (pauseN E) / Real.sqrt (rivalVar E j (pauseN E)))
    simp only [π, switchProb]
    positivity
  set θ := theta E (pauseN E)
  have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := E.mind.drift.activity.ν_pos
    have : (0 : ℝ) ≤ pauseN E := (pauseN E).coe_nonneg
    nlinarith)
  set R := Real.sqrt (2 * capK E i)
  have hK : 0 ≤ 2 * capK E i := by
    unfold capK
    have := div_nonneg (loadNormSq_nonneg (actRow E i)) E.mind.drift.activity.ν_pos.le
    nlinarith [sq_nonneg (1 - E.mind.drift.activity.g)]
  have hk0 : ∫⁻ ω in A, ENNReal.ofReal (act E i 0 ω ^ 2) ∂μ = killed E A i 0 := by
    simp only [killed, survSet_zero, relTime, Nat.cast_zero, zero_mul]
    rfl
  have hsm : ∀ m, MeasurableSet (survSet E A i m) := fun m ↦
    E.ground.filtration.le _ _ (survSet_measurable E hY hα hι hA i m)
  have hmeasN : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < Nd ω} := fun m ↦ by
    have h := E.ground.filtration.le _ _
      (survSet_measurable E hY hα hι (MeasurableSet.univ) i m)
    simpa [survSet] using h
  have hsum : ∫⁻ ω in A, (Nd ω : ℝ≥0∞) ∂μ = ∑' m, μ (survSet E A i m) := by
    have hpt : ∀ ω, (Nd ω : ℝ≥0∞) = ∑' m : ℕ, {ω | (m : ℕ∞) < Nd ω}.indicator 1 ω := by
      intro ω
      rw [enat_tsum]
      congr 1
      funext m
      by_cases h : (m : ℕ∞) < Nd ω <;> simp [Set.indicator, h]
    simp_rw [hpt]
    rw [lintegral_tsum (fun m ↦ (measurable_one.indicator (hmeasN m)).aemeasurable)]
    congr 1
    funext m
    rw [lintegral_indicator_one (hmeasN m), Measure.restrict_apply (hmeasN m), inter_comm]
    rfl
  rw [hsum, hk0]
  by_cases hfin : killed E A i 0 = ⊤
  · rw [hfin, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add]
    exact le_top
  have hkfin : ∀ m, killed E A i m ≠ ⊤ := by
    intro m
    induction m with
    | zero => exact hfin
    | succ m ih =>
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top ih, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)⟩) (killed_step E hY hα hι hA i m)
  set α := fun m ↦ (killed E A i m).toReal
  set p := fun m ↦ μ.real (survSet E A i m)
  set q := fun m ↦ μ.real (survSet E A i m ∩ {ω | act E i (relTime E m) ω ≤ R})
  have h3 : ∀ m, α (m + 1) ≤ θ * α m + bConst E i * p m := by
    intro m
    have h := killed_step E hY hα hι hA i m
    have h1 : ENNReal.ofReal θ * killed E A i m ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin m)
    have h2 : ENNReal.ofReal (bConst E i) * μ (survSet E A i m) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h
    rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal hb.le] at this
  have h4 : ∀ m, 2 * capK E i * (p m - q m) ≤ α m := by
    intro m
    have hl := ENNReal.toReal_mono (hkfin m) (killed_large E A i m (hsm m))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hl
    have hsplit : p m ≤ q m + μ.real (survSet E A i m ∩
        {ω | R < act E i (relTime E m) ω}) := by
      have hsub : survSet E A i m ⊆ (survSet E A i m ∩ {ω | act E i (relTime E m) ω ≤ R}) ∪
          (survSet E A i m ∩ {ω | R < act E i (relTime E m) ω}) := by
        intro ω hω
        by_cases h : act E i (relTime E m) ω ≤ R
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr ⟨hω, lt_of_not_ge h⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hsplit) hK
    exact hm.trans hl
  have h2 : ∀ m, π * q m ≤ p m - p (m + 1) := by
    intro m
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      (killed_switch E hY hα hι hGi hGj hind hA m)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le] at h
    have hd : μ.real (survSet E A i m \ survSet E A i (m + 1)) = p m - p (m + 1) :=
      measureReal_sdiff (survSet_succ E A i m) (hsm (m + 1))
    exact h.trans_eq hd
  have hR : (1 - θ) * (2 * capK E i) = 2 * bConst E i := by
    simp only [bConst, θ]; ring
  have htel := telescope hb hπ hR hθ1 (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ measureReal_nonneg) h3 h4 h2
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  have hpart : ∑ m ∈ Finset.range M, μ (survSet E A i m) =
      ENNReal.ofReal (∑ m ∈ Finset.range M, p m) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ measureReal_nonneg)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hpart]
  have hp0 : p 0 = μ.real A := by simp only [p, survSet_zero]
  calc ENNReal.ofReal (∑ m ∈ Finset.range M, p m)
      ≤ ENNReal.ofReal (α 0 / bConst E i + 2 * p 0 / π) := ENNReal.ofReal_le_ofReal (htel M)
    _ ≤ ENNReal.ofReal (α 0 / bConst E i) + ENNReal.ofReal (2 * p 0 / π) := ENNReal.ofReal_add_le
    _ = killed E A i 0 / ENNReal.ofReal (bConst E i) + ENNReal.ofReal (2 / π) * μ A := by
        rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_toReal hfin,
          show 2 * p 0 / π = 2 / π * p 0 by ring, ENNReal.ofReal_mul (by positivity), hp0,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **`d^other = d^pulse`.** In the subclass every content qualifies, so the release that ends
the dwell selects another content at that very time. -/
theorem departure_other (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (hY : ∀ z, E.mind.reads.attention z = z.val.1) (hα : E.mind.reads.awarenessBar = 0)
    (hι : E.mind.reads.attentionBar ≤ 0) {i : Fin N} {ω : Ω}
    (hsel : (E.data.toPhysicalNoiseData.globalData ω).event true 0 = some (0, i)) {M : ℕ}
    (hM : dwellCount (E.data.toPhysicalNoiseData.globalData ω) 0 i = M) :
    ∃ l, l ≠ i ∧ (E.data.toPhysicalNoiseData.globalData ω).event true M =
      some (M * E.mind.pause true, l) := by
  set G := E.data.toPhysicalNoiseData.globalData ω
  obtain ⟨-, -, hq, -⟩ := run_failure G hsel hM
  have hY' : ∀ z, G.reads.attention z = z.val.1 := hY
  have hα' : G.reads.awarenessBar = 0 := hα
  have hι' : G.reads.attentionBar ≤ 0 := hι
  have h0 : 0 ≤ mindActivity (G.realPath (0 + M * G.pause true)).val i :=
    (G.realPath _).property.1 i
  obtain ⟨l, hl, he, -⟩ := hq ⟨i, by
    rw [focusGuard, focus_guard, hY', hα']
    change 0 ≤ min (mindActivity (G.realPath (0 + M * G.pause true)).val i - 0)
      (mindActivity (G.realPath (0 + M * G.pause true)).val i - G.reads.attentionBar)
    exact le_min (by linarith) (by linarith)⟩
  refine ⟨l, hl, ?_⟩
  rw [zero_add, zero_add] at he
  exact he

end
end MindFormal.A1046GeneralNoiseAttention
