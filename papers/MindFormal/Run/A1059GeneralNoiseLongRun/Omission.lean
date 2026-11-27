/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Omission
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

/-- The omission block length `𝔰 + H₀ + ρ`. -/
def omitLen (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (H₀ : ℝ≥0) : ℝ≥0 :=
  ⟨ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true, by
    have := ramp_pos E.mind.drift.activity.ν_pos
    have := E.admission.pause_positive true
    positivity⟩

theorem omitLen_pos (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (H₀ : ℝ≥0) : 0 < omitLen E H₀ := by
  have := ramp_pos E.mind.drift.activity.ν_pos
  have := E.admission.pause_positive true
  change (0 : ℝ) < ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true
  positivity

/-- The omission plan of the run's activity innovations. -/
def omitW (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) (H₀ : ℝ≥0) (j i : Fin N) : ℝ → ℝ :=
  omitPath E.mind.drift.activity.ν (E.mind.pause true)
    (coverAmp (coverR E) (1 - E.mind.drift.activity.g) Fb E.mind.reads.awarenessBar
      E.mind.reads.attentionBar 1) H₀ j i

/-- Its Lipschitz constants. -/
def omitWLip (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (Fb : ℝ) (j i : Fin N) : ℝ≥0 :=
  planLip E.mind.drift.activity.ν 1
    (fun _ ↦ coverAmp (coverR E) (1 - E.mind.drift.activity.g) Fb E.mind.reads.awarenessBar
      E.mind.reads.attentionBar 1) (fun _ ↦ stageSign j i)

/-- **Omissions recur.** In the class, for every content `j`, almost surely, after every time and
for every length `H₀`, there is a stretch of length `H₀` throughout which every native
selection selects `j`, and some selection there does. -/
theorem omit_recurrence (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (j : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s₀ H₀ : ℝ, ∃ t, s₀ ≤ t ∧ ∀ k u l,
      (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, l) →
        u ∈ Icc t (t + H₀) → l = j := by
  have hN : 0 < N := Fin.pos j
  have hgood := activity_good_ae E
  have hall : ∀ᵐ ω ∂E.ground.μ, ∀ s₀ H₀ : ℕ, ∃ m, ω ∉ unfinished univ
      (planS E (omitW E Fb (H₀ : ℝ≥0) j) (omitLen E H₀) (s₀ : ℝ≥0)) m := by
    rw [ae_all_iff]; intro s₀
    rw [ae_all_iff]; intro H₀
    have h0 := (plan_blocks E hpos hind hN (omitW E Fb (H₀ : ℝ≥0) j) (omitWLip E Fb j)
      (fun i ↦ planPath_lipschitz _ _ _ _ _)
      (fun i ↦ planPath_zero (by have := (omitLen E H₀).coe_nonneg; exact this) _ _ _)
      (omitLen_pos E H₀) (s₀ : ℝ≥0)).2.1
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simp only [not_exists, not_not, mem_ofPred_eq] at hω
    exact mem_iInter.mpr hω
  filter_upwards [hgood, hall] with ω hg hω s₀ H₀
  obtain ⟨s', hs'⟩ := exists_nat_ge s₀
  obtain ⟨H', hH'⟩ := exists_nat_ge H₀
  obtain ⟨M, hM⟩ := hω s' H'
  obtain ⟨m, -, hS⟩ := exists_success (mem_univ ω) hM
  obtain ⟨-, -, -, -, hpath⟩ := plan_blocks E hpos hind hN (omitW E Fb (H' : ℝ≥0) j)
    (omitWLip E Fb j) (fun i ↦ planPath_lipschitz _ _ _ _ _)
    (fun i ↦ planPath_zero (by have := (omitLen E H').coe_nonneg; exact this) _ _ _)
    (omitLen_pos E H') (s' : ℝ≥0)
  obtain ⟨hx, hξ⟩ := hpath ω hg m hS
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hY' : ∀ z, G.reads.attention z = z.val.1 + F z.val.2 := hY
  set a : ℝ≥0 := (s' : ℝ≥0) + m * omitLen E H'
  have hwin := omit_pathwise G F hY' hF a.coe_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg H')
    hx j hξ
  refine ⟨a + ramp E.mind.drift.activity.ν, ?_, fun k u l he hu ↦ ?_⟩
  · have : (s' : ℝ) ≤ a := by
      simp only [a]; push_cast
      have : (0 : ℝ) ≤ m * omitLen E H' := by positivity
      linarith
    linarith [ramp_pos E.mind.drift.activity.ν_pos]
  · refine events_select G hwin he ⟨hu.1, ?_⟩
    have := E.admission.pause_positive true
    change u ≤ (a : ℝ) + ramp E.mind.drift.activity.ν + (H' : ℝ) + E.mind.pause true
    linarith [hu.2]

/-- **The conditional long-gap block.** From every time `s`, on every event known at `s` on which
`𝒳(s) ≤ 2𝒳*`, with conditional chance at least the explicit price `𝔭_{H₀} > 0`, every native
selection in `[s + 𝔰, s + 𝔰 + H₀ + ρ]` selects `j`. -/
theorem omit_cylinder (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (j : Fin N) (H₀ s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[E.ground.filtration s] A)
    (hAX : ∀ ω ∈ A, actMoment E s ω ≤ 2 * momentStar E) :
    0 < planPrice E (omitWLip E Fb j) (omitLen E H₀) ∧
      ENNReal.ofReal (planPrice E (omitWLip E Fb j) (omitLen E H₀)) * E.ground.μ A ≤
        E.ground.μ (A ∩ {ω | ∀ k u l,
          (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, l) →
            u ∈ Icc ((s : ℝ) + ramp E.mind.drift.activity.ν)
              ((s : ℝ) + ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true) → l = j}) := by
  have hN : 0 < N := Fin.pos j
  obtain ⟨-, -, -, hmin, hpath⟩ := plan_blocks E hpos hind hN (omitW E Fb H₀ j)
    (omitWLip E Fb j) (fun i ↦ planPath_lipschitz _ _ _ _ _)
    (fun i ↦ planPath_zero (by have := (omitLen E H₀).coe_nonneg; exact this) _ _ _)
    (omitLen_pos E H₀) s
  refine ⟨tubePrice_pos (omitLen_pos E H₀) (tubeRadius_pos E one_pos) _,
    (hmin A hA hAX).trans (measure_mono_ae ?_)⟩
  filter_upwards [activity_good_ae E] with ω hg hω
  refine ⟨hω.1, fun k u l he hu ↦ ?_⟩
  obtain ⟨hx, hξ⟩ := hpath ω hg 0 hω.2
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hY' : ∀ z, G.reads.attention z = z.val.1 + F z.val.2 := hY
  have hs0 : (s + ((0 : ℕ) : ℝ≥0) * omitLen E H₀ : ℝ≥0) = s := by simp
  rw [hs0] at hx hξ
  have hwin := omit_pathwise G F hY' hF s.coe_nonneg (Real.sqrt_nonneg _) H₀.coe_nonneg hx j hξ
  exact events_select G hwin he hu


end
end MindFormal.A1059GeneralNoiseLongRun
