/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Cover
set_option linter.style.header false

/-! Paper 2, long-run attention, (17): the omission block. One stage favouring `j` lasts a ramp
`𝔰`, then `H₀ + ρ`. If the run starts it with every activity at most `ℜ` and every activity
innovation stays within `1` of the plan, then `j` is IV's qualifying winner throughout the
plateau, so every native selection there selects `j`: any other content `i` goes unselected for
`H₀ + ρ`. The block argument reaches such a block after every time, almost surely. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The omission plan for content `i`: one stage of length `𝔰 + H₀ + ρ` favouring `j`. -/
def omitPath (ν ρ b H₀ : ℝ) {N : ℕ} (j i : Fin N) : ℝ → ℝ :=
  planPath ν (ramp ν + H₀ + ρ) 1 (fun _ ↦ b) (fun _ ↦ stageSign j i)

/-- **The omission block keeps every other content unselected.** -/
theorem omit_pathwise (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb) {s R H₀ : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hH : 0 ≤ H₀) (hx : ∀ i, mindActivity (G.state s) i ≤ R)
    (j : Fin N)
    (hξ : ∀ i, ∀ r ∈ Icc s (s + (ramp G.data.activity.ν + H₀ + G.pause true)),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver s.toNNReal (.inr (.inl i)) -
        omitPath G.data.activity.ν (G.pause true)
          (coverAmp R (1 - G.data.activity.g) Fb G.reads.awarenessBar G.reads.attentionBar 1)
            H₀ j i (r - s)| ≤ 1) :
    ∀ t ∈ Icc (s + ramp G.data.activity.ν) (s + ramp G.data.activity.ν + H₀ + G.pause true),
      NativeWinner (focusGuard G t) (focusScore G t) j := by
  set ν := G.data.activity.ν
  set ρ := G.pause true
  set Tp := 1 - G.data.activity.g
  set α := G.reads.awarenessBar
  set ι := G.reads.attentionBar
  set b := coverAmp R Tp Fb α ι 1
  set σ := ramp ν
  set d := σ + H₀ + ρ
  have hν : 0 < ν := G.data.activity.ν_pos
  have hρ : 0 < ρ := G.pause_pos true
  have hσ : 0 < σ := ramp_pos hν
  have hd : 0 < d := by positivity
  have hTp : 0 < Tp := by simp only [Tp]; linarith [G.data.activity.g_lt_one]
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hF 0)
  have hb0 : 0 ≤ b := by simp only [b, coverAmp]; positivity
  have hstage : ∀ i, ∀ r ∈ Icc s (s + d), |G.driver r.toNNReal (.inr (.inl i)) -
      G.driver s.toNNReal (.inr (.inl i)) - stageSign j i * (ν * b) * (r - s)| ≤ 1 := by
    intro i r hr
    have h1 := hξ i r hr
    have hstep := planPath_step (ν := ν) (K := 1) (k := 0) hd.le Nat.one_pos (fun _ ↦ b)
      (fun _ ↦ stageSign j i) (v := r - s) (by linarith [hr.1]) (by linarith [hr.2])
    have h0 := planPath_zero (ν := ν) hd.le 1 (fun _ ↦ b) (fun _ ↦ stageSign j i)
    simp only [Nat.cast_zero, zero_mul, zero_add] at hstep
    rw [h0, sub_zero] at hstep
    change |_ - _ - planPath ν d 1 (fun _ ↦ b) (fun _ ↦ stageSign j i) (r - s)| ≤ 1 at h1
    rw [hstep] at h1
    convert h1 using 2; ring
  intro t ht
  set u := t - s
  have hu : u ∈ Icc 0 d := ⟨by simp only [u]; linarith [ht.1], by simp only [u, d]; linarith [ht.2]⟩
  have hb := stage_bounds G hs hb0 (by norm_num : (0 : ℝ) ≤ 1) j hx hstage hu
  have hat : s + u = t := by simp only [u]; ring
  rw [hat] at hb
  obtain ⟨hlow, hoth, -⟩ := hb
  have he : Real.exp (-ν * u) ≤ 1 / 4 := by
    rw [← exp_ramp hν]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have he0 := Real.exp_pos (-ν * u)
  have hxj : 3 / 4 * b - 2 ≤ mindActivity (G.state t) j := by nlinarith
  have hxl : ∀ l, l ≠ j → mindActivity (G.state t) l ≤ 2 := by
    intro l hl
    have h := hoth l hl
    have hneg : Tp - b + (R - (Tp - b)) * Real.exp (-ν * u) ≤ 0 := by
      have hbT : Tp ≤ b := by
        simp only [b, coverAmp]; nlinarith [abs_nonneg α, abs_nonneg ι]
      have h1 : (R - (Tp - b)) * Real.exp (-ν * u) ≤ (R - (Tp - b)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left he (by linarith)
      simp only [b, coverAmp] at h1 ⊢
      nlinarith [abs_nonneg α, abs_nonneg ι]
    rw [max_eq_right hneg] at h
    linarith
  have hFj := abs_le.mp (hF (mindValue (G.state t) j))
  refine dominant_wins G F hY t j ?_ ?_ fun l hl ↦ ?_
  · have := le_abs_self α
    simp only [b, coverAmp] at hxj
    nlinarith [abs_nonneg ι, hR]
  · have := le_abs_self ι
    simp only [b, coverAmp] at hxj
    nlinarith [abs_nonneg α, hR]
  · have hFl := abs_le.mp (hF (mindValue (G.state t) l))
    have := hxl l hl
    simp only [b, coverAmp] at hxj
    nlinarith [abs_nonneg α, abs_nonneg ι, hR]

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- The omission block length `𝔰 + H₀ + ρ`. -/
def omitLen (E : AdmittedExperiment Ω N n T Λ J) (H₀ : ℝ≥0) : ℝ≥0 :=
  ⟨ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true, by
    have := ramp_pos E.mind.drift.activity.ν_pos
    have := E.admission.pause_positive true
    positivity⟩

theorem omitLen_pos (E : AdmittedExperiment Ω N n T Λ J) (H₀ : ℝ≥0) : 0 < omitLen E H₀ := by
  have := ramp_pos E.mind.drift.activity.ν_pos
  have := E.admission.pause_positive true
  change (0 : ℝ) < ramp E.mind.drift.activity.ν + H₀ + E.mind.pause true
  positivity

/-- The omission plan of the run's activity innovations. -/
def omitW (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (H₀ : ℝ≥0) (j i : Fin N) : ℝ → ℝ :=
  omitPath E.mind.drift.activity.ν (E.mind.pause true)
    (coverAmp (coverR E) (1 - E.mind.drift.activity.g) Fb E.mind.reads.awarenessBar
      E.mind.reads.attentionBar 1) H₀ j i

/-- Its Lipschitz constants. -/
def omitWLip (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (j i : Fin N) : ℝ≥0 :=
  planLip E.mind.drift.activity.ν 1
    (fun _ ↦ coverAmp (coverR E) (1 - E.mind.drift.activity.g) Fb E.mind.reads.awarenessBar
      E.mind.reads.attentionBar 1) (fun _ ↦ stageSign j i)

/-- **Omissions recur.** In the class, for every content `j`, almost surely, after every time and
for every length `H₀`, there is a stretch of length `H₀` throughout which every native
selection selects `j`, and some selection there does. -/
theorem omit_recurrence (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (j : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s₀ H₀ : ℝ, ∃ t, s₀ ≤ t ∧ ∀ k u l,
      (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, l) →
        u ∈ Icc t (t + H₀) → l = j := by
  have hN : 0 < N := Fin.pos j
  have hgood := physicalBrownian_good_ae E.data.toPhysicalNoiseData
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
theorem omit_cylinder (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ)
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
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData] with ω hg hω
  refine ⟨hω.1, fun k u l he hu ↦ ?_⟩
  obtain ⟨hx, hξ⟩ := hpath ω hg 0 hω.2
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hY' : ∀ z, G.reads.attention z = z.val.1 + F z.val.2 := hY
  have hs0 : (s + ((0 : ℕ) : ℝ≥0) * omitLen E H₀ : ℝ≥0) = s := by simp
  rw [hs0] at hx hξ
  have hwin := omit_pathwise G F hY' hF s.coe_nonneg (Real.sqrt_nonneg _) H₀.coe_nonneg hx j hξ
  exact events_select G hwin he hu

end
end MindFormal.A1043LongRunAttention
