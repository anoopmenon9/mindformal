/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.PlanBlocks
set_option linter.style.header false

/-! Paper 2, long-run attention, (14): the cover time after any fixed origin `s`, conditionally on
everything known at `s`, has finite mean and an explicit exponential tail. The blocks are the
cover blocks of length `𝔏 = N(log 4/ν + ρ)`; a block succeeds when the activity moment at its
start is at most `2𝒳*` and the original sources follow the cover plan within the tube radius.
Success makes the run select every content within the block. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The cover time after `s`: the least `t` such that every content has a native focus selection
in `[s, s + t]` (`⊤` if none). -/
def coverTime (G : PhysicalGlobalData N n T Λ) (s : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∀ j, ∃ k u, G.event true k = some (u, j) ∧ u ∈ Icc s (s + t)), (t : ℝ≥0∞)

/-- The wait after `s` until content `i`'s next native focus selection (`⊤` if none). -/
def returnTime (G : PhysicalGlobalData N n T Λ) (s : ℝ) (i : Fin N) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∃ k u, G.event true k = some (u, i) ∧ u ∈ Icc s (s + t)), (t : ℝ≥0∞)

theorem coverTime_le (G : PhysicalGlobalData N n T Λ) {s : ℝ} {t : ℝ≥0}
    (h : ∀ j, ∃ k u, G.event true k = some (u, j) ∧ u ∈ Icc s (s + t)) :
    coverTime G s ≤ t := iInf₂_le t h

theorem returnTime_le_coverTime (G : PhysicalGlobalData N n T Λ) (s : ℝ) (i : Fin N) :
    returnTime G s i ≤ coverTime G s :=
  iInf_mono fun _ ↦ iInf_mono' fun h ↦ ⟨h i, le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- (9)'s cover block length `𝔏 = N(log 4/ν + ρ)`. -/
def coverLen (E : AdmittedExperiment Ω N n T Λ J) : ℝ≥0 :=
  ⟨N * (ramp E.mind.drift.activity.ν + E.mind.pause true), by
    have := ramp_pos E.mind.drift.activity.ν_pos
    have := E.admission.pause_positive true
    positivity⟩

/-- (7)'s amplitude for this mind and value-read bound `J`. -/
def coverB (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) : ℝ :=
  coverAmp (coverR E) (1 - E.mind.drift.activity.g) Fb E.mind.reads.awarenessBar
    E.mind.reads.attentionBar N

/-- The cover plan of content `i`'s activity innovation. -/
def coverW (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (i : Fin N) : ℝ → ℝ :=
  coverPath E.mind.drift.activity.ν (E.mind.pause true) (coverB E Fb) N i

/-- Its Lipschitz constant. -/
def coverWLip (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (i : Fin N) : ℝ≥0 :=
  planLip E.mind.drift.activity.ν N (fun _ ↦ coverB E Fb) (fun k ↦ coverDir k i)

/-- (11)'s block success price `𝔭`. -/
def coverPrice (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) : ℝ :=
  planPrice E (coverWLip E Fb) (coverLen E)

/-- (13)'s `ϑ = e^{−ν𝔏}`. -/
def coverTheta (E : AdmittedExperiment Ω N n T Λ J) : ℝ :=
  Real.exp (-E.mind.drift.activity.ν * coverLen E)

theorem coverLen_pos (E : AdmittedExperiment Ω N n T Λ J) (hN : 0 < N) : 0 < coverLen E := by
  have := ramp_pos E.mind.drift.activity.ν_pos
  have := E.admission.pause_positive true
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change (0 : ℝ) < N * (ramp E.mind.drift.activity.ν + E.mind.pause true)
  positivity

theorem coverW_lipschitz (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (i : Fin N) :
    LipschitzWith (coverWLip E Fb i) (coverW E Fb i) := planPath_lipschitz _ _ _ _ _

theorem coverW_zero (E : AdmittedExperiment Ω N n T Λ J) (Fb : ℝ) (i : Fin N) :
    coverW E Fb i 0 = 0 := planPath_zero (by
  have := ramp_pos E.mind.drift.activity.ν_pos; have := E.admission.pause_positive true
  positivity) _ _ _

/-- **A successful cover block visits every content inside the block.** -/
theorem cover_success (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hN : 0 < N) (s : ℝ≥0) {ω : Ω} (hg : E.data.toPhysicalNoiseData.Good ω) {m : ℕ}
    (hS : ω ∈ planS E (coverW E Fb) (coverLen E) s m) (j : Fin N) :
    ∃ k u, (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, j) ∧
      u ∈ Icc ((s + m * coverLen E : ℝ≥0) : ℝ) ((s + m * coverLen E : ℝ≥0) + coverLen E) := by
  obtain ⟨-, -, -, -, hpath⟩ := plan_blocks E hpos hind hN (coverW E Fb) (coverWLip E Fb)
    (coverW_lipschitz E Fb) (coverW_zero E Fb) (coverLen_pos E hN) s
  obtain ⟨hx, hξ⟩ := hpath ω hg m hS
  have hY' : ∀ z, (E.data.toPhysicalNoiseData.globalData ω).reads.attention z =
      z.val.1 + F z.val.2 := hY
  exact cover_pathwise _ F hY' hF (s + m * coverLen E : ℝ≥0).coe_nonneg
    (Real.sqrt_nonneg _) hx hξ j

/-- After a success in block `m < M`, the cover time is at most `M𝔏`. -/
theorem cover_le_of_success (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hN : 0 < N) (s : ℝ≥0) {ω : Ω} (hg : E.data.toPhysicalNoiseData.Good ω) {m M : ℕ}
    (hm : m < M) (hS : ω ∈ planS E (coverW E Fb) (coverLen E) s m) :
    coverTime (E.data.toPhysicalNoiseData.globalData ω) s ≤
      ENNReal.ofReal (M * coverLen E) := by
  set L := coverLen E
  have hLr : (0 : ℝ) < L := coverLen_pos E hN
  have hcast : ENNReal.ofReal ((M : ℝ) * L) = (((M : ℝ≥0) * L : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  rw [hcast]
  apply coverTime_le
  intro j
  obtain ⟨k, u, he, hu⟩ := cover_success E F hY hF hpos hind hN s hg hS j
  have hm' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
  refine ⟨k, u, he, ⟨?_, ?_⟩⟩
  · have : (s : ℝ) ≤ ((s + m * L : ℝ≥0) : ℝ) := by push_cast; nlinarith
    linarith [hu.1]
  · have h1 : ((s + m * L : ℝ≥0) : ℝ) + L = s + ((m : ℝ) + 1) * L := by push_cast; ring
    have h2 : ((((M : ℝ≥0) * L : ℝ≥0)) : ℝ) = (M : ℝ) * L := by push_cast; ring
    rw [h2]
    nlinarith [hu.2]

/-- **The cover after every fixed origin, (14).** -/
theorem cover_bounds (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (hN : 0 < N) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[E.ground.filtration s] A) :
    ∫⁻ ω in A, coverTime (E.data.toPhysicalNoiseData.globalData ω) s ∂E.ground.μ ≤
        ENNReal.ofReal (coverLen E) *
          ((∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ) /
              ENNReal.ofReal ((1 - coverTheta E) * momentStar E) +
            ENNReal.ofReal (2 / coverPrice E Fb) * E.ground.μ A) ∧
      ∀ m : ℕ, E.ground.μ (A ∩ {ω | ENNReal.ofReal (m * coverLen E) <
          coverTime (E.data.toPhysicalNoiseData.globalData ω) s}) ≤
        ENNReal.ofReal ((1 - tailGamma (coverTheta E) (coverPrice E Fb)) ^ m) *
          (E.ground.μ A + ENNReal.ofReal (tailChi (coverTheta E) (momentStar E) (coverPrice E Fb)) *
            ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ) := by
  set μ := E.ground.μ
  set L := coverLen E
  have hL : 0 < L := coverLen_pos E hN
  have hLr : (0 : ℝ) < L := hL
  set S := planS E (coverW E Fb) L s
  obtain ⟨hblock, -, hSmeas, -, -⟩ := plan_blocks E hpos hind hN (coverW E Fb) (coverWLip E Fb)
    (coverW_lipschitz E Fb) (coverW_zero E Fb) hL s
  obtain ⟨hmean, htail⟩ := hblock A hA
  have hgood := physicalBrownian_good_ae E.data.toPhysicalNoiseData
  have hAm : MeasurableSet A := E.ground.filtration.le s _ hA
  have hmeasU : ∀ m, MeasurableSet (unfinished A S m) := by
    intro m
    induction m with
    | zero => exact hAm
    | succ m ih => exact ih.diff (hSmeas m)
  have hbefore : ∀ ω, E.data.toPhysicalNoiseData.Good ω → ∀ M, ω ∈ A →
      ω ∉ unfinished A S M →
      coverTime (E.data.toPhysicalNoiseData.globalData ω) s ≤ ENNReal.ofReal (M * L) := by
    intro ω hg M hA' hM
    obtain ⟨m, hm, hS⟩ := exists_success hA' hM
    exact cover_le_of_success E F hY hF hpos hind hN s hg hm hS
  refine ⟨?_, fun m ↦ ?_⟩
  · have hpt : ∀ᵐ ω ∂μ.restrict A, coverTime (E.data.toPhysicalNoiseData.globalData ω) s ≤
        ENNReal.ofReal L * ∑' m, (unfinished A S m).indicator 1 ω := by
      rw [ae_restrict_iff' hAm]
      filter_upwards [hgood] with ω hg hA'
      by_cases hall : ∀ m, ω ∈ unfinished A S m
      · have : ∑' m, (unfinished A S m).indicator (1 : Ω → ℝ≥0∞) ω = ⊤ := by
          simp only [Set.indicator_of_mem (hall _), Pi.one_apply]
          exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
        rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hLr).ne']
        exact le_top
      · push Not at hall
        classical
        set M := Nat.find hall
        have hM := Nat.find_spec hall
        have hlt : ∀ m < M, ω ∈ unfinished A S m := fun m hm ↦ not_not.mp (Nat.find_min hall hm)
        have hsum : ∑' m, (unfinished A S m).indicator (1 : Ω → ℝ≥0∞) ω = M := by
          rw [tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
            rw [Finset.mem_range, not_lt] at hm
            exact Set.indicator_of_notMem (fun h ↦ hM (unfinished_anti hm h)) _]
          rw [Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem
            (hlt m (Finset.mem_range.mp hm)) _]
          simp
        rw [hsum]
        refine (hbefore ω hg M hA' hM).trans_eq ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
    calc ∫⁻ ω in A, coverTime (E.data.toPhysicalNoiseData.globalData ω) s ∂μ
        ≤ ∫⁻ ω in A, ENNReal.ofReal L * ∑' m, (unfinished A S m).indicator 1 ω ∂μ :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal L * ∑' m, μ (unfinished A S m) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun m ↦
            (measurable_one.indicator (hmeasU m)).aemeasurable]
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [lintegral_indicator_one (hmeasU m), Measure.restrict_apply (hmeasU m),
            inter_eq_left.mpr (unfinished_sub m)]
      _ ≤ _ := by gcongr; exact hmean
  · refine (measure_mono_ae ?_).trans (htail m)
    filter_upwards [hgood] with ω hg hω
    obtain ⟨hA', hlt⟩ := hω
    by_contra hU
    exact absurd (hbefore ω hg m hA' hU) (not_le.mpr hlt)

/-- **Every content is selected again after every time, almost surely.** -/
theorem cover_recurrence (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s₀ : ℝ, ∀ j : Fin N, ∃ k u,
      (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, j) ∧ s₀ ≤ u := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Filter.Eventually.of_forall fun _ _ j ↦ j.elim0
  have hgood := physicalBrownian_good_ae E.data.toPhysicalNoiseData
  have hall : ∀ᵐ ω ∂E.ground.μ, ∀ s₀ : ℕ, ∃ m, ω ∉ unfinished univ
      (planS E (coverW E Fb) (coverLen E) (s₀ : ℝ≥0)) m := by
    rw [ae_all_iff]
    intro s₀
    have h0 := (plan_blocks E hpos hind hN (coverW E Fb) (coverWLip E Fb)
      (coverW_lipschitz E Fb) (coverW_zero E Fb) (coverLen_pos E hN) (s₀ : ℝ≥0)).2.1
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simp only [not_exists, not_not, mem_ofPred_eq] at hω
    exact mem_iInter.mpr hω
  filter_upwards [hgood, hall] with ω hg hω s₀ j
  obtain ⟨s', hs'⟩ := exists_nat_ge s₀
  obtain ⟨M, hM⟩ := hω s'
  obtain ⟨m, -, hS⟩ := exists_success (mem_univ ω) hM
  obtain ⟨k, u, he, hu⟩ := cover_success E F hY hF hpos hind hN (s' : ℝ≥0) hg hS j
  refine ⟨k, u, he, ?_⟩
  have : (s' : ℝ) ≤ (((s' : ℝ≥0) + m * coverLen E : ℝ≥0) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ m * coverLen E := by positivity
    linarith
  linarith [hu.1]

end
end MindFormal.A1043LongRunAttention
