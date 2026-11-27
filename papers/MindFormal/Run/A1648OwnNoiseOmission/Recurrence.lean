/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.NativeStage
import MindFormal.Run.A1648OwnNoiseOmission.StoppedMoment
import MindFormal.Run.A1625LongOmission.Recurrence
import MindFormal.Run.A1043LongRunAttention.Gaps
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A1043LongRunAttention A699Shared
open A1625LongOmission (blockStart blockStart_zero blockStart_succ le_blockStart)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB) {G : Fin N → ℝ}

theorem block_stopping {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (m : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (blockStart (τ ω) L m : WithTop ℝ≥0)) :=
  cut_add_stopping hτ ((m : ℝ≥0) * L)

def theta (H₀ : ℝ≥0) : ℝ :=
  Real.exp (-(member E).drift.activity.ν * stageLength E H₀)

def blockCost (G : Fin N → ℝ) (H₀ : ℝ≥0) : ℝ := (1 - theta E H₀) * momentStar E G

theorem theta_lt_one (H₀ : ℝ≥0) : theta E H₀ < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (member E).drift.activity.ν_pos) (stageLength_pos E H₀))

def successes (G : Fin N → ℝ) (j : Fin N) (τ : Ω → ℝ≥0) (H₀ : ℝ≥0) (h b : ℝ) (m : ℕ) : Set Ω :=
  stageSuccess E G j (fun ω ↦ blockStart (τ ω) (stageLength E H₀) m) H₀ h b

/-- Time through the end of the first successful stage. Each stage reached
contributes one full stage length, including the successful stage. -/
def stageWait (G : Fin N → ℝ) (j : Fin N) (τ : Ω → ℝ≥0) (H₀ : ℝ≥0) (h b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (stageLength E H₀ : ℝ≥0∞) *
    ∑' m, (unfinished univ (successes E G j τ H₀ h b) m).indicator (fun _ ↦ 1) ω

/-- The entering-state bound for the conditional mean wait. -/
def waitBound (G : Fin N → ℝ) (τ : Ω → ℝ≥0) (H₀ : ℝ≥0) (h b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (stageLength E H₀ : ℝ≥0∞) *
    (ENNReal.ofReal (actMoment E (τ ω) ω) / ENNReal.ofReal (blockCost E G H₀) +
      ENNReal.ofReal (2 / stagePrice E G H₀ h b))

variable {E}

private theorem block_measurable (C : ActivityNoise E G)
    (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H₀ : ℝ≥0) (h b : ℝ) (m : ℕ) :
    MeasurableSet[(block_stopping hτ (stageLength E H₀) (m + 1)).measurableSpace]
      (successes E G j τ H₀ h b m) := by
  have hs := stageSuccess_measurable C j (block_stopping hτ (stageLength E H₀) m) H₀ h b
  change MeasurableSet[(cut_add_stopping (block_stopping hτ (stageLength E H₀) m)
    (stageLength E H₀)).measurableSpace] (successes E G j τ H₀ h b m) at hs
  refine (cut_add_stopping (block_stopping hτ (stageLength E H₀) m) (stageLength E H₀)).measurableSpace_mono
    (block_stopping hτ (stageLength E H₀) (m + 1)) (fun ω ↦ WithTop.coe_le_coe.mpr ?_) _ hs
  rw [blockStart_succ]

private theorem unfinished_measurable (C : ActivityNoise E G)
    (j : Fin N) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H₀ : ℝ≥0) (h b : ℝ) (m : ℕ) :
    MeasurableSet (unfinished univ (successes E G j τ H₀ h b) m) := by
  induction m with
  | zero => exact MeasurableSet.univ
  | succ m ih =>
    exact ih.diff ((block_stopping hτ (stageLength E H₀) (m + 1)).measurableSpace_le _
      (block_measurable C j hτ H₀ h b m))

omit mΩ in
private theorem mem_unfinished {S : ℕ → Set Ω} {ω : Ω} (m : ℕ) :
    ω ∈ unfinished univ S m ↔ ∀ k < m, ω ∉ S k := by
  induction m with
  | zero => simp [unfinished]
  | succ m ih =>
    rw [unfinished, Set.mem_sdiff, ih]
    constructor
    · rintro ⟨h, hlast⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h k hk
      · exact hlast
    · intro h
      exact ⟨fun k hk ↦ h k (hk.trans (Nat.lt_succ_self m)), h m (Nat.lt_succ_self m)⟩

theorem wait_first (j : Fin N) (τ : Ω → ℝ≥0) (H₀ : ℝ≥0) (h b : ℝ) {ω : Ω} {m : ℕ}
    (hm : ω ∈ successes E G j τ H₀ h b m)
    (hprev : ∀ k < m, ω ∉ successes E G j τ H₀ h b k) :
    stageWait E G j τ H₀ h b ω = (stageLength E H₀ : ℝ≥0∞) * ((m : ℝ≥0∞) + 1) := by
  classical
  unfold stageWait
  congr 1
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · calc
      _ = ∑ _k ∈ Finset.range (m + 1), (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply indicator_of_mem _ _
        exact (mem_unfinished k).mpr fun l hl ↦ hprev l
          (hl.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = _ := by simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    apply indicator_of_notMem
    exact fun hx ↦ (mem_unfinished k).mp hx m (lt_of_lt_of_le (Nat.lt_succ_self m) hk) hm

section
variable (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) (j : Fin N) {τ : Ω → ℝ≥0}
  (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
  (H₀ : ℝ≥0) {h : ℝ} (hh : 0 < h) (b : ℝ)

include C floor hh hτ

private theorem block_hypotheses :
    let t (m : ℕ) (ω : Ω) := blockStart (τ ω) (stageLength E H₀) m
    let 𝒢 (m : ℕ) := (block_stopping hτ (stageLength E H₀) m).measurableSpace
    (∀ m, 𝒢 m ≤ 𝒢 (m + 1)) ∧
    (∀ m A, MeasurableSet[𝒢 m] A →
      ∫⁻ ω in A, ENNReal.ofReal (actMoment E (t (m + 1) ω) ω) ∂μ ≤
        ENNReal.ofReal (theta E H₀) * ∫⁻ ω in A, ENNReal.ofReal (actMoment E (t m ω) ω) ∂μ +
          ENNReal.ofReal (blockCost E G H₀) * μ A) ∧
    (∀ m A, MeasurableSet[𝒢 m] A →
      (∀ ω ∈ A, actMoment E (t m ω) ω ≤ 2 * momentStar E G) →
      ENNReal.ofReal (stagePrice E G H₀ h b) * μ A ≤
        μ (A ∩ successes E G j τ H₀ h b m)) := by
  dsimp only
  refine ⟨fun m ↦ (block_stopping hτ _ m).measurableSpace_mono (block_stopping hτ _ (m + 1))
    (fun ω ↦ WithTop.coe_le_coe.mpr ?_), ?_, ?_⟩
  · rw [blockStart_succ]
    exact le_self_add
  · intro m A hA
    simp only [blockStart_succ]
    exact sum_moment_at C floor (block_stopping hτ _ m) _ hA
  · intro m A hA hX
    exact stageSuccess_price C j (block_stopping hτ _ m) H₀ hh b hA hX

omit floor hh hτ in
/-- The bound is finite at every entering state, without a moment premise. -/
theorem waitBound_finite (i : Fin N) (ω : Ω) : waitBound E G τ H₀ h b ω < ⊤ := by
  have hd : 0 < blockCost E G H₀ :=
    mul_pos (sub_pos.mpr (theta_lt_one E H₀)) (momentStar_pos E C i)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hd).ne',
      ENNReal.ofReal_lt_top⟩)

/-- Measurable wait through the first successful stage, with its bound
conditional on the original full entering history. -/
theorem conditional_wait :
    Measurable (stageWait E G j τ H₀ h b) ∧
    ∀ᵐ ω ∂μ,
      condLExp (hτ.measurableSpace) μ (stageWait E G j τ H₀ h b) ω ≤
        waitBound E G τ H₀ h b ω ∧
      waitBound E G τ H₀ h b ω < ⊤ := by
  let L := stageLength E H₀
  let t (m : ℕ) (ω : Ω) := blockStart (τ ω) L m
  let S := successes E G j τ H₀ h b
  let U := unfinished univ S
  let p := stagePrice E G H₀ h b
  let d := blockCost E G H₀
  let 𝒢 (m : ℕ) := (block_stopping hτ (stageLength E H₀) m).measurableSpace
  have hU := unfinished_measurable C j hτ H₀ h b
  have hterm (m : ℕ) : Measurable ((U m).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hU m)
  have hsum : Measurable (fun ω ↦ ∑' m, (U m).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :=
    Measurable.tsum hterm
  have hW : Measurable (stageWait E G j τ H₀ h b) := measurable_const.mul hsum
  have hB : Measurable[hτ.measurableSpace] (waitBound E G τ H₀ h b) := by
    unfold waitBound
    exact measurable_const.mul
      (((actMoment_at_measurable E hτ).ennreal_ofReal.div measurable_const).add measurable_const)
  obtain ⟨hmono, hlyap, hmin⟩ := block_hypotheses C floor j hτ H₀ hh b
  have hθ : theta E H₀ < 1 := theta_lt_one E H₀
  have hbound {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
      ∫⁻ ω in A, stageWait E G j τ H₀ h b ω ∂μ ≤
        ∫⁻ ω in A, waitBound E G τ H₀ h b ω ∂μ := by
    have hA₀ : MeasurableSet[𝒢 0] A := by
      change MeasurableSet[(block_stopping hτ L 0).measurableSpace] A
      refine hτ.measurableSpace_mono (block_stopping hτ L 0) (fun ω ↦ WithTop.coe_le_coe.mpr ?_) _ hA
      rw [blockStart_zero]
    have hmass := (block_bounds 𝒢 (fun m ↦ (block_stopping hτ _ m).measurableSpace_le) hmono
      (fun m ω ↦ actMoment E (t m ω) ω) (fun m ↦ actMoment_at_measurable E (block_stopping hτ _ m)) S
      (block_measurable C j hτ H₀ h b) (ϑ := theta E H₀) (Real.exp_pos _).le hθ (momentStar_pos E C j)
      (stagePrice_pos E G H₀ h b) hlyap hmin hA₀).1
    have hmass' :
        ∑' m, μ (unfinished A S m) ≤
          (∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ) / ENNReal.ofReal d +
            ENNReal.ofReal (2 / p) * μ A := by simpa only [t, blockStart_zero, d, blockCost, p] using hmass
    have heq (m : ℕ) :
        ∫⁻ ω in A, (U m).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ =
          μ (unfinished A S m) := by
      rw [lintegral_indicator (hU m), Measure.restrict_restrict (hU m),
        setLIntegral_const, one_mul]
      rw [unfinished_inter A S m]
      exact congrArg μ (inter_comm _ _)
    have hX : Measurable (fun ω ↦ ENNReal.ofReal (actMoment E (τ ω) ω)) :=
      ((actMoment_at_measurable E hτ).mono (hτ.measurableSpace_le) (le_refl _)).ennreal_ofReal
    change (∫⁻ ω in A, (L : ℝ≥0∞) * ∑' m, (U m).indicator (fun _ ↦ 1) ω ∂μ) ≤
      ∫⁻ ω in A, (L : ℝ≥0∞) *
        (ENNReal.ofReal (actMoment E (τ ω) ω) / ENNReal.ofReal d + ENNReal.ofReal (2 / p)) ∂μ
    have hQ : Measurable (fun ω ↦ ENNReal.ofReal (actMoment E (τ ω) ω) / ENNReal.ofReal d +
        ENNReal.ofReal (2 / p)) := (hX.div measurable_const).add measurable_const
    rw [lintegral_const_mul _ hsum, lintegral_tsum (fun m ↦ (hterm m).aemeasurable),
      lintegral_const_mul _ hQ, lintegral_add_right _ measurable_const, setLIntegral_const]
    simp_rw [heq]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hX]
    gcongr
    simpa only [div_eq_mul_inv] using hmass'
  have hle : condLExp (hτ.measurableSpace) μ (stageWait E G j τ H₀ h b) ≤ᵐ[μ]
      waitBound E G τ H₀ h b := by
    have hf := hτ.measurableSpace_le
    apply ae_le_of_ae_le_trim (hm := hf)
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ.trim hf)
      (measurable_condLExp _ _ _)
    intro A hA _
    rw [setLIntegral_condLExp_trim hf _ _ hA, setLIntegral_trim hf hB hA]
    exact hbound hA
  refine ⟨hW, ?_⟩
  exact hle.mono fun ω hw ↦ ⟨hw, waitBound_finite C (τ := τ) H₀ (h := h) b j ω⟩

/-- Almost surely there is a first successful block and the wait is its
completion time, measured from the entering block start. -/
theorem first_success_ae :
    ∀ᵐ ω ∂μ, ∃ m, ω ∈ successes E G j τ H₀ h b m ∧
      (∀ k < m, ω ∉ successes E G j τ H₀ h b k) ∧
      stageWait E G j τ H₀ h b ω = (stageLength E H₀ : ℝ≥0∞) * ((m : ℝ≥0∞) + 1) := by
  classical
  let t (m : ℕ) (ω : Ω) := blockStart (τ ω) (stageLength E H₀) m
  let S := successes E G j τ H₀ h b
  let 𝒢 (m : ℕ) := (block_stopping hτ (stageLength E H₀) m).measurableSpace
  obtain ⟨hmono, hlyap, hmin⟩ := block_hypotheses C floor j hτ H₀ hh b
  have hnull := block_ae 𝒢 (fun m ↦ (block_stopping hτ _ m).measurableSpace_le) hmono
    (fun m ω ↦ actMoment E (t m ω) ω) (fun m ↦ actMoment_at_measurable E (block_stopping hτ _ m)) S
    (block_measurable C j hτ H₀ h b) (Real.exp_pos _).le (theta_lt_one E H₀) (momentStar_pos E C j)
    (stagePrice_pos E G H₀ h b) hlyap hmin
  have hgood : ∀ᵐ ω ∂μ, ω ∉ ⋂ m, unfinished univ S m := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [hgood] with ω hω
  have hm : ∃ m, ω ∈ S m := by
    by_contra! hn
    exact hω (mem_iInter.mpr fun m ↦ (mem_unfinished m).mpr fun k _ ↦ hn k)
  have hfirst := Nat.find_spec hm
  have hprev : ∀ k < Nat.find hm, ω ∉ S k := fun _ hk ↦ Nat.find_min hm hk
  exact ⟨Nat.find hm, hfirst, hprev, wait_first j τ H₀ h b hfirst hprev⟩

end

/-- Recurring native holds across all integer starting times and omission
lengths use the same price and stage length at each fixed horizon. -/
private theorem holds_ae (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) (j : Fin N)
    (F : (Fin n → T → ℝ) → ℝ) {Fb h b : ℝ}
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) :
    ∀ᵐ ω ∂μ, ∀ (s H : ℕ), ∃ u : ℝ≥0, (s : ℝ≥0) ≤ u ∧
      NativeHold E j u (H : ℝ≥0) ω := by
  apply ae_all_iff.mpr
  intro s
  apply ae_all_iff.mpr
  intro H
  let τ : Ω → ℝ≥0 := fun _ ↦ (s : ℝ≥0)
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_const _ _
  let L := stageLength E (H : ℝ≥0)
  filter_upwards [first_success_ae C floor j hτ (H : ℝ≥0) hh b,
    ae_all_iff.mpr (fun m ↦ stageSuccess_hold C floor F hY hF hh hb j
      (block_stopping hτ L m) (H : ℝ≥0))] with ω hfirst hhold
  obtain ⟨m, hm, _, _⟩ := hfirst
  exact ⟨blockStart (s : ℝ≥0) L m, le_blockStart _ _ _, hhold m hm⟩

/-- Native visits before and after a closed omission bracket a gap between
consecutive visits. The recurring holds supply both visits on the same run. -/
theorem consecutive_gaps (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) {i j : Fin N} (hij : i ≠ j)
    (F : (Fin n → T → ℝ) → ℝ) {Fb h b : ℝ}
    (hY : ∀ z, (member E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hh : 0 < h) (hb : stageAmplitude E G Fb h < b) :
    ∀ᵐ ω ∂μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      event E ω true k₁ = some (t₁, i) ∧
      event E ω true k₂ = some (t₂, i) ∧
      t₁ < t₂ ∧ D < t₂ - t₁ ∧
      ∀ k u, event E ω true k = some (u, i) →
        u ∉ Ioo t₁ t₂ := by
  filter_upwards [holds_ae C floor i F hY hF hh hb, holds_ae C floor j F hY hF hh hb] with ω hi hj
  let ℓ := ramp (member E).drift.activity.ν
  have hℓ := ramp_pos (member E).drift.activity.ν_pos
  have visits (x : ℝ) : ∃ k u, event E ω true k = some (u, i) ∧ x ≤ u := by
    obtain ⟨s, hs⟩ := exists_nat_ge (max x ((E.observed.release () ω true : ℝ)))
    obtain ⟨t, hst, ht⟩ := hi s 0
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hr := (le_max_right x ((E.observed.release () ω true : ℝ))).trans (hs.trans hst')
    have hρ := E.observed.pause_positive () true
    have ha : 0 ≤ (t : ℝ) + ℓ := by positivity
    have hready := (cut_release_le_pause_iff E (fun _ ↦ ((t : ℝ) + ℓ).toNNReal) ω true).mpr (by
      rw [Real.coe_toNNReal _ ha]
      linarith)
    obtain ⟨k, u, hku, hu⟩ := ht.2.2 hready
    have hxu := (le_max_left x ((E.observed.release () ω true : ℝ))).trans (hs.trans hst')
    exact ⟨k, u, hku, by linarith [hu.1]⟩
  intro D
  obtain ⟨H, hH⟩ := exists_nat_ge D
  obtain ⟨k₀, u₀, he₀, _⟩ := visits 0
  obtain ⟨s, hs⟩ := exists_nat_ge u₀
  obtain ⟨t, hst, ht⟩ := hj s H
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  obtain ⟨k₃, u₃, he₃, hu₃⟩ := visits ((t : ℝ) + ℓ + H)
  obtain ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, hgap, hno⟩ :=
    gap_of_stretch E ω (i := i) (t := (t : ℝ) + ℓ) (H := (H : ℝ)) (by positivity)
      he₀ (by linarith) he₃ hu₃ (by
        intro k u he hu
        apply hij (ht.2.1 k u i he ⟨hu.1, ?_⟩)
        have hρ := E.observed.pause_positive () true
        change u ≤ (t : ℝ) + (ℓ + ((H : ℝ≥0) : ℝ) + (member E).pause true)
        simp only [NNReal.coe_natCast]
        linarith [hu.2])
  exact ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, hH.trans_lt hgap, hno⟩

end
end MindFormal.A1648OwnNoiseOmission
