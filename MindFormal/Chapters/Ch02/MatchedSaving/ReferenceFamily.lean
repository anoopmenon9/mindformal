import MindFormal.Chapters.Ch02.MatchedSaving.Race
import MindFormal.Chapters.Ch02.MatchedSaving.Population
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- M1--M5's labelled calculation. Its pool contains every content,
including both price accounts and all remaining background. Its scores are
the held reference output reads (masked below the bar for nonoutputs), not
live stochastic scores. Initial release zero is the eligible native clock.
The `NativeSearch` fields define first act and priority; none supplies a
winner. Parameters and thresholds may vary with the common preparation. -/
structure ReferenceFamily (Ω : Type*) [MeasurableSpace Ω] (N : ℕ) where
  parameters : Ω → PoolParameters
  (sigma K calcL calcH jacketL jacketH : Ω → ℝ)
  (zL zH : Ω → Fin N → ℝ)
  sigma_pos : ∀ ω, 0 < sigma ω
  K_pos : ∀ ω, 0 < K ω
  zL_nonneg : ∀ ω i, 0 ≤ zL ω i
  zH_nonneg : ∀ ω i, 0 ≤ zH ω i
  go : Fin N
  stay : Fin N
  distinct : go ≠ stay
  savingL : ∀ ω, zL ω go = (parameters ω).S
  savingH : ∀ ω, zH ω go = (parameters ω).S
  stayingL : ∀ ω, zL ω stay = (parameters ω).Q
  stayingH : ∀ ω, zH ω stay = (parameters ω).Q
  poolL : ∀ ω, pool (sigma ω) (zL ω) = (parameters ω).PL
  poolH : ∀ ω, pool (sigma ω) (zH ω) = (parameters ω).PH
  accountL : ∀ ω, (parameters ω).PL = K ω + (parameters ω).S +
    (parameters ω).Q + calcL ω + jacketH ω
  accountH : ∀ ω, (parameters ω).PH = K ω + (parameters ω).S +
    (parameters ω).Q + calcH ω + jacketL ω
  (nu hG hN horizon bar : Ω → ℝ)
  nu_pos : ∀ ω, 0 < nu ω
  hG_pos : ∀ ω, 0 < hG ω
  hN_pos : ∀ ω, 0 < hN ω
  deadlineH : ∀ ω, hN ω < referenceActivity (nu ω) (parameters ω).aNH 0 (horizon ω)
  (scoreL scoreH : Ω → ℝ → Fin N → ℝ)
  readGL : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω),
    bar ω ≤ scoreL ω t go ↔ hG ω ≤ referenceActivity (nu ω) (parameters ω).aGL 0 t
  readGH : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω),
    bar ω ≤ scoreH ω t go ↔ hG ω ≤ referenceActivity (nu ω) (parameters ω).aGH 0 t
  readNL : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω),
    bar ω ≤ scoreL ω t stay ↔ hN ω ≤ referenceActivity (nu ω) (parameters ω).aNL 0 t
  readNH : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω),
    bar ω ≤ scoreH ω t stay ↔ hN ω ≤ referenceActivity (nu ω) (parameters ω).aNH 0 t
  rivalsL : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω), ∀ j,
    j ≠ go → j ≠ stay → scoreL ω t j < bar ω
  rivalsH : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (horizon ω), ∀ j,
    j ≠ go → j ≠ stay → scoreH ω t j < bar ω
  searchL : ∀ ω, NativeSearch (fun t j ↦ scoreL ω t j - bar ω) (scoreL ω) 0 (horizon ω)
  searchH : ∀ ω, NativeSearch (fun t j ↦ scoreH ω t j - bar ω) (scoreH ω) 0 (horizon ω)

namespace ReferenceFamily
variable (F : ReferenceFamily Ω N)

/-- The sole source deadline is the high-pool N deadline. It implies a
positive horizon and, by complete-pool ordering, the low-pool deadline. -/
theorem horizon_pos (ω : Ω) : 0 < F.horizon ω := by
  have ha := (F.parameters ω).targets_pos.2.2.2
  have hh := F.deadlineH ω
  have hn := F.hN_pos ω
  dsimp [referenceActivity] at hh
  have he : Real.exp (-F.nu ω * F.horizon ω) < 1 := by nlinarith
  have hexp := Real.exp_lt_one_iff.mp he
  nlinarith [F.nu_pos ω]

theorem deadlineL (ω : Ω) :
    F.hN ω < referenceActivity (F.nu ω) (F.parameters ω).aNL 0 (F.horizon ω) := by
  have he : 0 ≤ 1 - Real.exp (-F.nu ω * F.horizon ω) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith [F.nu_pos ω, F.horizon_pos ω]
  have hQ : 0 < (F.parameters ω).Q := (F.parameters ω).S_pos.trans
    (F.parameters ω).support_order
  have hd : 0 < (F.parameters ω).aNL - (F.parameters ω).aNH := by
    rw [(F.parameters ω).both_share_changes.2]
    exact div_pos (mul_pos hQ (sub_pos.mpr (F.parameters ω).pool_order))
      (mul_pos (F.parameters ω).PL_pos (F.parameters ω).PH_pos)
  have hmul := mul_nonneg hd.le he
  have hh := F.deadlineH ω
  dsimp [referenceActivity] at hh ⊢
  nlinarith

def ratio (ω : Ω) : ℝ := F.hG ω / F.hN ω
def lowYes : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) (F.horizon ω),
  (F.searchL ω).event = some (t, F.go)}
def highYes : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) (F.horizon ω),
  (F.searchH ω).event = some (t, F.go)}

theorem low_off_tie (ω : Ω) (h : F.ratio ω ≠ (F.parameters ω).RL) :
    ω ∈ F.lowYes ↔ F.ratio ω < (F.parameters ω).RL := by
  have h' : F.hG ω / F.hN ω ≠ (F.parameters ω).aGL / (F.parameters ω).aNL := by
    simpa only [lowYes, mem_ofPred_eq, ratio, (F.parameters ω).ratio_low] using h
  simpa only [lowYes, mem_ofPred_eq, ratio, (F.parameters ω).ratio_low] using
    native_off_tie F.go F.stay F.distinct
    (F.nu_pos ω) (F.parameters ω).targets_pos.1 (F.parameters ω).targets_pos.2.2.1
    (F.hG_pos ω) (F.hN_pos ω) (F.deadlineL ω) (F.readGL ω) (F.readNL ω)
    (F.rivalsL ω) (F.searchL ω) h'

theorem high_off_tie (ω : Ω) (h : F.ratio ω ≠ (F.parameters ω).RH) :
    ω ∈ F.highYes ↔ F.ratio ω < (F.parameters ω).RH := by
  have h' : F.hG ω / F.hN ω ≠ (F.parameters ω).aGH / (F.parameters ω).aNH := by
    simpa only [highYes, mem_ofPred_eq, ratio, (F.parameters ω).ratio_high] using h
  simpa only [highYes, mem_ofPred_eq, ratio, (F.parameters ω).ratio_high] using
    native_off_tie F.go F.stay F.distinct
    (F.nu_pos ω) (F.parameters ω).targets_pos.2.1 (F.parameters ω).targets_pos.2.2.2
    (F.hG_pos ω) (F.hN_pos ω) (F.deadlineH ω) (F.readGH ω) (F.readNH ω)
    (F.rivalsH ω) (F.searchH ω) h'

/-- M5's exact reference probability law is derived from the first-event
search and the common preparation measure. The two tie sets are null. -/
theorem probability_gap (μ : Measure Ω) [IsProbabilityMeasure μ]
    (highMeas : MeasurableSet {ω | F.ratio ω < (F.parameters ω).RH})
    (noLowAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RL} = 0)
    (noHighAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RH} = 0) :
    μ.real F.lowYes = μ.real {ω | F.ratio ω < (F.parameters ω).RL} ∧
    μ.real F.highYes = μ.real {ω | F.ratio ω < (F.parameters ω).RH} ∧
    μ.real F.lowYes - μ.real F.highYes =
      μ.real {ω | (F.parameters ω).RH < F.ratio ω ∧ F.ratio ω < (F.parameters ω).RL} := by
  have lowAE : F.lowYes =ᵐ[μ] {ω | F.ratio ω < (F.parameters ω).RL} := by
    have ha := measure_eq_zero_iff_ae_notMem.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp noLowAtom)
    filter_upwards [ha] with ω hω
    exact propext (F.low_off_tie ω hω)
  have highAE : F.highYes =ᵐ[μ] {ω | F.ratio ω < (F.parameters ω).RH} := by
    have ha := measure_eq_zero_iff_ae_notMem.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp noHighAtom)
    filter_upwards [ha] with ω hω
    exact propext (F.high_off_tie ω hω)
  have hl : μ.real F.lowYes = μ.real {ω | F.ratio ω < (F.parameters ω).RL} :=
    congrArg ENNReal.toReal (measure_congr lowAE)
  have hh : μ.real F.highYes = μ.real {ω | F.ratio ω < (F.parameters ω).RH} :=
    congrArg ENNReal.toReal (measure_congr highAE)
  refine ⟨hl, hh, ?_⟩
  rw [hl, hh]
  exact preparation_gap μ F.ratio (fun ω ↦ (F.parameters ω).RL)
    (fun ω ↦ (F.parameters ω).RH) highMeas
    (fun ω ↦ (F.parameters ω).cutoff_order) noHighAtom

end ReferenceFamily
end
end MindFormal.MatchedSaving
