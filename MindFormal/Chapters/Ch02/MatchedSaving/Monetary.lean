import MindFormal.Chapters.Ch02.MatchedSaving.PhysicalReference
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- M6 is an additional calibration, never an identification obtained
from III. One projection is used across every tested horizon/element bank.
Headrooms are the positive remaining output thresholds from that read. -/
structure MonetaryCalibration {F : ReferenceFamily Ω N}
    {I : EquationInstance N n T Λ J} (C : PhysicalReference F I) where
  projection : (Fin n → T → ℝ) → ℝ
  (benefit cost : Ω → ℝ)
  read : ∀ ω i, i ∈ ({F.go, F.stay} : Set (Fin N)) → ∀ x,
    physicalReadReal I.reads.output x (C.values ω i) = max x 0 + projection (C.values ω i)
  learned : ∀ ω, projection (C.values ω F.go) - projection (C.values ω F.stay) =
    benefit ω - cost ω
  headG : ∀ ω, F.hG ω = I.reads.actionBar - projection (C.values ω F.go)
  headN : ∀ ω, F.hN ω = I.reads.actionBar - projection (C.values ω F.stay)

namespace MonetaryCalibration
variable {F : ReferenceFamily Ω N} {I : EquationInstance N n T Λ J}
  {C : PhysicalReference F I} (M : MonetaryCalibration C)

def cutoffL (ω : Ω) : ℝ := M.benefit ω - F.hN ω * (1 - (F.parameters ω).RL)
def cutoffH (ω : Ω) : ℝ := M.benefit ω - F.hN ω * (1 - (F.parameters ω).RH)

theorem headroom (ω : Ω) : F.hG ω = F.hN ω + M.cost ω - M.benefit ω := by
  rw [M.headG, M.headN]
  linarith [M.learned ω]

theorem cutoff_difference (ω : Ω) :
    M.cutoffL ω - M.cutoffH ω = F.hN ω * ((F.parameters ω).RL - (F.parameters ω).RH) ∧
    0 < M.cutoffL ω - M.cutoffH ω := by
  have he : M.cutoffL ω - M.cutoffH ω =
      F.hN ω * ((F.parameters ω).RL - (F.parameters ω).RH) := by
    unfold cutoffL cutoffH
    ring
  exact ⟨he, he ▸ mul_pos (F.hN_pos ω) (sub_pos.mpr (F.parameters ω).cutoff_order)⟩

theorem ratio_low (ω : Ω) : F.ratio ω < (F.parameters ω).RL ↔ M.cost ω < M.cutoffL ω := by
  unfold ReferenceFamily.ratio cutoffL
  rw [M.headroom]
  exact monetary_cutoff (F.hN_pos ω) _ _ _

theorem ratio_high (ω : Ω) : F.ratio ω < (F.parameters ω).RH ↔ M.cost ω < M.cutoffH ω := by
  unfold ReferenceFamily.ratio cutoffH
  rw [M.headroom]
  exact monetary_cutoff (F.hN_pos ω) _ _ _

theorem cutoffs_below_benefit (ω : Ω) :
    M.cutoffL ω < M.benefit ω ∧ M.cutoffH ω < M.benefit ω := by
  have hb := (F.parameters ω).cutoff_bounds
  have hH : (F.parameters ω).RH < 1 := hb.2.1.trans hb.2.2
  have hL := mul_pos (F.hN_pos ω) (sub_pos.mpr hb.2.2)
  have hH' := mul_pos (F.hN_pos ω) (sub_pos.mpr hH)
  dsimp [cutoffL, cutoffH]
  constructor <;> linarith

/-- Even a tie at V's threshold is excluded by the cost floor: the ratio
is at least one, while both matched-pool cutoffs are strictly below one. -/
theorem floor_no_reference (ω : Ω) (hc : M.benefit ω ≤ M.cost ω) :
    ω ∉ F.lowYes ∧ ω ∉ F.highYes := by
  have hr : 1 ≤ F.ratio ω := by
    unfold ReferenceFamily.ratio
    rw [M.headroom]
    exact (le_div_iff₀ (F.hN_pos ω)).mpr (by linarith)
  have hb := (F.parameters ω).cutoff_bounds
  have hL : (F.parameters ω).RL < F.ratio ω := hb.2.2.trans_le hr
  have hH : (F.parameters ω).RH < F.ratio ω := hb.2.1.trans hL
  constructor
  · exact fun h ↦ (not_lt_of_ge hL.le) ((F.low_off_tie ω hL.ne').mp h)
  · exact fun h ↦ (not_lt_of_ge hH.le) ((F.high_off_tie ω hH.ne').mp h)

theorem floor_reference_rates (μ : Measure Ω) (hc : ∀ ω, M.benefit ω ≤ M.cost ω) :
    μ.real F.lowYes = 0 ∧ μ.real F.highYes = 0 := by
  have hL : F.lowYes = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω ↦ (M.floor_no_reference ω (hc ω)).1
  have hH : F.highYes = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω ↦ (M.floor_no_reference ω (hc ω)).2
  simp only [hL, hH, measureReal_empty, and_self]

/-- A declared cost CDF. Its use below needs independently fixed other
parameters and null cost atoms, as supplied by a continuous cost law. -/
def costCDF (μ : Measure Ω) (c : ℝ) : ℝ := μ.real {ω | M.cost ω ≤ c}

theorem cdf_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (highMeas : MeasurableSet {ω | F.ratio ω < (F.parameters ω).RH})
    (noLowAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RL} = 0)
    (noHighAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RH} = 0)
    {cL cH : ℝ} (fixedL : ∀ ω, M.cutoffL ω = cL) (fixedH : ∀ ω, M.cutoffH ω = cH)
    (continuousCost : ∀ c, μ.real {ω | M.cost ω = c} = 0) :
    μ.real F.lowYes = M.costCDF μ cL ∧ μ.real F.highYes = M.costCDF μ cH ∧
    μ.real F.lowYes - μ.real F.highYes = M.costCDF μ cL - M.costCDF μ cH := by
  have hp := F.probability_gap μ highMeas noLowAtom noHighAtom
  have same (c : ℝ) : μ.real {ω | M.cost ω < c} = μ.real {ω | M.cost ω ≤ c} := by
    have he : {ω | M.cost ω ≤ c} \ {ω | M.cost ω = c} = {ω | M.cost ω < c} := by
      ext ω
      simp only [mem_sdiff, mem_ofPred_eq]
      exact lt_iff_le_and_ne.symm
    rw [← he]
    exact measureReal_sdiff_null (continuousCost c)
  have setsL : {ω | F.ratio ω < (F.parameters ω).RL} = {ω | M.cost ω < cL} := by
    ext ω
    simpa only [mem_ofPred_eq, fixedL] using M.ratio_low ω
  have setsH : {ω | F.ratio ω < (F.parameters ω).RH} = {ω | M.cost ω < cH} := by
    ext ω
    simpa only [mem_ofPred_eq, fixedH] using M.ratio_high ω
  have hL : μ.real F.lowYes = M.costCDF μ cL := hp.1.trans (by rw [setsL, same]; rfl)
  have hH : μ.real F.highYes = M.costCDF μ cH := hp.2.1.trans (by rw [setsH, same]; rfl)
  exact ⟨hL, hH, by rw [hL, hH]⟩

end MonetaryCalibration
end
end MindFormal.MatchedSaving
