import MindFormal.Chapters.Ch07Concepts.CoholdingPlateauError
import MindFormal.Chapters.Ch07Concepts.CoholdingHelpHarmBanks
import MindFormal.Chapters.Ch07Concepts.CoholdingSourcePrice
set_option linter.style.header false

/-! A paid finite native preparation of CC1's help bank. This is not
the acquired forward/return comparison or the two-whole held probability. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open CoholdingExample CoholdingCertificate AccessibleOutcome

def helpParameters : Parameters where
  ν := 1
  m := 1
  rate := 10000
  ν_pos := by norm_num
  m_pos := by norm_num
  rate_pos := by norm_num

def helpHorizon : ℝ≥0 := ⟨helpDose, helpDose_pos.le⟩

theorem help_ramp_fits : (1 / 1000 : ℝ) ≤ helpDose := by
  have hlog := Real.one_sub_inv_le_log_of_pos (x := (15 / 7 : ℝ)) (by norm_num)
  norm_num at hlog
  unfold helpDose
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- Every entry of the finite ramp-prepared full bank is within the
explicit error 0.00005895 of 0.1, including the diagonals. -/
theorem help_ramp_bank (i j : Fin 3) :
    |rampRow 1 (9 / 10) 10000 (1 / 1000) helpActivity 0 i helpDose j - 1 / 10| ≤
      1179 / 20000000 := by
  have h := ramp_row_plateau_error (m := 1) (β := 9 / 10) (lam := 10000)
    (t₀ := 1 / 1000) (H := helpDose) (a := helpActivity) (U := 0) (i := i)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [helpActivity])
    (by norm_num) (by norm_num) (by norm_num) help_ramp_fits
    (by norm_num [plateauLoss, helpActivity, Fin.sum_univ_three]) j
  have he := help_decay
  norm_num [plateauLoss, plateauSource, lossLagBill, sourceLagBill,
    helpActivity, Fin.sum_univ_three] at h
  norm_num at he
  rw [he] at h
  norm_num at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual terminal bank and both quiet native clocks. The event
is defined on the admitted mind's own original ground, not an installed bank. -/
def nativeHelpBank (C : ConstantSetting helpHorizon Ω 3 1 Unit Unit) (δ : ℝ) : Set Ω :=
  {ω | (∀ c k, (((C.actual ω).native helpHorizon c).search k).event = none) ∧
    ∀ i j, |mindRelation ((C.actual ω).state helpDose) i j - 1 / 10| <
      δ + 1179 / 20000000}

theorem help_corridor_bank (C : ConstantSetting helpHorizon Ω 3 1 Unit Unit)
    (δ : ℝ) : nativeCorridor C
      (rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0) δ ⊆
      nativeHelpBank C δ := by
  intro ω hω
  refine ⟨hω.1, ?_⟩
  intro i j
  have htime : helpDose ∈ Icc (0 : ℝ) (helpHorizon : ℝ) :=
    ⟨helpDose_pos.le, le_rfl⟩
  have hc := hω.2 helpDose htime
  have he := (norm_le_pi_norm
    ((C.actual ω).state helpDose -
      rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0 ⟨helpDose, htime⟩)
      (.inl (i, j))).trans_lt hc
  have he' : |mindRelation ((C.actual ω).state helpDose) i j -
      rampRow 1 (9 / 10) 10000 (1 / 1000) helpActivity 0 i helpDose j| < δ := by
    simpa [rampPath, proposedPath, rampState, helpParameters, mindRelation] using he
  have ht := abs_sub_le (mindRelation ((C.actual ω).state helpDose) i j)
    (rampRow 1 (9 / 10) 10000 (1 / 1000) helpActivity 0 i helpDose j) (1 / 10)
  linarith [help_ramp_bank i j, he']

/-- A concrete source-priced complete help preparation. All bank,
trace, native-history and noise identifications are proved; only finite
parameter geometry remains as E. Acquired reads are not a hypothesis. -/
theorem native_help_preparation {e δ b : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 3)) (hG : CompletedEquationGround G)
    (hδ : 0 < δ) (hδmax : 1 / 5 + δ < 2) (hb : 0 < b)
    (hclose : sourceRampError helpHorizon helpParameters (1 / 1000) (1 / 5) δ b
      helpActivity 0 < δ) :
    0 < rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 b ∧
      rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 b ≤
        G.μ.real (nativeHelpBank
          (setting helpHorizon 3 helpParameters he G hG 0 (by intro _; norm_num)) δ) := by
  let := G.probability
  have hp := native_source_ramp_price helpHorizon helpDose_pos helpParameters he
    (by norm_num) (by norm_num) G hG helpActivity 0
    (by intro i; norm_num [helpActivity]) (by intro i; norm_num)
    (by intro i; norm_num [helpActivity]) hδ hδmax hb hclose
  refine ⟨hp.1, hp.2.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (help_corridor_bank _ δ))

end
end MindFormal.ConceptPreparation
