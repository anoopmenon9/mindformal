import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBase

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the base family's original-noise event and its reads. With every loading at most
`10⁻⁹`, one event of probability at least `1 − 1/128` locates each mind's answer content at `13/2`,
`19/2` and `23/2`; each read's squared error against `PQ` follows. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {α : Bool → ℚ} {κ : Bool → Bool} {hα : ∀ a, (baseData (α a) (κ a)).Admissible} {endq : Bool}

/-- The horizon of the base reads. -/
def baseH : ℝ≥0 := ⟨23 / 2, by norm_num⟩

theorem baseH_coe : (baseH : ℝ) = 23 / 2 := rfl

theorem time_toNNReal (t : ℝ) (ht : 0 ≤ t) : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht

/-- The base family's event: probability at least `1 − 1/128` for loadings at most `10⁻⁹`, on which
each mind's answer content is located at `13/2`, `19/2` and `23/2`. -/
theorem base_event (X : PairSetup ℱ) (heX : X.e ≤ 1 / 10 ^ 9) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 128 ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a,
      0 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 ∧
      mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a ⟨13 / 2, by norm_num⟩ ω) 2 < 1 / 100000 ∧
      (X.bit a ω = 1 ∧ X.bit (!a) ω = 1 →
        1 / 100000 ≤ mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 ∧
        mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 < 3 / 20000 ∧
        (endq = true → mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a baseH ω) 2 < 1 / 100000)) ∧
      (¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) →
        mindActivity ((famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a pairH ω) 2 < 1 / 100000) := by
  have he := X.e_pos
  obtain ⟨good, hgm, hmass, hgood⟩ := fam_noise_event (hB := hB) (hnull := hnull)
    (F := baseFam α κ hα endq) X baseH (fun _ ↦ 1 / 10 ^ 6) (fun _ ↦ by norm_num)
    (fun _ _ ↦ 6 * X.e) (fun a c z ↦ by
      have := pair_row (κ a) X.e z c
      exact this)
  refine ⟨good, hgm, ?_, fun ω hω a ↦ ?_⟩
  · have hcard : Fintype.card (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) = 42 := by
      simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
    have hprice : rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (baseH : ℝ)) ≤ 2 / 20000 := by
      have hne : (6 * X.e) ^ 2 * (baseH : ℝ) ≠ 0 := by rw [baseH_coe]; positivity
      unfold rowPrice
      rw [ite_eq_right hne]
      have hx : -(1 / 10 ^ 6 : ℝ) ^ 2 / (2 * ((6 * X.e) ^ 2 * (baseH : ℝ))) ≤ -10 := by
        rw [baseH_coe, div_le_iff₀ (by positivity)]
        have : X.e ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ he.le heX 2
        nlinarith
      have := (Real.exp_le_exp.mpr hx).trans exp_neg_ten_le
      linarith
    have hsum : ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
        rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (baseH : ℝ)) ≤ 1 / 128 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast
      linarith
    have := min_le_right 1 (∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (baseH : ℝ)))
    linarith
  · obtain ⟨h0, hR⟩ := hgood ω hω
    obtain ⟨R, hξ⟩ := hR a
    obtain ⟨R', hξ'⟩ := hR (!a)
    have hH : (19 / 2 : ℝ) ≤ (baseH : ℝ) := by rw [baseH_coe]; norm_num
    obtain ⟨h13, hboth, hnot⟩ := base_answer hH R R' h0 hξ hξ'
    have hs (t : ℝ) (ht : 0 ≤ t) (q : ℝ≥0) (hq : (q : ℝ) = t) :
        (famExperiment hB hnull (baseFam α κ hα endq) X).observed.path a q ω = R.path.state t := by
      rw [R.state t]; congr 1; ext; rw [time_toNNReal t ht, hq]
    rw [hs (19 / 2) (by norm_num) pairH pairH_coe, hs (13 / 2) (by norm_num) _ rfl,
      hs (23 / 2) (by norm_num) baseH baseH_coe]
    exact ⟨(R.path.physical (19 / 2)).1 2, h13, fun hb ↦ ⟨(hboth hb).1, (hboth hb).2.1, fun hend ↦ (hboth hb).2.2 hend (by rw [baseH_coe])⟩, hnot⟩

end
end MindFormal.A705SharedDescriptions
