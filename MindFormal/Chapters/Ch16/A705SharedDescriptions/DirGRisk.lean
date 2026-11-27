import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNRisk
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirRiskTools

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: a gain-family pair's risks. On one original-noise event of probability at least
`1 − 1/128`, each mind's links at `11/2` and its answer content at `19/2` lie in its chain's bands;
the read at bar `α` is then right whenever both pattern bands straddle `α` correctly, and wrong
on a quarter of the bits whenever its own-bit band or its both-bits band lies on the wrong side. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- The number of a mind's links at least `θ`. -/
def linkCount (θ : ℝ) (s : MindState (Fin 3) 2 Unit Unit) : ℕ :=
  (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ θ ≤ mindRelation s p.1 p.2)).card

/-- The quarter time of the query. -/
def tq : ℝ≥0 := ⟨11 / 2, by norm_num⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {lam tau α : ℚ} {hadm : ∀ a, (dirData (gParams lam tau α) a).Admissible} {C : GChain}

/-- A gain-family pair's event at loadings at most `10⁻⁹`: both realizations from the prepared
start, every innovation within `10⁻⁶` through `19/2`. -/
theorem g_event (X : PairSetup ℱ) (heX : X.e ≤ 1 / 10 ^ 9) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 128 ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a, (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a 0 ω = pairStart) ∧
      ∀ a, ∃ R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω,
        ∀ t ∈ Icc (0 : ℝ) pairH, ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6 := by
  have he := X.e_pos
  obtain ⟨good, hgm, hmass, hgood⟩ := fam_noise_event (hB := hB) (hnull := hnull)
    (F := gFam lam tau α hadm) X pairH (fun _ ↦ 1 / 10 ^ 6) (fun _ ↦ by norm_num)
    (fun _ _ ↦ 6 * X.e) (fun a c z ↦ dir_row_one (gParams lam tau α) rfl a (hadm a) X.e z c)
  refine ⟨good, hgm, ?_, hgood⟩
  have hcard : Fintype.card (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) = 42 := by
    simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
  have hprice : rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 2 / 20000 := by
    apply rowPrice_le_small (by rw [pairH_coe]; positivity)
    rw [pairH_coe]
    have : X.e ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ he.le heX 2
    nlinarith
  have hsum : ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 1 / 128 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    linarith
  have := min_le_right 1 (∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
    rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)))
  linarith

theorem g_read_eq (X : PairSetup ℱ) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω) :
    famRead hB hnull (gFam lam tau α hadm) X pairH a ω =
      if (α : ℝ) ≤ mindActivity (R.path.state (19 / 2)) 2 then 1 else 0 := by
  have hs : (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a pairH ω = R.path.state (19 / 2) := by
    rw [R.state (19 / 2)]; congr 1; ext; rw [time_toNNReal _ (by norm_num), pairH_coe]
  unfold famRead
  rw [hs]
  rfl

/-- A gain-family pair's read risks for mind `a` and its links at `11/2`. -/
theorem g_risks (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9)
    (hok : GChainOK C) (hK : GMatch (gParams lam tau α) C.K) (hpv : C.K.pv = 1 / 10 ^ 6) (a : Bool) :
    (C.S3o.mh 2 + 2 * PairPhase.pw < α ∧ C.S3f.mh 2 + 2 * PairPhase.pw < α ∧
        α ≤ C.S3b.ml 2 - 2 * PairPhase.pw →
      pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam lam tau α hadm) X pairH a) ≤ 1 / 128) ∧
    (α ≤ C.S3o.ml 2 - 2 * PairPhase.pw →
      1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam lam tau α hadm) X pairH a)) ∧
    (C.S3b.mh 2 + 2 * PairPhase.pw < α →
      1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω) (famRead hB hnull (gFam lam tau α hadm) X pairH a)) ∧
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / 128 ≤ μ.real G ∧ ∀ ω ∈ G, ∀ i j,
      ((C.Sq.wl i j : ℚ) : ℝ) - 1 / 10 ^ 6 ≤ mindRelation ((famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a tq ω) i j ∧
      mindRelation ((famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a tq ω) i j ≤ (C.Sq.wh i j : ℝ) + 1 / 10 ^ 6 := by
  obtain ⟨good, hgm, hmass, hgood⟩ := g_event (hB := hB) (hnull := hnull) (hadm := hadm) X heX
  have hH : (19 / 2 : ℝ) ≤ (pairH : ℝ) := by rw [pairH_coe]
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  have hRm := famRead_measurable (hB := hB) (hnull := hnull) (gFam lam tau α hadm) X pairH a
  have hR01 := famRead_01 (hB := hB) (hnull := hnull) (gFam lam tau α hadm) X pairH a
  obtain ⟨m1, m0, m10, m01⟩ := fair_masses hX
  -- the answer on the event
  have hans : ∀ ω ∈ good, ∃ R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω,
      (∀ i j, ((C.Sq.wl i j : ℚ) : ℝ) - 1 / 10 ^ 6 ≤ mindRelation (R.path.state (11 / 2)) i j ∧
        mindRelation (R.path.state (11 / 2)) i j ≤ (C.Sq.wh i j : ℝ) + 1 / 10 ^ 6) ∧
      (X.bit a ω = 1 → X.bit (!a) ω = 1 → BandsAt R.path C.S3b (19 / 2)) ∧
      (X.bit a ω = 1 → X.bit (!a) ω = 0 → BandsAt R.path C.S3o (19 / 2)) ∧
      (X.bit a ω = 0 → BandsAt R.path C.S3f (19 / 2)) ∧
      ∀ i, |R.path.driver (19 / 2 : ℝ).toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6 ∧
        ∀ t ∈ Icc (0 : ℝ) pairH, |R.path.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6 := by
    intro ω hω
    obtain ⟨h0, hR⟩ := hgood ω hω
    obtain ⟨R, hξ⟩ := hR a
    obtain ⟨R', hξ'⟩ := hR (!a)
    obtain ⟨g1, g2, g3, g4⟩ := g_answer hok hK hpv hH R R' h0 hξ hξ'
    exact ⟨R, g1, g2, g3, g4, fun i ↦ ⟨hξ _ ⟨by norm_num, hH⟩ _, fun t ht ↦ hξ t ht _⟩⟩
  have hx (ω : Ω) (R : SharpRealization (famExperiment hB hnull (gFam lam tau α hadm) X) a ω)
      (hξ : ∀ t ∈ Icc (0 : ℝ) pairH, |R.path.driver t.toNNReal (.inr (.inl 2))| ≤ 1 / 10 ^ 6)
      (S : PairBands) (hb : BandsAt R.path S (19 / 2)) :
      (S.ml 2 : ℝ) - 2 * (1 / 10 ^ 6) ≤ mindActivity (R.path.state (19 / 2)) 2 ∧
        mindActivity (R.path.state (19 / 2)) 2 ≤ (S.mh 2 : ℝ) + 2 * (1 / 10 ^ 6) := by
    have hn := abs_le.mp (R.path.activity_near_targetConv 2 (t1 := pairH) (ϖ := 1 / 10 ^ 6)
      (fun s hs ↦ hξ s hs) (19 / 2) ⟨by norm_num, hH⟩)
    constructor <;> linarith [(hb.1 2).1, (hb.1 2).2, hn.1, hn.2]
  have hpq (ω : Ω) : X.P ω * X.Q ω = X.bit a ω * X.bit (!a) ω := by
    cases a <;> simp [PairSetup.bit, mul_comm]
  refine ⟨fun ⟨ho, hf, hbt⟩ ↦ ?_, fun hown ↦ ?_, fun hboth ↦ ?_, ?_⟩
  · have ho' := ratR_lt ho; have hf' := ratR_lt hf; have hbt' := ratR_le hbt
    push_cast [pw_cast] at ho' hf' hbt'
    apply risk_le_of_event hRm hPQm hR01 hX.PQ01 hgm hmass
    intro ω hω
    obtain ⟨R, -, hb11, hb10, hb0, hξ⟩ := hans ω hω
    have hξ2 := (hξ 2).2
    rw [g_read_eq X R]
    rcases X.bit_binary a ω with ha | ha
    · have hz : X.P ω * X.Q ω = 0 := by rw [hpq, ha, zero_mul]
      rw [hz, ite_eq_right (not_le.mpr (by linarith [(hx ω R hξ2 _ (hb0 ha)).2]))]
    · rcases X.bit_binary (!a) ω with hb | hb
      · have hz : X.P ω * X.Q ω = 0 := by rw [hpq, hb, mul_zero]
        rw [hz, ite_eq_right (not_le.mpr (by linarith [(hx ω R hξ2 _ (hb10 ha hb)).2]))]
      · rw [show X.P ω * X.Q ω = 1 by rw [hpq, ha, hb]; norm_num, ite_eq_left (by linarith [(hx ω R hξ2 _ (hb11 ha hb)).1])]
  · have hown' := ratR_le hown
    push_cast [pw_cast] at hown'
    let S : Set Ω := {ω | X.bit a ω = 1 ∧ X.bit (!a) ω = 0}
    have hbm (b : Bool) : Measurable (X.bit b) := (X.bit_known b).mono (ℱ.le _) le_rfl
    have hSm : MeasurableSet S :=
      ((hbm a) (measurableSet_singleton 1)).inter ((hbm (!a)) (measurableSet_singleton 0))
    have hS : μ.real S = 1 / 4 := by
      cases a
      · exact m10
      · have : S = {ω | X.P ω = 0 ∧ X.Q ω = 1} := by
          ext ω; simp only [S, PairSetup.bit, mem_ofPred_eq, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
          exact and_comm
        rw [this]; exact m01
    have := risk_ge_of_event hRm hPQm hR01 hX.PQ01 hgm hSm hmass (S := S) (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨R, -, -, hb10, -, hξ⟩ := hans ω hω
      have hpat : X.bit a ω = 1 ∧ X.bit (!a) ω = 0 := hs
      have hz : X.P ω * X.Q ω = 0 := by rw [hpq, hpat.2, mul_zero]
      rw [g_read_eq X R, hz, ite_eq_left (by linarith [(hx ω R (hξ 2).2 _ (hb10 hpat.1 hpat.2)).1])]
      norm_num)
    linarith
  · have hboth' := ratR_lt hboth
    push_cast [pw_cast] at hboth'
    have hSm : MeasurableSet {ω | X.P ω * X.Q ω = 1} := hPQm (measurableSet_singleton 1)
    have := risk_ge_of_event hRm hPQm hR01 hX.PQ01 hgm hSm hmass (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨R, -, hb11, -, -, hξ⟩ := hans ω hω
      have hpat := bits_one a (show X.P ω * X.Q ω = 1 from hs)
      rw [g_read_eq X R, show X.P ω * X.Q ω = 1 from hs,
        ite_eq_right (not_le.mpr (by linarith [(hx ω R (hξ 2).2 _ (hb11 hpat.1 hpat.2)).2]))]
      norm_num)
    linarith
  · refine ⟨good, hgm, hmass, fun ω hω ↦ ?_⟩
    obtain ⟨R, hl, -⟩ := hans ω hω
    have hs : (famExperiment hB hnull (gFam lam tau α hadm) X).observed.path a tq ω = R.path.state (11 / 2) := by
      rw [R.state (11 / 2)]; congr 1; ext; rw [time_toNNReal _ (by norm_num)]; rfl
    intro i j
    rw [hs]
    exact hl i j

end
end MindFormal.A705SharedDescriptions
