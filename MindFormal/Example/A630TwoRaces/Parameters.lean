import MindFormal.Example.A630TwoRaces.Bounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def raceInputCap (switched : Bool) : ℝ := if switched then 1000 else 10

def raceInputRegion (switched : Bool) : Set (Fin 3 → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ raceInputCap switched) ∧ u 2 = 1}

theorem raceInput_region (switched : Bool) (t : ℝ≥0) :
    raceInput switched t ∈ raceInputRegion switched := by
  constructor
  · intro i
    cases switched <;> fin_cases i <;>
      norm_num [raceInput, raceInputCap] <;> split_ifs <;> norm_num
  · simp only [raceInput]
    split_ifs <;> rfl

def raceWriterBudget (f : ℝ) (switched : Bool) : ℝ :=
  ((raceInputCap switched + f) * (1 + 2 * (raceSmall : ℝ)) + 5) * (raceSmall : ℝ)

theorem raceWriterBudget_nonneg {f : ℝ} (hf : 0 < f) (switched : Bool) :
    0 ≤ raceWriterBudget f switched := by
  cases switched <;> dsimp [raceWriterBudget, raceInputCap] <;>
    norm_num [raceSmall] <;> positivity

theorem raceWriterBudget_small {f : ℝ} (hf : f ≤ 100) (switched : Bool) :
    raceWriterBudget f switched < 1 / 1000 := by
  cases switched <;> norm_num [raceWriterBudget, raceInputCap, raceSmall] <;> linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f) (hf100 : f ≤ 100)
  (bar : ℝ) (switched : Bool)

def raceEntering : Set Ω :=
  {ω | (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω = raceInitial.val}

theorem raceEntering_measurable :
    MeasurableSet (raceEntering hB hnull hn hf bar switched) :=
  (((raceExperiment hB hnull hn hf bar switched).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem raceEntering_mass : μ.real (raceEntering hB hnull hn hf bar switched) = 1 := by
  have he : raceEntering hB hnull hn hf bar switched =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [(racePrepared hn hf bar switched).initial hB hnull] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

/-- The full centered box is proved on the deterministic world's entire
finite horizon. In particular it holds through the actual first action;
there is no restriction on a counterfactual post-action history. -/
def raceParameters (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    Prefix.Parameters (raceExperiment hB hnull hn hf bar switched) () H where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := (racePrepared hn hf bar switched).floor hB hnull
  center := raceInitial.val
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := raceWriterBudget f switched
  Fv _ _ _ := 38 * (raceSmall : ℝ)
  FW_nonneg _ _ := raceWriterBudget_nonneg hf switched
  Fv_nonneg _ _ _ := by norm_num [raceSmall]
  allowance _ := 1 / 1000000
  allowance_nonneg _ := by norm_num
  stream := raceEntering hB hnull hn hf bar switched
  measurable := raceEntering_measurable hB hnull hn hf bar switched
  failure := 0
  mass := by rw [raceEntering_mass]; norm_num
  inputs := raceInputRegion switched
  input ω _ t _ _ := raceInput_region switched t
  trace_start := by
    intro ω hω i l
    rw [show (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω =
      raceInitial.val from hω]
    norm_num [raceInitial, mindTrace]
  relation := by
    intro s hs u q _ hu hq i j
    rw [raceExperiment_member]
    have he (k) : |raceDrive raceSmall f (u k) (q k) (mindValue s k)| ≤
        (raceInputCap switched + f) * (1 + 2 * (raceSmall : ℝ)) := by
      have h := raceDrive_bounds (e := (raceSmall : ℝ))
        (by norm_num [raceSmall]) hf.le (hu.1 k).1 (hq k)
        (mindValue s k)
      rw [abs_of_nonneg h.1]
      exact h.2.trans (mul_le_mul_of_nonneg_right
        (add_le_add (hu.1 k).2 le_rfl) (by norm_num [raceSmall]))
    exact (race_relation_bound noise f bar (K := 0) le_rfl
      (by cases switched <;> dsimp [raceInputCap] <;> norm_num [raceSmall] <;> positivity)
      (fun _ _ ↦ by simp [mindRelation, raceInitial]) hs u q he i j).trans_eq
        (by unfold raceWriterBudget; ring)
  value := by
    intro s hs u q _ hu _ i b t
    exact race_value_bound noise f bar race_initial_value hs u q
      (by rw [hu.2]; norm_num) i b t
  activity_close := by
    intro ω hω i
    rw [show (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω =
      raceInitial.val from hω]
    rw [raceExperiment_member]
    norm_num [raceInitial, mindActivity, raceMind, A595Carried.Source.withGain,
      withRaceDrive, RationalMind.toInstance, raceData]
  relation_close := by
    intro ω hω i j
    rw [show (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω =
      raceInitial.val from hω]
    simp only [sub_self, abs_zero, zero_add]
    have hs := raceWriterBudget_small hf100 switched
    have hm := mul_le_mul_of_nonneg_right hH (raceWriterBudget_nonneg hf switched)
    nlinarith
  value_close := by
    intro ω hω i b t
    rw [show (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω =
      raceInitial.val from hω]
    simp only [sub_self, abs_zero, zero_add]
    norm_num [raceSmall] at ⊢
    linarith

def raceNoise (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    Prefix.Noise (raceParameters hB hnull hn hf hf100 bar switched H hH) where
  cap _ := noise ^ 2
  cap_nonneg _ := sq_nonneg _
  bounded := by
    intro ω _ c
    exact (raceExperiment_bracket hB hnull hn hf bar switched H _ ω c).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg noise]))

theorem raceNoise_failure (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    (raceNoise hB hnull hn hf hf100 bar switched H hH).failure =
      min 1 (36 * Real.exp (-(1 / 1000000 : ℝ) ^ 2 / (2 * noise ^ 2))) := by
  change min 1 (0 + ∑ _k : A595Finite.Innovation 3 2 Unit,
    rowPrice (1 / 1000000) (noise ^ 2)) = _
  simp only [Finset.sum_const, Finset.card_univ, zero_add, rowPrice,
    ne_of_gt (sq_pos_of_pos hn), ite_false]
  norm_num [A595Finite.Innovation, nsmul_eq_mul]
  congr 1
  ring

theorem race_event (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (36 * Real.exp (-(1 / 1000000 : ℝ) ^ 2 / (2 * noise ^ 2))) ≤
        μ.real good ∧ ∀ ω ∈ good,
          Nonempty (CertifiedPath (raceParameters hB hnull hn hf hf100 bar switched H hH) ω) := by
  obtain ⟨good, hm, hs, hp, hg⟩ :=
    (raceNoise hB hnull hn hf hf100 bar switched H hH).event
  refine ⟨good, hm, ?_, ?_⟩
  · simpa only [raceNoise_failure] using hp
  · intro ω hω
    obtain ⟨R, _, hb, hn'⟩ := hg ω hω
    exact ⟨⟨R, hs hω, hb, hn'⟩⟩

end
end MindFormal.A630TwoRaces
