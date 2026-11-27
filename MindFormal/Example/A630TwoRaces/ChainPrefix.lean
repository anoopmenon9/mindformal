import MindFormal.Example.A630TwoRaces.ChainBounds
import MindFormal.Run.A630TwoRaces.BoxMotion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  (a : ℚ) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100000000)
  {noise : ℝ} (hn : 0 < noise)

abbrev chainExperiment := (chainPrepared a ha hn).experiment hB hnull

def chainEntering : Set Ω :=
  {ω | (chainExperiment hB hnull a ha hn).observed.path () 0 ω = chainInitial.val}

theorem chainEntering_measurable : MeasurableSet (chainEntering hB hnull a ha hn) :=
  (((chainExperiment hB hnull a ha hn).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem chainEntering_mass : μ.real (chainEntering hB hnull a ha hn) = 1 := by
  have he : chainEntering hB hnull a ha hn =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [(chainPrepared a ha hn).initial hB hnull] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real,measure_congr he,measure_univ,ENNReal.toReal_one]

def chainPrefix : Prefix.Parameters (chainExperiment hB hnull a ha hn) () (1 / 100) where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := (chainPrepared a ha hn).floor hB hnull
  center := chainInitial.val
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := 76 / 5 * (a : ℝ)
  Fv _ _ _ := 6 * (a : ℝ)
  FW_nonneg _ _ := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  Fv_nonneg _ _ _ := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  allowance _ := 1 / 1000000
  allowance_nonneg _ := by norm_num
  stream := chainEntering hB hnull a ha hn
  measurable := chainEntering_measurable hB hnull a ha hn
  failure := 0
  mass := by rw [chainEntering_mass]; norm_num
  inputs := {u | (∀ i, 0 ≤ u i ∧ u i ≤ 2 / 5) ∧ u 2 = 0}
  input := by
    intro ω _ t _ _
    change (∀ i, 0 ≤ chainInput t i ∧ chainInput t i ≤ 2 / 5) ∧ chainInput t 2 = 0
    constructor
    · intro i; fin_cases i <;> norm_num [chainInput]
    · rfl
  trace_start := by
    intro ω hω i l
    rw [show (chainExperiment hB hnull a ha hn).observed.path () 0 ω =
      chainInitial.val from hω]
    norm_num [chainInitial,mindTrace]
  relation := by
    intro s hs u q _ hu hq i j
    exact chain_relation_bound a ha noise hs u q hu.1 hq i j
  value := by
    intro s hs u q _ hu _ i b t
    exact chain_value_bound a ha noise hs u q hu.2 i b t
  activity_close := by
    intro ω hω i
    rw [show (chainExperiment hB hnull a ha hn).observed.path () 0 ω =
      chainInitial.val from hω]
    change max 0 (1 - (chainMind a ha noise).activity.g) + 2 * (1 / 1000000 : ℝ) < 1
    rw [(chain_activity a ha noise).2.2]
    norm_num
  relation_close := by
    intro ω hω i j
    rw [show (chainExperiment hB hnull a ha hn).observed.path () 0 ω =
      chainInitial.val from hω]
    change |mindRelation chainInitial.val i j - mindRelation chainInitial.val i j| +
      (1 / 100 : ℝ) * (76 / 5 * (a : ℝ)) + 1 / 1000000 < 1
    rw [sub_self,abs_zero,zero_add]
    linarith
  value_close := by
    intro ω hω i b t
    rw [show (chainExperiment hB hnull a ha hn).observed.path () 0 ω =
      chainInitial.val from hω]
    change |mindValue chainInitial.val i b t - mindValue chainInitial.val i b t| +
      (1 / 100 : ℝ) * (6 * (a : ℝ)) + 1 / 1000000 < 1
    rw [sub_self,abs_zero,zero_add]
    linarith

def chainNoise : Prefix.Noise (chainPrefix hB hnull a ha haSmall hn) where
  cap _ := noise ^ 2 / 100
  cap_nonneg _ := by positivity
  bounded := by
    intro ω _ c
    refine (bracket_before (chainExperiment hB hnull a ha hn) () (1 / 100) _ ω c
      noise ?_).trans ?_
    · intro t _ _
      have he := chain_amplitude a ha noise
        ((chainExperiment hB hnull a ha hn).observed.path () t ω,
          (chainExperiment hB hnull a ha hn).observed.input t ω (),
          (chainExperiment hB hnull a ha hn).observed.rawMode t ω ())
      rw [show (chainExperiment hB hnull a ha hn).observed.member () =
        chainMind a ha noise from rfl,he]
      change ∑' j, ‖PageFamily.matrix noise c j‖ₑ ^ 2 ≤ ENNReal.ofReal (noise ^ 2)
      simpa only [raceMind_amplitude] using
        raceMind_row noise 100 (9 / 10) (0,0,0) c
    · apply ENNReal.ofReal_le_ofReal
      norm_num
      ring_nf
      exact le_rfl

end
end MindFormal.A630TwoRaces
