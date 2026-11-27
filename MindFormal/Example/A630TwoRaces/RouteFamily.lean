import MindFormal.Example.A630TwoRaces.Probability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def raceRouteMind (noise : ℝ) : EquationInstance 3 2 Unit Unit RaceCoord :=
  let I := raceMind noise 100 (9 / 10)
  {I with reads := {I.reads with awarenessBar := 0, actionBar := 1 / 200}}

theorem raceRoute_admitted {noise : ℝ} (hn : 0 < noise) :
    InstanceAdmission (raceRouteMind noise) := by
  exact {raceMind_admitted (bar := (9 / 10 : ℝ)) hn (by norm_num : (0 : ℝ) < 100) with
    awareness_nonnegative := by norm_num [raceRouteMind]}

def raceRouteInitial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i = 1 ∧ j = 0 then 12 else 0
    | _ => raceInitial.val c,
    by constructor <;> intros <;> simp [mindActivity,mindTrace,raceInitial]⟩

theorem raceRoute_initial_value (i : Fin 3) (b : Fin 2) (t : Unit) :
    |mindValue raceRouteInitial.val i b t| ≤ 2 := race_initial_value i b t

theorem raceRoute_initial_relation (i j : Fin 3) :
    |mindRelation raceRouteInitial.val i j| ≤ 12 := by
  fin_cases i <;> fin_cases j <;> norm_num [raceRouteInitial,mindRelation]

def raceRouteInput (_ : ℝ≥0) : Fin 3 → ℝ := ![4 / 5,0,1]

def raceRoutePrepared {noise : ℝ} (hn : 0 < noise) : Prepared (raceRouteMind noise) where
  admission := raceRoute_admitted hn
  noise := ⟨PageFamily.matrix noise, fun z ↦ raceMind_amplitude noise 100 (9 / 10) z⟩
  start := raceRouteInitial
  input := raceRouteInput
  measurable := measurable_const
  bound := 1
  bounded := by
    intro t
    norm_num only [Nat.cast_one,NNReal.coe_one]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> norm_num [raceRouteInput]
  nonnegative := by intro t i; fin_cases i <;> norm_num [raceRouteInput]
  off_sensed := by intro t i hi; exact False.elim (hi (Finset.mem_univ i))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise)

abbrev raceRouteExperiment := (raceRoutePrepared hn).experiment hB hnull

def raceRouteEntering : Set Ω :=
  {ω | (raceRouteExperiment hB hnull hn).observed.path () 0 ω = raceRouteInitial.val}

theorem raceRouteEntering_measurable : MeasurableSet (raceRouteEntering hB hnull hn) :=
  (((raceRouteExperiment hB hnull hn).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem raceRouteEntering_mass : μ.real (raceRouteEntering hB hnull hn) = 1 := by
  have he : raceRouteEntering hB hnull hn =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [(raceRoutePrepared hn).initial hB hnull] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real,measure_congr he,measure_univ,ENNReal.toReal_one]

def raceRouteParameters : Prefix.Parameters (raceRouteExperiment hB hnull hn) () (1 / 100) where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := (raceRoutePrepared hn).floor hB hnull
  center := raceRouteInitial.val
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := 383 * (raceSmall : ℝ)
  Fv _ _ _ := 38 * (raceSmall : ℝ)
  FW_nonneg _ _ := by norm_num [raceSmall]
  Fv_nonneg _ _ _ := by norm_num [raceSmall]
  allowance _ := 1 / 1000000
  allowance_nonneg _ := by norm_num
  stream := raceRouteEntering hB hnull hn
  measurable := raceRouteEntering_measurable hB hnull hn
  failure := 0
  mass := by rw [raceRouteEntering_mass]; norm_num
  inputs := {u | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ u 2 = 1}
  input := by
    intro ω _ t _ _
    change (∀ i, 0 ≤ raceRouteInput t i ∧ raceRouteInput t i ≤ 1) ∧ raceRouteInput t 2 = 1
    constructor
    · intro i; fin_cases i <;> norm_num [raceRouteInput]
    · rfl
  trace_start := by
    intro ω hω i l
    rw [show (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
      raceRouteInitial.val from hω]
    norm_num [raceRouteInitial,raceInitial,mindTrace]
  relation := by
    intro s hs u q _ hu hq i j
    have he (k) : |raceDrive raceSmall 100 (u k) (q k) (mindValue s k)| ≤ 102 := by
      have hh := raceDrive_bounds (e := (raceSmall : ℝ)) (by norm_num [raceSmall])
        (by norm_num : (0 : ℝ) ≤ 100) (hu.1 k).1 (hq k) (mindValue s k)
      rw [abs_of_nonneg hh.1]
      have hm := mul_le_mul_of_nonneg_right (add_le_add (hu.1 k).2
        (le_refl (100 : ℝ))) (by norm_num [raceSmall] : 0 ≤ 1 + 2 * (raceSmall : ℝ))
      have hb := hh.2.trans hm
      exact hb.trans (by norm_num [raceSmall])
    exact (race_relation_bound noise 100 (9 / 10) (K := 12) (by norm_num) (by norm_num)
      raceRoute_initial_relation hs u q he i j).trans (by norm_num [raceSmall])
  value := by
    intro s hs u q _ hu _ i b t
    exact race_value_bound noise 100 (9 / 10) raceRoute_initial_value hs u q
      (by rw [hu.2]; norm_num) i b t
  activity_close := by
    intro ω hω i
    rw [show (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
      raceRouteInitial.val from hω]
    rw [show (raceRouteExperiment hB hnull hn).observed.member () =
      raceRouteMind noise from rfl]
    norm_num [raceRouteMind,raceMind,A595Carried.Source.withGain,withRaceDrive,
      RationalMind.toInstance,raceData,raceRouteInitial,raceInitial,mindActivity]
  relation_close := by
    intro ω hω i j
    rw [show (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
      raceRouteInitial.val from hω]
    norm_num [raceSmall]
  value_close := by
    intro ω hω i b t
    rw [show (raceRouteExperiment hB hnull hn).observed.path () 0 ω =
      raceRouteInitial.val from hω]
    norm_num [raceSmall]

def raceRouteNoise : Prefix.Noise (raceRouteParameters hB hnull hn) where
  cap _ := noise ^ 2
  cap_nonneg _ := sq_nonneg _
  bounded := by
    intro ω _ c
    apply (bracket_before (raceRouteExperiment hB hnull hn) () (1 / 100) _ ω c
      noise (fun t _ _ ↦ raceMind_row noise 100 (9 / 10)
        ((raceRouteExperiment hB hnull hn).observed.path () t ω,
          (raceRouteExperiment hB hnull hn).observed.input t ω (),
          (raceRouteExperiment hB hnull hn).observed.rawMode t ω ()) c)).trans
    apply ENNReal.ofReal_le_ofReal
    norm_num
    nlinarith [sq_nonneg noise]

end
end MindFormal.A630TwoRaces
