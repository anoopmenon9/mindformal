import MindFormal.Tools.CompanionObservation.Preparation
import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Run.ChapterBundles

set_option linter.style.header false

namespace MindFormal.CompanionObservation.Preparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

local instance : MeasurableSpace (Option (ℝ × Fin 1)) :=
  MeasurableSpace.comap (fun x : Option (ℝ × Fin 1) ↦
    match x with | none => ((0, Sum.inr ()) : ActionSlot (Fin 1))
                 | some p => (p.1, Sum.inl p.2)) inferInstance

abbrev Coord := PageReductions.Flat.Coord 1

/-- A full admitted one-content instance. Only the action bar varies. -/
def parameters (bar : ℝ) : PageReductions.Flat.Parameters 1 where
  activity := oneContentDriftData.activity
  β := 1 / 2
  focus := 1
  residue := 0
  gain := 1
  rate := 1
  saturated := false
  κ := 0
  awareness := 1
  attention := 1
  action := bar
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ 1
  source := id
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ _ ↦ by simp

def mind (bar : ℝ) := PageReductions.Flat.mind (parameters bar)

theorem admission (bar : ℝ) : InstanceAdmission (mind bar) :=
  PageReductions.Flat.admission _

def initial (high : Bool) : PhysicalState 1 1 Unit Unit :=
  ⟨Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ if high then 2 else 0)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))), by
    constructor
    · intro i
      change 0 ≤ if high then (2 : ℝ) else 0
      split <;> norm_num
    · intro i l
      exact le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def world (bar : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind bar) G where
  world := fun _ _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨0, le_rfl, fun _ _ ↦ by simp [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ le_rfl
  off_sensed := fun _ _ _ _ _ _ _ ↦ rfl

/-- Each branch is the native admitted I--V experiment, with the original
positive Brownian rows, both clocks, and the same causal zero-input world. -/
def experiment (bar : ℝ) (high : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 1 1 Unit Unit Coord where
  mind := mind bar
  admission := admission bar
  constant := PageReductions.Flat.constantNoise _
  ground := G
  completed := hG
  world := world bar G
  start := ⟨fun _ ↦ initial high, measurable_const⟩

def run (bar : ℝ) (high : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : PhysicalGlobalData 1 1 Unit Unit :=
  (admittedConstantData (mind bar) (admission bar)
    (PageReductions.Flat.constantNoise _) G hG (world bar G)
    ⟨fun _ ↦ initial high, measurable_const⟩).toPhysicalNoiseData.globalData ω

theorem complete (bar : ℝ) (high : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (admittedConstantData (mind bar) (admission bar)
      (PageReductions.Flat.constantNoise _) G hG (world bar G)
      ⟨fun _ ↦ initial high, measurable_const⟩).toPhysicalBrownianData.EvaluatedCompleteRun :=
  admitted_complete_run _ _ _ _ _ _ _

theorem initial_guard (bar : ℝ) (high : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 1) :
    (run bar high G hG ω).reads.guards false ((run bar high G hG ω).realPath 0) i =
      (if high then 2 else 0) - bar := by
  have he : (run bar high G hG ω).realPath 0 = initial high := by
    apply Subtype.ext
    exact physicalGlobal_state_zero _
  rw [he]
  change (mind bar).reads.guards false (initial high) i = _
  simp [mind, PageReductions.Flat.mind, parameters, PhysicalNativeReads.guards,
    physicalReadState, initial, mindActivity]

def verdict (bar : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (p : Bool × Ω) : Option (ℝ × Fin 1) :=
  (((run bar p.1 G hG p.2).native 0 false).search 0).event

theorem verdict_of_clear (bar : ℝ) (high : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (clears : bar ≤ if high then 2 else 0) :
    verdict bar G hG (high, ω) = some (0, 0) := by
  let S := (run bar high G hG ω).native 0 false
  apply (native_event_iff (S.search 0) 0).mpr
  refine ⟨by rw [S.initial_release], le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [initial_guard]
    exact sub_nonneg.mpr clears
  · intro s hs hlt
    rw [S.initial_release] at hs
    exact False.elim ((not_lt_of_ge hs) hlt)
  · intro j _
    have he : j = 0 := Subsingleton.elim _ _
    subst j
    exact le_rfl
  · intro j _ _
    exact Fin.zero_le j

theorem verdict_of_below (bar : ℝ) (high : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (below : (if high then 2 else 0) < bar) :
    verdict bar G hG (high, ω) = none := by
  let S := (run bar high G hG ω).native 0 false
  apply (native_none_iff (S.search 0)).mpr
  intro t ht i
  rw [S.initial_release] at ht
  have he : t = 0 := le_antisymm ht.2 ht.1
  subst t
  rw [initial_guard]
  exact sub_neg.mpr below

theorem verdict_one (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (p : Bool × Ω) : verdict 1 G hG p = if p.1 then some (0, 0) else none := by
  rcases p with ⟨high, ω⟩
  cases high
  · exact verdict_of_below 1 false G hG ω (by norm_num)
  · exact verdict_of_clear 1 true G hG ω (by norm_num)

/-- The preparation coin is chosen before search, independently of all
original innovations; conditional on it the entire admitted experiment above
is run. In particular its V event, rather than a synthetic success bit, is read. -/
theorem rare_native_verdict (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure ((preparationCoin ε).prod G.μ) ∧
    Measurable (verdict 1 G hG) ∧
    ((preparationCoin ε).prod G.μ).real {p | verdict 1 G hG p = some (0, 0)} = ε ∧
    (∀ p : Bool × Ω, mindActivity ((run 1 p.1 G hG p.2).realPath 0).val 0 =
      if p.1 then 2 else 0) := by
  have := G.probability
  have := preparationCoin_probability hε
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · have he : verdict 1 G hG = (fun p : Bool × Ω ↦ if p.1 then some (0, 0) else none) :=
      funext (verdict_one G hG)
    rw [he]
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      measurable_const measurable_const
  · have he : {p | verdict 1 G hG p = some (0, 0)} = {p : Bool × Ω | p.1 = true} := by
      ext p
      change verdict 1 G hG p = some (0, 0) ↔ p.1 = true
      rw [verdict_one]
      cases p.1 <;> simp
    rw [he]
    exact preparationCoin_high_product G.μ hε.1
  · intro p
    have he : (run 1 p.1 G hG p.2).realPath 0 = initial p.1 := by
      apply Subtype.ext
      exact physicalGlobal_state_zero _
    rw [he]
    rfl

theorem passive_and_prepared (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∀ ω, verdict 1 G hG (false, ω) = verdict 3 G hG (false, ω)) ∧
    (∀ ω, verdict 1 G hG (true, ω) = some (0, 0) ∧
      verdict 3 G hG (true, ω) = none) := by
  constructor
  · intro ω
    rw [verdict_of_below 1 false G hG ω (by norm_num),
      verdict_of_below 3 false G hG ω (by norm_num)]
  · intro ω
    exact ⟨verdict_of_clear 1 true G hG ω (by norm_num),
      verdict_of_below 3 true G hG ω (by norm_num)⟩

def reading (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (p : Bool × Ω) : ℝ :=
  (run 1 p.1 G hG p.2).reads.output
    (physicalReadState (0 : Fin 1) ((run 1 p.1 G hG p.2).realPath 0))

theorem reading_eq (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (p : Bool × Ω) : reading G hG p = if p.1 then 2 else 0 := by
  have he : (run 1 p.1 G hG p.2).realPath 0 = initial p.1 := by
    apply Subtype.ext
    exact physicalGlobal_state_zero _
  unfold reading
  rw [he]
  rfl

theorem reading_high_probability (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {ε : ℝ} (hε : 0 ≤ ε) :
    ((preparationCoin ε).prod G.μ).real {p | reading G hG p = 2} = ε := by
  have := G.probability
  have he : {p | reading G hG p = 2} = {p : Bool × Ω | p.1 = true} := by
    ext p
    change reading G hG p = 2 ↔ p.1 = true
    rw [reading_eq]
    cases p.1 <;> norm_num
  rw [he]
  exact preparationCoin_high_product G.μ hε

/-- The declared start distribution is exactly the pushforward of the
preparation coin, before either native clock searches. -/
theorem initial_law (G : EquationGround Ω Coord) (ε : ℝ) :
    ((preparationCoin ε).prod G.μ).map (fun p : Bool × Ω ↦ initial p.1) =
      (preparationCoin ε).map initial := by
  have := G.probability
  rw [show (fun p : Bool × Ω ↦ initial p.1) = initial ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_of_countable initial) measurable_fst,
    Measure.map_fst_prod]
  simp

/-- Random preparation is independent of every original Brownian source
path, not just a single terminal noise coordinate. -/
theorem initial_sources_independent (G : EquationGround Ω Coord)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    IndepFun (fun p : Bool × Ω ↦ p.1)
      (fun p : Bool × Ω ↦ fun j t ↦ G.brownian j t p.2)
      ((preparationCoin ε).prod G.μ) := by
  have := G.probability
  have := preparationCoin_probability hε
  have hm : Measurable (fun ω : Ω ↦ fun j t ↦ G.brownian j t ω) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro t
    exact (G.adapted j t).measurable.mono (G.filtration.le t) le_rfl
  exact indepFun_prod (μ := preparationCoin ε) (ν := G.μ)
    (X := fun b : Bool ↦ b) (Y := fun ω : Ω ↦ fun j t ↦ G.brownian j t ω)
    measurable_id hm

end
end MindFormal.CompanionObservation.Preparation
