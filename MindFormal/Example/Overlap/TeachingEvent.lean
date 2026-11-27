import MindFormal.Example.Overlap.Teaching
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Acquisition from the source's blank state on a measurable high-mass
event of the actual own-noise experiment. A later test is a calendar tail,
so the same III values, all native records and original drivers continue. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

theorem calendar_prefix (pre post : List Stage) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (elapsed pre)) :
    calendarInput (pre++post) t = calendarInput pre t := by
  induction pre generalizing t with
  | nil => simp only [elapsed,List.map_nil,List.sum_nil] at ht; linarith [ht.1,ht.2]
  | cons r pre ih =>
    simp only [List.cons_append,calendarInput]
    split_ifs with h
    · rfl
    · apply ih
      have he : elapsed (r::pre) = r.duration+elapsed pre := by simp [elapsed]
      rw [he] at ht
      constructor <;> linarith [ht.1,ht.2]

def completeProgram (B : Bank) (tail : List Stage) : List Stage := training B++tail

theorem complete_program_nonnegative (B : Bank) (tail : List Stage)
    (htail : ∀ s ∈ tail, ∀ i, 0 ≤ s.input i) :
    ∀ s ∈ completeProgram B tail, ∀ i, 0 ≤ s.input i := by
  intro s hs i
  rcases List.mem_append.mp hs with h | h
  · exact (training_stage_positive B s h).2 i
  · exact htail s h i

structure Taught (B : Bank) (X : PhysicalGlobalData 18 1 Unit Unit) : Prop where
  blank_start : X.state 0 = 0
  training_row_cap : ∀ t ∈ Icc 0 (trainEnd B), ∀ i j, |mindRelation (X.state t) i j| < K
  bank_error : ∀ l, |mindRelation (X.state (trainEnd B)) (receiver l) (sender l)-B.weight l| < gamma/4
  cleared : ∀ i, mindActivity (X.state (trainEnd B)) i < gamma ∧ mindTrace (X.state (trainEnd B)) i () < gamma

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No desired acquired state, trace, response or probability is a premise.
P: the elementary target-matrix restrictions and completed Brownian ground;
E: the specified nonnegative finite test tail. All acquisition is constructed. -/
theorem teaching_event (B : Bank) (tail : List Stage)
    (htail : ∀ s ∈ tail, ∀ i, 0 ≤ s.input i)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    let ss := completeProgram B tail
    let hs := complete_program_nonnegative B tail htail
    ∃ good : Set Ω, MeasurableSet good ∧ 1-zeta/2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, OriginalOwnRun ss hs G hG ω ∧
        Taught B (run ss hs G hG ω) ∧ DriverBound (run ss hs G hG ω) Htot ∧
        (experiment ss hs G hG).own.data.toPhysicalNoiseData.Good ω := by
  dsimp only
  have : IsProbabilityMeasure G.μ := G.probability
  let ss := completeProgram B tail
  let hs := complete_program_nonnegative B tail htail
  obtain ⟨good,hm,hp,hgood⟩ := original_driver_event ss hs G hG
  let bad := toMeasurable G.μ {ω | ¬OriginalOwnRun ss hs G hG ω}
  have hbadm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbad0 : G.μ.real bad = 0 := by
    rw [measureReal_def,show G.μ bad = 0 from (by
      rw [measure_toMeasurable]
      exact ae_iff.mp (original_own_run_ae ss hs G hG)),ENNReal.toReal_zero]
  refine ⟨good\bad,hm.diff hbadm,?_,?_⟩
  · rw [measureReal_sdiff_null hbad0]
    exact hp
  · intro ω hω
    have ho : OriginalOwnRun ss hs G hG ω := by
      by_contra hn
      exact hω.2 (subset_toMeasurable G.μ _ hn)
    have hg := hgood ω hω.1
    have hξ : DriverBound (run ss hs G hG ω) Htot := fun t ht c ↦ (hg.2 t ht c).le
    have hstart := run_start ss hs G hG ω
    have hinput (u : ℝ) (hu : u ∈ Ioc 0 (trainEnd B)) :
        (run ss hs G hG ω).input u = calendarInput (training B) u := by
      rw [run_input ss hs G hG ω hg.1 u hu.1.le]
      exact calendar_prefix (training B) tail hu
    have hT : trainEnd B ≤ Htot := by
      have hh := (training_duration_bounds B).2
      dsimp [Htot,H]
      linarith
    have ht := teaches_from_blank _ (run_data ss hs G hG ω) hstart B hξ hT hinput
    exact ⟨ho,⟨hstart,ht.1,ht.2.1,ht.2.2⟩,hξ,hg.1⟩

end
end MindFormal.OverlapSource
