import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Run.ConditionalRoutes.Native
import MindFormal.Run.SupportHistory
import MindFormal.Run.CountableContinuationRepair.Outcomes
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false

/-! A finite received-input program is realized by the existing own-noise
solver. Episode boundaries are views of that one run, never new starts. -/
namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

structure EpisodeCalendar where
  acquisition : ℝ≥0
  blank : ℝ≥0
  practice : ℝ≥0
  query : ℝ≥0

def EpisodeCalendar.boundary (C : EpisodeCalendar) : Fin 5 → ℝ≥0 :=
  ![0, C.acquisition, C.acquisition + C.blank,
    C.acquisition + C.blank + C.practice,
    C.acquisition + C.blank + C.practice + C.query]

def EpisodeCalendar.duration (C : EpisodeCalendar) : Fin 4 → ℝ≥0 :=
  ![C.acquisition, C.blank, C.practice, C.query]

theorem EpisodeCalendar.handoff (C : EpisodeCalendar) (k : Fin 4) :
    C.boundary k.castSucc + C.duration k = C.boundary k.succ := by
  fin_cases k <;> simp [boundary, duration]

/-- Joint measurability and a single bound cover every action history,
including failed queries. No response or favorable native record is data. -/
structure InputProgram (N : ℕ) where
  read : ℝ × FiniteActionHistory (Fin N) → Fin N → ℝ
  measurable : Measurable read
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ p, ‖read p‖ ≤ bound
  nonnegative : ∀ p, 0 ≤ read p

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def InputProgram.world (P : InputProgram N) (I : EquationInstance N n T Λ J)
    (G : EquationGround Ω J)
    (supported : ∀ p i, i ∉ I.sensed → P.read p i = 0) : ConstructedWorld I G where
  world := fun t h _ ↦ P.read (t, h)
  causal := {
    joint := (P.measurable.comp (measurable_fst.prodMk actionPast_measurable)).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦
      (P.measurable.comp (measurable_fst.prodMk actionPast_measurable)).comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨P.bound, P.bound_nonneg, fun t _ ↦ P.bounded (t, actionPast t h)⟩ }
  nonnegative := fun _ h _ t _ ↦ P.nonnegative (t, actionPast t h)
  off_sensed := fun _ h _ t _ i hi ↦ supported (t, actionPast t h) i hi

/-- A real native experiment. Its loading estimate is coefficient data,
and the finite numerical radius is only solver adapter data. -/
def episodeExperiment (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (G : EquationGround Ω J) (hG : CompletedEquationGround G)
    (P : InputProgram N) (supported : ∀ p i, i ∉ I.sensed → P.read p i = 0)
    (X : PhysicalState N n T Λ) (C : EpisodeCalendar)
    (B : CoordinateIndex (Fin N) n T Λ → ℝ) (hB : ∀ c, 0 < B c)
    (loading : ∀ z ∈ instanceArgumentDomain, ∀ c,
      ∑ j, (I.amplitude z c j) ^ 2 ≤ B c ^ 2) :
    StateExperiment Ω N n T Λ J where
  mind := I
  admission := A
  ground := G
  completed := hG
  world := P.world I G supported
  start := ⟨fun _ ↦ X, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const (μ := G.μ) X.val
  horizon := C.boundary 4
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨P.bound, P.bound_nonneg⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := B
  bound_pos := hB
  amp_bound := fun c z hz _ _ ↦ loading z hz c

def episodeState (E : StateExperiment Ω N n T Λ J) (C : EpisodeCalendar)
    (ω : Ω) (k : Fin 4) (t : ℝ≥0) : MindState (Fin N) n T Λ :=
  (E.supportHistory ω).state (C.boundary k.castSucc + t)

/-- All W, x, vector v and D4 traces are identical at a handoff. The
gain and native writers are evaluated from this continuing state. -/
theorem episode_state_handoff (E : StateExperiment Ω N n T Λ J)
    (C : EpisodeCalendar) (ω : Ω) (k : Fin 3) :
    episodeState E C ω k.castSucc (C.duration k.castSucc) =
      episodeState E C ω k.succ 0 := by
  simp only [episodeState, NNReal.coe_zero, add_zero]
  congr 1
  have hk : k.castSucc.succ = k.succ.castSucc := by ext; rfl
  rw [← hk]
  simpa only [NNReal.coe_add] using
    congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) (C.handoff k.castSucc)

/-- Each phase uses the original equation and cumulative original driver
at its absolute time; activity retains its minimal zero-floor push. -/
theorem episode_equation (E : StateExperiment Ω N n T Λ J) (C : EpisodeCalendar)
    (ω : Ω) (k : Fin 4) (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
    let G := E.supportHistory ω
    let u := C.boundary k.castSucc + t
    episodeState E C ω k t c = G.state 0 c +
      (∫ s in (0 : ℝ)..(u : ℝ),
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
      G.driver u c + (match c with | .inr (.inl i) => G.realPush u i | _ => 0) := by
  have hh := E.support_history_equation ω _ (C.boundary k.castSucc + t).coe_nonneg c
  rw [Real.toNNReal_coe] at hh
  rcases c with c | (c | (c | c)) <;>
    simpa only [episodeState, NNReal.coe_add] using hh

/-- Queries read the retained native output record, including all prior
refractory releases. ConditionalRoutes supplies its measurable event. -/
theorem episode_answer_measurable (E : StateExperiment Ω N n T Λ J)
    (C : EpisodeCalendar) (w : Fin N) :
    MeasurableSet (ConditionalRoutes.answerEvent E (C.boundary 4)
      (C.boundary 3) (C.boundary 4) w) :=
  ConditionalRoutes.answerEvent_measurable E _ _ _ w

end
end MindFormal.A595Carried
