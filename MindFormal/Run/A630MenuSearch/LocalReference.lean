import MindFormal.Run.ReachableLearning.Reference
import MindFormal.Run.ComparisonRace
import MindFormal.Tools.HitBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RP1.12's local coefficient tests, including the attained input/mode
range and the paid mismatch at the reference. No chronological history
certificate, actual state enclosure, score enclosure or winner is a field. -/
structure LocalReference (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  horizon : H ≤ E.horizon
  reference : Ω → LearningReference E.mind.drift H
  region : Ω → Set (MindState (Fin N) n T Λ)
  modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ))
  stream : Set Ω
  allowance : CoordinateIndex (Fin N) n T Λ → ℝ
  loading : CoordinateIndex (Fin N) n T Λ → ℝ
  mismatch : Ω → ℝ → ℝ
  failure : ℝ
  initial : ℝ
  L : ℝ
  delta : ℝ
  clearance : ℝ
  Lo : ℝ
  allowance_pos : ∀ c, 0 < allowance c
  measurable : MeasurableSet stream
  mass : 1 - failure ≤ E.ground.μ.real stream
  start : ∀ ω ∈ stream, ‖(E.start.state ω).val - (reference ω).start.val‖ ≤ initial
  initial_nonneg : 0 ≤ initial
  L_nonneg : 0 ≤ L
  delta_nonneg : 0 ≤ delta
  Lo_nonneg : 0 ≤ Lo
  room : 2 * (initial + ‖allowance‖ + delta) * Real.exp (2 * L * H) < clearance
  region_contains : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), ∀ s,
    PhysicalMindState s → ‖s - (reference ω).path t‖ ≤ clearance → s ∈ region ω
  attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
    ((E.supportHistory ω).input t, (E.supportHistory ω).pulse t) ∈ modes ω t
  lipschitz : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
    ∀ s ∈ region ω, PhysicalMindState s → ∀ z ∈ region ω, PhysicalMindState z →
    ‖assembledDrift E.mind.drift uq.1 uq.2 s - assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤
      L * ‖s - z‖
  integrable : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H
  budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
    (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta
  discrepancy : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
    ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((reference ω).path t) -
      assembledDrift E.mind.drift ((reference ω).input t)
        ((reference ω).mode t) ((reference ω).path t)‖ ≤ mismatch ω t
  amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
    ∀ s ∈ region ω, PhysicalMindState s → ∀ c,
    ∑ j, (E.mind.amplitude (s, uq.1, uq.2) c j)^2 ≤ loading c^2
  read_lipschitz : ∀ ω ∈ stream, ∀ s z : PhysicalState N n T Λ,
    s.val ∈ region ω → z.val ∈ region ω → ∀ i,
    |E.mind.reads.scores false s i - E.mind.reads.scores false z i| ≤ Lo * ‖s.val - z.val‖

namespace LocalReference
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (R : LocalReference E H)

def stateError : ℝ := 2 * (R.initial + ‖R.allowance‖ + R.delta) * Real.exp (2 * R.L * H)
def scoreError : ℝ := R.Lo * R.stateError
def bill : ℝ := min 1 (R.failure + ∑ c ∈ Finset.univ.filter (fun c ↦ R.loading c ≠ 0),
  2 * Real.exp (-(R.allowance c^2 / (2 * R.loading c^2 * H))))
def score (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  E.mind.reads.scores false ((R.reference ω).realPath t) i

theorem score_continuous (ω : Ω) (i : Fin N) : Continuous (fun t ↦ R.score ω t i) := by
  unfold score LearningReference.realPath PhysicalNativeReads.scores physicalReadState
  fun_prop

/-- The local, complete-writing event; the reference may evolve and depend
on paid pre-choice data. The original row bill is charged once. -/
theorem event : ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ R.stream ∧
    1 - R.bill ≤ E.ground.μ.real good ∧
    ∀ ω ∈ good, (∀ t : HorizonTime (H : ℝ),
      ‖(E.supportHistory ω).state t - (R.reference ω).path t‖ ≤ R.stateError) ∧
      ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
          R.score ω t i| ≤ R.scoreError := by
  obtain ⟨good, hm, hs, hp, hg⟩ := E.reachable_reference_event H R.horizon R.reference
    R.region R.modes R.stream R.allowance R.loading R.mismatch R.allowance_pos
    R.measurable R.mass R.start R.initial_nonneg R.L_nonneg R.delta_nonneg R.room
    R.region_contains R.attained R.lipschitz R.integrable R.budget R.discrepancy R.amplitude
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ⟨fun t ↦ ((hg ω hω).2.1 t).1, ?_⟩⟩
  intro t ht i
  let tH : HorizonTime (H : ℝ) := ⟨t, ht⟩
  have hc : 0 ≤ R.clearance := (show 0 ≤ R.stateError by
    exact mul_nonneg (by linarith [R.initial_nonneg, R.delta_nonneg, norm_nonneg R.allowance])
      (Real.exp_pos _).le).trans R.room.le
  have hr : (R.reference ω).path.IccExtend H.coe_nonneg t = (R.reference ω).path tH :=
    Set.IccExtend_val H.coe_nonneg (R.reference ω).path tH
  have href := R.region_contains ω (hs hω) tH ((R.reference ω).path tH)
    ((R.reference ω).physical tH) (by simpa using hc)
  have he := R.read_lipschitz ω (hs hω) ((E.supportHistory ω).realPath t)
    ((R.reference ω).realPath t)
    (by change (E.supportHistory ω).state t ∈ R.region ω; exact
      ((hg ω hω).2.1 tH).2.2)
    (by simpa only [LearningReference.realPath, hr] using href) i
  have hn := ((hg ω hω).2.1 tH).1
  have he' : |(E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath t) i - R.score ω t i| ≤
      R.Lo * ‖(E.supportHistory ω).state tH - (R.reference ω).path tH‖ := by
    have hreads : (E.supportHistory ω).reads = E.mind.reads := rfl
    rw [hreads]
    simpa only [score, PhysicalGlobalData.state, LearningReference.realPath,
      ContinuousMap.coe_mk, hr] using he
  exact he'.trans (mul_le_mul_of_nonneg_left hn R.Lo_nonneg)

end LocalReference
end
end MindFormal.A630MenuSearch
