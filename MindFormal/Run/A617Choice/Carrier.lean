import MindFormal.Run.A617Choice.Finite
import MindFormal.Run.A617Choice.Memory
import MindFormal.Tools.A617Choice.Events

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : A595Finite.Parameters E a H}

/-- A retained description/read calibration on F1's entire primitive
box. It supplies entering-trace, activity comparison and local map bounds,
not a successful path, probability, forecast equality or native act. -/
structure RetainedRead (C : A595Finite.Read P) where
  content : Fin (N a)
  time : ℝ≥0
  time_le : time ≤ H
  (level χ unit : ℝ)
  χ_pos : 0 < χ
  unit_pos : 0 < unit
  error : ℝ → ℝ
  integrable : IntervalIntegrable error volume 0 time
  activity_bill : ∀ s ∈ Icc (0 : ℝ) time,
    C.errorBound content s + |C.reference content s - level| ≤ error s
  traceRadius : ℝ
  radius_nonneg : 0 ≤ traceRadius
  trace_bill : ∀ ω ∈ P.stream, ∀ l,
    Real.exp (-(E.observed.member a).rate l * time) *
        |mindTrace (E.observed.path a 0 ω) content l - level| +
      (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(time : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((time : ℝ) - s)) * error s ≤ traceRadius
  box : Set (Λ a → ℝ)
  contains : ∀ r, (∀ l, 0 ≤ r l ∧ r l ≤ P.Xr) → r ∈ box
  diagonal : (fun _ ↦ level) ∈ box
  K : ℝ≥0
  lipschitz : LipschitzOnWith K (E.observed.member a).presence box
  calibrationError : ℝ
  diagonal_error : |(E.observed.member a).presence (fun _ ↦ level) / unit - level / χ| ≤
    calibrationError
  carrier : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  carrierError : ℝ
  carrier_error : ∀ s, InCorridorBox 0 P.X P.Xr P.W P.v s →
    |carrier s - (E.observed.member a).presence (mindTrace s content) / unit| ≤ carrierError

namespace RetainedRead
variable {C : A595Finite.Read P} (D : RetainedRead C)

def allowance : ℝ := (D.K : ℝ) / D.unit * D.traceRadius + D.calibrationError + D.carrierError

theorem retained : ∀ᵐ ω ∂μ, C.Certified ω →
    |D.carrier (E.observed.path a D.time ω) - D.level / D.χ| ≤ D.allowance := by
  filter_upwards [native_trace_error E] with ω htrace hc
  have hactivity : ∀ s ∈ Icc (0 : ℝ) D.time,
      |activityPath E a D.content ω s - D.level| ≤ D.error s := by
    intro s hs
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1, hs.2.trans D.time_le⟩
    have ha : |activityPath E a D.content ω s - C.reference D.content s| ≤
        C.errorBound D.content s := hc.activity s hsH D.content
    exact (abs_sub_le (activityPath E a D.content ω s)
      (C.reference D.content s) D.level).trans
      ((add_le_add ha le_rfl).trans (D.activity_bill s hs))
  have hr (l : Λ a) : |mindTrace (E.observed.path a D.time ω) D.content l - D.level| ≤
      D.traceRadius :=
    (htrace a D.content l D.time D.level D.error D.integrable hactivity).trans
      (D.trace_bill ω hc.stream l)
  have hp := presence_substitution D.lipschitz
    (D.contains _ ((hc.box D.time D.time_le).2.1 D.content)) D.diagonal D.unit_pos
      D.radius_nonneg hr
  have hs := D.carrier_error _ (hc.box D.time D.time_le)
  have ht := abs_sub_le (D.carrier (E.observed.path a D.time ω))
    ((E.observed.member a).presence (mindTrace (E.observed.path a D.time ω) D.content) / D.unit)
    (D.level / D.χ)
  have hp' := (abs_sub_le
    ((E.observed.member a).presence (mindTrace (E.observed.path a D.time ω) D.content) / D.unit)
    ((E.observed.member a).presence (fun _ ↦ D.level) / D.unit) (D.level / D.χ)).trans
      (add_le_add hp D.diagonal_error)
  exact ht.trans (by dsimp [allowance]; linarith)

theorem event [Finite J] (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧
        |D.carrier (E.observed.path a D.time ω) - D.level / D.χ| ≤ D.allowance := by
  obtain ⟨good, hm, hp, hc⟩ := T.event
  obtain ⟨refined, hr, hsub, hmass, hh⟩ := event_with_ae hm D.retained
  refine ⟨refined, hr, ?_, fun ω hω ↦
    ⟨hc ω (hsub hω), hh ω hω (hc ω (hsub hω))⟩⟩
  simpa only [measureReal_def, hmass] using hp

end RetainedRead
end
end MindFormal.A617Choice
