import MindTag
import MindFormal.Run.A678NativeRoles.GroupResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise GroupResponse
open scoped NNReal

variable {Ω A J Probe Pending History : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  [MeasurableSpace Pending] [MeasurableSpace History]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Probe → Bool → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (Q : Probe → (a : A) → Readiness.Instrument (N a)) (eligible : Probe → Finset A)
  (clearance : Probe → ℝ) (onset : Probe → ℝ≥0)

/-- 24.5.27, RD21.4; L701. P: each probe's complete finite group
changed/control continuations, calibrated fixed finite cue/implication/V
triples and eligible answerers, on its specified native joint distribution.
H: supplied well-posed continuations, ordinary activity floor, declared
onset, finite deadlines and measurable full pending/world-history reads;
calibration is the external instrument hold. Supplied steps: none.
C: both complete conditional encounters bind to the original paths, rows,
clocks and causal act returns, with both actual event indicators retained
as encounter marks; the derived measurable response profile uses
an actual eligible native V mark with that member's simultaneous carriers,
whereas the control coordinate counts unwarranted interpretation even without
an answer. Both coordinates have the dependence-agnostic finite union bounds,
lie in [0,1], increase with deadline, and vanish on the empty instrument.
Over every probe/deadline the full selective reach family, including confidence
zero, is exactly the two-coordinate profile order. There is no distribution
over probes, no independent-member product or automatic group advantage,
and no route/cut/existence assertion from the archived 24.8 targets. -/
@[clause "24.5" 27]
theorem result_24_5_27_L701
    (floor : ∀ d side, FloorOnly (E d side))
    (pending : Probe → Ω → Pending) (history : Probe → Ω → History)
    (hp : ∀ d, Measurable (pending d)) (hh : ∀ d, Measurable (history d)) :
    (∀ d, JointInstrumentLaw (E d true) (Q d) (clearance d) (onset d) (eligible d) (E d false)) ∧
    (∀ d (H : ℝ≥0) side,
      NativeBinding (E d side) (pending d) (history d) (fun _ ↦ onset d)
        (fun _ ↦ (H : WithTop ℝ≥0))
        (outcomeMarks (E d side) (Q d) (clearance d) (onset d) (eligible d) H) false true) ∧
    (let R := fun q : Probe × ℝ≥0 ↦
      μ.real (answer (E q.1 true) (Q q.1) (clearance q.1) (onset q.1) (eligible q.1) q.2)
     let F := fun q : Probe × ℝ≥0 ↦
      μ.real (interpretation (E q.1 false) (Q q.1) (clearance q.1) (onset q.1) (eligible q.1) q.2)
     ∀ R' F' : (Probe × ℝ≥0) → ℝ,
       (∀ p ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (0 : ℝ) 1,
         {q | p ≤ R q ∧ F q ≤ η} ⊆ {q | p ≤ R' q ∧ F' q ≤ η}) ↔
       ∀ q, R q ≤ R' q ∧ F' q ≤ F q) := by
  refine ⟨fun d ↦ joint_instrument_law _ _ _ _ _ _, ?_, ?_⟩
  · intro d H side
    exact native_binding (E d side) (pending d) (history d) _ _ _ false true
      (floor d side) (hp d) (hh d) measurable_const measurable_const
      (outcomeMarks_measurable (E d side) (Q d) (clearance d) (onset d) (eligible d) H)
  · dsimp only
    intro R' F'
    exact selective_reach_iff
      (fun q : Probe × ℝ≥0 ↦ μ.real
        (answer (E q.1 true) (Q q.1) (clearance q.1) (onset q.1) (eligible q.1) q.2))
      (fun q : Probe × ℝ≥0 ↦ μ.real
        (interpretation (E q.1 false) (Q q.1) (clearance q.1) (onset q.1) (eligible q.1) q.2))
      R' F' (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)

end
end MindFormal.A678NativeRoles
