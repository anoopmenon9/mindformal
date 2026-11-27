import MindFormal.Example.A678PracticeCounters.Records
import MindFormal.Example.A678PracticeCounters.Binding

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB}

def stateAt (L : r.Regulator) (ω : Ω) (t : ℝ) := (actual L).path () t.toNNReal ω

/-- Two continuing one-mark practice circuits, with actual V records and
strictly acquired useful support. The test onsets are 1/2 and 3/2; the first
test act is also the next practice act. No state, writer or clock is reset. -/
structure Practice (L : r.Regulator) (ω : Ω) : Prop where
  initial : stateAt L ω 0 = start k
  records : ((actual L).records (5 / 2) ω () false).val.val 0 = (0,Sum.inl 0) ∧
    ((actual L).records (5 / 2) ω () false).val.val 1 = (1,Sum.inl 0)
  acquired : 0 < mindRelation (stateAt L ω (1 / 2)) 0 1 ∧
    mindRelation (stateAt L ω (1 / 2)) 0 1 < mindRelation (stateAt L ω (3 / 2)) 0 1
  support : mindRelation (stateAt L ω (1 / 2)) 0 1 *
      mindActivity (stateAt L ω (1 / 2)) 1 <
    mindRelation (stateAt L ω (3 / 2)) 0 1 * mindActivity (stateAt L ω (3 / 2)) 1

/-- Actual task performance on the same full practice/test history. The
control is a correct first act after 1/2. Extra practice yields timeout in
mode 0, a wrong first act in mode 1, and exactly equal latency in mode 2.
The adverse value and competing full transformed pool are actual increases.
The release equalities use V's actual clock, not an approximate enclosure. -/
structure Outcome (L : r.Regulator) (ω : Ω) : Prop extends Practice L ω where
  control : testRead L ω (1 / 2) 1 = some (1 / 2,0)
  later : testRead L ω (3 / 2) 2 =
    if k = 0 then none else some (1 / 2,if k = 1 then 1 else 0)
  opposing : k = 0 → mindValue (stateAt L ω (1 / 2)) 0 0 () <
    mindValue (stateAt L ω (3 / 2)) 0 0 ()
  rival : k = 1 →
    assembledInputs (mind k).drift ((actual L).input (1 / 2) ω ())
        ((actual L).rawMode (1 / 2) ω ()) (stateAt L ω (1 / 2)) 1 <
      assembledInputs (mind k).drift ((actual L).input (3 / 2) ω ())
        ((actual L).rawMode (3 / 2) ω ()) (stateAt L ω (3 / 2)) 1
  release : (actual L).nativeRelease (5 / 2) ω () false 1 - (1 / 2) = 1 / 2 ∧
    (actual L).nativeRelease (5 / 2) ω () false 2 - (3 / 2) = 1 / 2

variable {L : r.Regulator} {ω : Ω}

theorem Certified.outcome (Q : Certified L ω) : Outcome L ω := by
  refine ⟨⟨?_,Q.practice_records,?_,?_⟩,Q.control_read,Q.later_read,?_,?_,Q.relative_release⟩
  · simpa only [stateAt,← Q.realization.state] using Q.initial
  · simpa only [stateAt,← Q.realization.state] using Q.useful_acquisition
  · simpa only [stateAt,← Q.realization.state] using Q.useful_support
  · intro hk
    simpa only [stateAt,← Q.realization.state] using Q.opposing_value hk
  · intro hk
    have h := Q.competing_pool hk
    simp only [Q.data_eq,Q.realization.input,Q.realization.mode,Q.realization.state] at h
    have hhalf : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
      apply NNReal.coe_injective
      norm_num
    have hthree : (3 / 2 : ℝ).toNNReal = (3 / 2 : ℝ≥0) := by
      apply NNReal.coe_injective
      norm_num
    simpa only [stateAt,hhalf,hthree] using h

variable [ℱ.IsRightContinuous]

/-- Existence is constructed from primitive causal data. F1 supplies the
joint original-noise event; A674 binds that same complete continuation with
its full causal history at either onset. Neither a run nor success is data. -/
theorem exists_counter (k : Fin 3)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native k hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5 / 2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      ∀ ω ∈ good, Outcome L ω := by
  obtain ⟨r⟩ := (primitive k).exists_native_continuation hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  obtain ⟨good,hm,hp,hgood⟩ := native_event L
  exact ⟨r,L,good,hm,hp,native_binding L,fun ω hω ↦ (hgood ω hω).some.outcome⟩

end
end MindFormal.A678PracticeCounters
