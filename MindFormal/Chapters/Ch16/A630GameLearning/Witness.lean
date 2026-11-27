import MindTag
import MindFormal.Example.A630GameLearning.Arms

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Source
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    {B : GroupSources→ℝ≥0→Ω→ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s=0 → MeasurableSet[ℱ 0] s)

include hnull

/-- 19.23.1; L632. P: every printed positive epsilon and ordinary original
56-source Brownian basis. H: right-continuous filtration complete at zero;
the two declared preparations and causal game stream are constructed, not
assumed outcomes. Supplied steps: none. C: complete continuing native arms
exist, and on a positive measurable event the reward for the initial better
L teaches unchosen R more strongly: R has the larger D4 trace throughout
receipt and a larger reward-value increment, and both actual second marks
are R at time one. Taught retains actual focus qualification; commonRecord
retains both initial L marks at zero, every strict-past timed action, the
game, benefit one and cost one eighth. Thus R is unchosen before release.
This is a conditioned preparation witness, without an acquisition claim. -/
@[clause "19.23" 1]
theorem result_19_23_1_L632 :
    ∃ A : Arms he hB,∃ good : Set Ω,MeasurableSet good ∧ 0<μ.real good ∧
      1-Q epsilon≤μ.real good ∧ ∀ ω∈good,
        Taught he A.reminderRegulator ω ∧ economicRecord A.reminderRegulator ω=commonRecord := by
  obtain ⟨A⟩ := arms_exists he hB hnull
  obtain ⟨good,hm,hp,hq,ht⟩ := A.teaching
  exact ⟨A,good,hm,hp,hq,fun ω hω ↦
    ⟨ht ω hω,economicRecord_common A.reminderRegulator ω (ht ω hω).1.1⟩⟩

/-- 19.23.3; L632. P/H: the complete printed two-player family on every
ordinary original Brownian basis, 0 < epsilon <= 10^-7. Supplied steps:
none. C: the constructed reminder and control native populations have the
same complete timed economic record almost surely and exactly the printed
strictly dominant L game. Their full next records (both actual second marks
with times and stage payoffs) are RR and LL respectively with probability
at least 1-Q. Both arms retain native IV/V, every output rival, original
noise, full II/III/D4 learning and the continuing opponent-dependent return.
No native winner, successful history or probability bound is a premise. -/
@[clause "19.23" 3]
theorem result_19_23_3_L632 :
    ∃ A : Arms he hB,
      (∀ᵐ ω ∂μ,economicRecord A.reminderRegulator ω=commonRecord ∧
        economicRecord A.controlRegulator ω=commonRecord) ∧
      (∀ j : Fin 4,1/4≤Game.stage 0 j-Game.stage 1 j) ∧
      1-Q epsilon≤(nextLaw he true A.reminderRegulator).real {canonicalNext true} ∧
      1-Q epsilon≤(nextLaw he false A.controlRegulator).real {canonicalNext false} := by
  obtain ⟨A⟩ := arms_exists he hB hnull
  exact ⟨A,A.common_economics,Game.dominant,A.reminder_probability,A.control_probability⟩

omit hnull

/-- 19.23.4; L632. P: every epsilon in (0,10^-7] and both complete native
arms on the original 56-source basis. H: only the native constructions and
ordinary Brownian filtration conditions, with coefficient epsilon squared
on all 28 nontrace coordinates per player. Supplied steps: none. C: each
specified timed second joint record has probability at least 1-Q, where
Q=min(1,112 exp(-1/(2 epsilon^2))). The proof derives raw excursions,
complete W/x/r/v enclosures, endogenous focus and first-event margins; no
innovation centering or independence between compared arms is assumed. -/
@[clause "19.23" 4]
theorem result_19_23_4_L632 (A : Arms he hB) :
    Q epsilon=min 1 (112*Real.exp (-1/(2*epsilon^2))) ∧
      1-Q epsilon≤(nextLaw he true A.reminderRegulator).real {canonicalNext true} ∧
      1-Q epsilon≤(nextLaw he false A.controlRegulator).real {canonicalNext false} :=
  ⟨rfl,A.reminder_probability,A.control_probability⟩

end
end MindFormal.A630GameLearning
