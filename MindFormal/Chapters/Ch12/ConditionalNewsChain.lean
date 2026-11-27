import MindFormal.Chapters.Ch12.ConditionalNewsChain.Conclusions
import MindTag
set_option linter.style.header false

/-! L543, resumed as L555/L559. Complete conditional held-chain and
latest-news clauses. None asserts an acquired native calibrated chain. -/
namespace MindFormal
noncomputable section
open ConditionalNewsChain Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- 15.12.4. P: m>=2, the existing learned reflecting chain in AN4's held,
innovation-free affine comparison, equal baseline c>0, full background
B=sigma+Z_other>0, w,S,nu>0, matched S and chi=w/P*<1. HeldChain retains
strictly positive pulse/duration, every drive above g P*, positive branch,
the uniform equilibrium start, complete normalized I and actual handoff.
E: ChainResponse first derives invariant total and complete fixed pool on
both phases from I. The installed proved cosine basis gives every mode
and positive decay rate; integrating the forced coefficients then delay
gives AN4's evaluated j=1,...,m-1 finite sum. The reflecting contraction,
operator power series and centred-pulse integral prove the full maximum
norm exposure/delay/link bound, rather than supplying a spectral answer.
The half-unit cosine indexing is zero-based Fin m. This is the named held
comparison of an existing chain, not its formation or a stochastic mean.
U: none. -/
@[clause "15.12" 4]
theorem result_15_12_4_L559 {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m)
    (x y : ℝ → Fin m → ℝ) (F : HeldChain P U L d a x y) :
    ChainResponse P U L d a x y := chain_response P U L d a x y F

section Read
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]

/-- 15.12.9. P: AN4's positive stable held parameters and pulse, or I's
unreplenished zero-target delay. E: FadingClaims proves exact direct
exponential decay, the actual reflected-innovation allowance on arbitrary
given physical histories, AN4's whole-profile bound and eventual fading,
and the explicit logarithmic sufficient wait with a separately retained
nonshrinking allowance. Its strict score-gap test applies throughout a
uniformly protected held read; thin margins do not imply the same winner.
ReadConclusions supplies the complete finite native read bill/event at
the printed valid UC3 enclosure, including entering uncertainty, all
load/pool errors and reflected noise. Run has unrestricted original J;
Native.ofCompleteExperiment is the literal countably driven projection.
No trace, learned relation, retained pulse or changed value is erased.
The result asserts neither monotone fading at every neighbour nor a
native null from elapsed time when writing/focus/returns/rehearsal replenish
the lead. U: none. -/
@[clause "15.12" 9]
theorem result_15_12_9_L559 {m : ℕ} (P : HeldParameters m) (U L : ℝ)
    (hU : 0 < U) (hL : 0 < L) (R : JudgmentMargins.Run Ω N n T Λ J) :
    FadingClaims P U L N n T Λ ∧
      ∀ (μ : Measure Ω) (δ χ : ℝ), 0 < χ → R.ValidEnclosure μ δ →
        ReadConclusions R μ δ χ :=
  ⟨fading_claims P U L hU hL, full_finite_read R⟩

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype T] in
/-- 15.18.1. P: a finite joint world table with arbitrary prevalences,
latest-news sufficiency on positive cells, an unrestricted equation
instance and a relevant positive joint cell. E: WorldConditions proves
the latest unequal-rate target, its unit mass, total-probability marginals
and equivalence with the defined normalized Bayes expression. The actual
linear activity read and every transformed support in the full pool obey
the complete calibration iff, including zero-probability clipped cells.
Mechanism retains complete gain-weighted II, vector III, D4 and I at the
actual full state/input/focus, the complete coefficient-balance iff and
the positive-row solution/separate undivided inactive-row condition.
These remain learning/activity conditions,
not a learned-row or calibrated-response existence assertion. World
sufficiency is not conditional independence of observations given an
outcome; no equal-rate premise is used. J has no finiteness restriction.
U: none. -/
@[clause "15.18" 1]
theorem result_15_18_1_L559 (M : EquationInstance N n T Λ J) (Q : JointTable A B I)
    (h : Q.LatestSufficient) (a : A) (b : B) (hab : 0 < Q.cell a b) :
    WorldConditions M Q a b ∧ Mechanism M :=
  ⟨world_conditions M Q h a b hab, mechanism M⟩

omit [Fintype T] in
/-- 15.18.3. P: arbitrary complete native-state snapshots with positive
settled endpoint branches for U16, and the valid UC3 stopped enclosure
where a finite noisy read is used. E: EndpointClaims derives U16's exact
error and match iff, using the actual entering read bias, every transformed
support and full pool increment. Its raw-input expansion retains changes
of drive/value/focus/input, residue/traces, every W and earlier activity,
including their cross term. Branch changes and zero targets use the
unsimplified clipped iff. ReadConclusions derives U17's entering-error
exponential for a constant comparison and retains the partitioned
convolution enclosure otherwise, on one event with its full probability
and initial/load/pool/reflection bill. The reverse/forward error bounds
and strict sign test keep the separate read margin. Earlier traces may
continue changing targets, so their whole effect is not exponentially
bounded by an entering-activity term. Run retains the original complete
state and arbitrary original J; no all-moving acquisition, stochastic
mean, generic forgetting or native null is asserted. U: none. -/
@[clause "15.18" 3]
theorem result_15_18_3_L559 (R : JudgmentMargins.Run Ω N n T Λ J) :
    EndpointClaims R.mind ∧
      ∀ (μ : Measure Ω) (δ χ : ℝ), 0 < χ → R.ValidEnclosure μ δ →
        ReadConclusions R μ δ χ :=
  ⟨endpoint_claims R.mind, full_finite_read R⟩

end Read

section Native
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω Agent J A B I : Type*} [MeasurableSpace Ω] [Fintype Agent]
  [Fintype A] [Fintype B] [Fintype I]
  {Ns ns : Agent → ℕ} {Vs Ls : Agent → Type*}
  [∀ a, Fintype (Vs a)] [∀ a, Fintype (Ls a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  {W : J → ℝ≥0 → Ω → ℝ} {hW : BrownianFiltration μ ℱ W}

set_option maxHeartbeats 800000 in
-- Elaborating the complete dependent native window and drift identification
-- exceeds the default limit; the increase is local to this declaration.
/-- 15.18.2. P: any given admitted complete native experiment on its
original Brownian ground (including countably many original sources),
and the world sufficiency/positive cell premises. E: every member has the
world table reduction beside the unchanged complete I/II/III/D4 functions.
The actual stopped coordinate increment retains its entering full state,
native drift, normal push and original own innovation in every window.
Those windows exhaust every finite time by the experiment's native
equations. III keeps every signed vector residual, component-specific eta
and nonlinear response; II keeps all senders, gain, correction and binding.
Sufficiency adds no argument to these mechanisms and replaces no entering
state by an externally computed posterior. The actual causal world,
focus, native records and inherited traces remain in E; no assertion that
II learned a table follows from the world identity. U: none. -/
@[clause "15.18" 2]
theorem result_15_18_2_L559
    (E : GroupsWorld.CompleteExperiment (A := Agent) (N := Ns) (n := ns)
      (V := Vs) (Λ := Ls) hW) (Q : JointTable A B I)
    (h : Q.LatestSufficient) (a : A) (b : B) (hab : 0 < Q.cell a b) :
    (∀ agent, WorldConditions (E.observed.member agent) Q a b ∧
      Mechanism (E.observed.member agent)) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ agent (t : ℝ≥0), t ≤ k → ∀ c,
      E.observed.path agent (min t ((E.equations.window k).time ω)) ω c -
        E.observed.path agent 0 ω c =
        driftPath ((E.equations.window k).drift agent) k t ω c +
          E.observed.push agent (min t ((E.equations.window k).time ω)) ω c +
          GroupsWorld.rowCont hW k ((E.equations.window k).rows agent c) t ω) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ agent,
        (E.equations.window k).drift agent (t, ω) =
          if t ≤ (E.equations.window k).time ω then
            assembledDrift (E.observed.member agent).drift
              (E.observed.input t ω agent) (E.observed.rawMode t ω agent)
              (E.observed.path agent t ω) else 0) ∧
    (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∃ k : ℕ, t ≤ (E.equations.window k).time ω) := by
  exact ⟨fun agent ↦ ⟨world_conditions _ Q h a b hab, mechanism _⟩,
    native_writer_increment E, fun k ↦ (E.equations.window k).drift_native,
    E.equations.coverage⟩

end Native
end
end MindFormal
