import MindFormal.Run.A640SharedReports.Settlement
import MindFormal.Tools.A686SharedComparison.Score

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows
open A640SharedReports
open scoped NNReal ENNReal
universe u

/-- A native ground with a finite original source family and finite group.
The retained carrier can contain the full predictive history; no finite
state reduction is included in this data. -/
structure NativeSetting where
  Ω : Type u
  A : Type u
  J : Type u
  X : Type u
  [mΩ : MeasurableSpace Ω]
  [mX : MeasurableSpace X]
  [finiteA : Fintype A]
  [finiteJ : Fintype J]
  N : A → ℕ
  n : A → ℕ
  V : A → Type u
  Λ : A → Type u
  [finiteV : ∀ a, Fintype (V a)]
  [finiteΛ : ∀ a, Fintype (Λ a)]
  μ : Measure Ω
  [probability : IsProbabilityMeasure μ]
  filtration : Filtration ℝ≥0 mΩ
  B : J → ℝ≥0 → Ω → ℝ
  brownian : BrownianFiltration μ filtration B

attribute [instance] NativeSetting.mΩ NativeSetting.mX NativeSetting.finiteA
  NativeSetting.finiteJ NativeSetting.finiteV NativeSetting.finiteΛ NativeSetting.probability

namespace NativeSetting
abbrev Record (D : NativeSetting) := OfferRecord D.A D.N D.n D.V D.Λ Unit
abbrev Experiment (D : NativeSetting) :=
  CompleteExperiment (A := D.A) (N := D.N) (n := D.n) (V := D.V) (Λ := D.Λ) D.brownian
abbrev Protocol (D : NativeSetting) :=
  EncounterProtocol (Ω := D.Ω) (A := D.A) (N := D.N) (n := D.n)
    (V := D.V) (Λ := D.Λ) (X := D.X)
end NativeSetting

/-- The supplied invariant regime and declared bounded measurable task
instrument. E is the original complete native experiment; p reads its full
record before any free conditioning. Its scalar task calibration is supplied
as an instrument, and is not a scalarization of vector III. -/
structure ScoredProtocol (D : NativeSetting) where
  E : D.Experiment
  p : D.Protocol
  π : Measure D.X
  [probability : IsProbabilityMeasure π]
  invariant : p.transition E ∘ₘ π = π
  score : D.Record → ℝ
  measurable_score : Measurable score
  C : ℝ
  nonnegative_C : 0 ≤ C
  bound : ∀ r, ‖score r‖ ≤ C
  positive_free : 0 < ∫ x, freeRow E p x ∂π

attribute [instance] ScoredProtocol.probability

namespace ScoredProtocol
variable {D : NativeSetting} (S : ScoredProtocol D)

def markedLaw : Measure D.Record := S.p.kernel S.E ∘ₘ S.π
instance markedLaw_probability : IsProbabilityMeasure S.markedLaw := inferInstanceAs
  (IsProbabilityMeasure (S.p.kernel S.E ∘ₘ S.π))

def freeLaw : Measure D.Record := cond S.markedLaw (recordFree S.p)

/-- The scored distribution is the pushforward of this very free-conditioned
complete native marked law, in the declared task units. -/
def scoredLaw : Measure ℝ := S.freeLaw.map S.score

def q : ℝ := ∫ z, z ∂S.scoredLaw

theorem q_eq : S.q = ∫ r, S.score r ∂S.freeLaw :=
  integral_map S.measurable_score.aemeasurable measurable_id.aestronglyMeasurable

/-- Both the native joint law and the full marked law keep the received
input at every point, both clock records, all path coordinates and floor push. -/
theorem actual_joint :
    (D.μ.map S.p.enter) ⊗ₘ S.p.kernel S.E =
      D.μ.map (fun ω ↦ (S.p.enter ω,
        S.E.observed.offerRecord S.p.entry S.p.exit (fun _ ↦ ())
          S.p.entryBefore S.p.deadlineClosed ω)) := S.p.actual_joint S.E

theorem free_mass : S.markedLaw.real (recordFree S.p) =
    ∫ x, freeRow S.E S.p x ∂S.π := by
  have hi := MinorizedInvariant.bounded_integrable S.markedLaw
    (freeScore_measurable S.p (fun _ ↦ (1 : ℝ)) measurable_const)
    (C := 1) (fun r ↦ by split_ifs <;> norm_num)
  have he : (∫ r, if S.p.free r then (1 : ℝ) else 0 ∂S.markedLaw) =
      ∫ x, freeRow S.E S.p x ∂S.π := by
    dsimp only [markedLaw]
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp hi
  have hf : (fun r ↦ if S.p.free r then (1 : ℝ) else 0) =
      (recordFree S.p).indicator (fun _ ↦ (1 : ℝ)) := by
    funext r
    simp [recordFree, Set.indicator]
  rw [hf, integral_indicator (recordFree_measurable S.p)] at he
  simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ] using he

instance freeLaw_probability : IsProbabilityMeasure S.freeLaw := by
  have hp : 0 < S.markedLaw.real (recordFree S.p) := S.free_mass.symm ▸ S.positive_free
  have hn : S.markedLaw (recordFree S.p) ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hp
  exact cond_isProbabilityMeasure hn

instance scoredLaw_probability : IsProbabilityMeasure S.scoredLaw := by
  change IsProbabilityMeasure (S.freeLaw.map S.score)
  infer_instance

theorem q_ratio : S.q = KernelPoisson.freeRatio S.π
    (scoreRow S.E S.p S.score) (freeRow S.E S.p) :=
  S.q_eq.trans (settled_score_ratio S.E S.p S.π S.score S.measurable_score
    S.nonnegative_C S.bound)

/-- General supplied complete encounter convergence, without assuming a
minorization. Only the two bounded row reads are passed through the limit. -/
theorem score_limit (ζ : ℕ → Measure D.X) [∀ n, IsProbabilityMeasure (ζ n)]
    (converges : VaryingProbability.ReadsTendsto ζ S.π Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ ∫ z, z ∂(cond (S.p.kernel S.E ∘ₘ ζ n) (recordFree S.p)).map S.score)
      Filter.atTop (nhds S.q) := by
  have h := freeRatio_limit ζ S.π converges (scoreRow S.E S.p S.score) (freeRow S.E S.p)
    (scoreRow_measurable S.E S.p S.score S.measurable_score)
    (freeRow_measurable S.E S.p)
    (scoreRow_bound S.E S.p S.score S.nonnegative_C S.bound)
    (freeRow_bound S.E S.p) S.positive_free
  rw [← S.q_ratio] at h
  apply h.congr
  intro n
  exact (settled_score_ratio S.E S.p (ζ n) S.score S.measurable_score
    S.nonnegative_C S.bound).symm.trans
      (integral_map S.measurable_score.aemeasurable measurable_id.aestronglyMeasurable).symm

/-- A complete physical encounter sequence. The exact sufficiency hold
identifies the full joint disintegration at every encountered retained state
with this homogeneous kernel; the next retained state is read from that
actual record. This is the printed full-state/exact-observable-quotient
hypothesis, not a reduction to a finite history, independent reset or supplied
stationary output law. It justifies the marginal kernel iterations below. -/
structure EncounterSequence where
  protocol : ℕ → D.Protocol
  /-- The declared complete causal history, possibly larger than the native
  prefix to retain predictive received-stream information. -/
  past : ℕ → MeasurableSpace D.Ω
  past_le : ∀ n, past n ≤ D.mΩ
  /-- The whole actual native path/input/both-clock prefix is retained in
  the history used to test an exact observable quotient. -/
  native_past : ∀ n, Measurable[past n]
    (S.E.observed.offerRecord (fun _ ↦ 0) (fun ω ↦ ↑((protocol n).entry ω))
      (fun _ ↦ ()) true false)
  entry_known : ∀ n, Measurable[past n] (protocol n).entry
  enter_known : ∀ n, Measurable[past n] (protocol n).enter
  /-- The complete next record has this same predictive factor through the
  retained variable, conditional on the full causal history at each entry. -/
  predictive : ∀ n (f : D.Record → ℝ), Measurable f →
    ∀ C : ℝ, (∀ r, ‖f r‖ ≤ C) →
      D.μ[fun ω ↦ f (S.E.observed.offerRecord (protocol n).entry (protocol n).exit
        (fun _ ↦ ()) (protocol n).entryBefore (protocol n).deadlineClosed ω) | past n] =ᵐ[D.μ]
          fun ω ↦ ∫ r, f r ∂S.p.kernel S.E ((protocol n).enter ω)
  /-- Equality of the two derived complete native kernels on the actual
  entering law: homogeneity is checked on the supplied predictive quotient,
  rather than assuming a desired next-record distribution. -/
  homogeneous : ∀ n, S.p.kernel S.E =ᵐ[D.μ.map (protocol n).enter] (protocol n).kernel S.E
  next : ∀ n, (protocol (n + 1)).enter = fun ω ↦ S.p.retain
    (S.E.observed.offerRecord (protocol n).entry (protocol n).exit (fun _ ↦ ())
      (protocol n).entryBefore (protocol n).deadlineClosed ω)

namespace EncounterSequence
variable {S} (Q : S.EncounterSequence)

def entering (n : ℕ) : Measure D.X := D.μ.map (Q.protocol n).enter
instance entering_probability (n : ℕ) : IsProbabilityMeasure (Q.entering n) := by
  dsimp only [entering]
  infer_instance

def actualRecord (n : ℕ) (ω : D.Ω) : D.Record :=
  S.E.observed.offerRecord (Q.protocol n).entry (Q.protocol n).exit (fun _ ↦ ())
    (Q.protocol n).entryBefore (Q.protocol n).deadlineClosed ω

theorem actualRecord_measurable (n : ℕ) : Measurable (Q.actualRecord n) :=
  S.E.observed.measurable_offerRecord (Q.protocol n).entry_measurable
    (Q.protocol n).exit_measurable measurable_const _ _

/-- Joint identification follows from equality of the derived native rows
and the actual experiment's disintegration theorem. -/
theorem sufficient (n : ℕ) :
    (D.μ.map (Q.protocol n).enter) ⊗ₘ S.p.kernel S.E =
      D.μ.map (fun ω ↦ ((Q.protocol n).enter ω, Q.actualRecord n ω)) :=
  (Measure.compProd_congr (Q.homogeneous n)).trans ((Q.protocol n).actual_joint S.E)

theorem record_law (n : ℕ) : S.p.kernel S.E ∘ₘ Q.entering n =
    D.μ.map (Q.actualRecord n) := by
  rw [← Measure.snd_compProd]
  change ((D.μ.map (Q.protocol n).enter) ⊗ₘ S.p.kernel S.E).snd = _
  rw [Q.sufficient n]
  change (D.μ.map (fun ω ↦ ((Q.protocol n).enter ω, Q.actualRecord n ω))).snd = _
  exact Measure.snd_map_prodMk (Q.protocol n).enter_measurable (Q.actualRecord_measurable n)

theorem entering_succ (n : ℕ) : Q.entering (n + 1) = S.p.transition S.E ∘ₘ Q.entering n := by
  rw [EncounterProtocol.transition, retainedKernel,
    ← Measure.map_comp _ _ S.p.retain_measurable, Q.record_law n,
    Measure.map_map S.p.retain_measurable (Q.actualRecord_measurable n)]
  change D.μ.map (Q.protocol (n + 1)).enter = _
  rw [Q.next n]
  rfl

theorem entering_iterate (n : ℕ) : Q.entering n =
    MinorizedInvariant.iterate (S.p.transition S.E) (Q.entering 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q.entering_succ n, ih, MinorizedInvariant.iterate_succ]

/-- These scored laws are from the actual complete encountered records,
with precisely the declared free flag; convergence is separately supplied. -/
theorem actual_score_limit
    (converges : VaryingProbability.ReadsTendsto Q.entering S.π Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ ∫ z, z ∂(cond (D.μ.map (Q.actualRecord n)) (recordFree S.p)).map S.score)
      Filter.atTop (nhds S.q) := by
  have h := S.score_limit Q.entering converges
  simpa only [Q.record_law] using h

end EncounterSequence
end ScoredProtocol
end
end MindFormal.A686SharedComparison
