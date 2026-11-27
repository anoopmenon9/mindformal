import MindFormal.Run.A674GeneralNoise.Recognition
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Tools.A617Choice.Events

set_option linter.style.header false

/-! Same-preparation comparisons without replacing the causal world.

Takes: two supplied complete native continuations on one finite original
Brownian ground; their equal entering minds, physical states, retained clocks
and pulses; and the declared private world after partner channels are removed.
The private world may retain arbitrary correlated randomness and history.
It is a primitive receipt rule on each recipient's own strict action past,
not a successful event or a desired encounter kernel.

Provides: the isolated input identity on the actual native V record, equal
complete entering information (including the caller's actual pending/world
history variables), and one joint certificate for original activity rows.
The role reads use the original activities and each member's own bar.
Calibration is supplied by the declared interpretation instrument: its
excluded cases belong to the common enclosure failure or to a reference
branch. For branch-only validity set `calibration = univ`; the returned
measurable success subevent stays inside the branch, retaining its validity
conditions without charging their failure twice. No activity bound
establishes semantic correctness.

Instantiation: supply `Preparation`, the actual removal rule, and `Bounds`
from the consumer's primitive target/loading/preparation estimates. Apply
`comparison_certificate`; use `binding` and `conditional_read` for any
measurable encounter on this same experiment. A new realization claim must
construct its native continuations before this interface applies. The
separate complete-history restart residual is not discharged here. -/

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- The same mind and entering preparation, with no reset of learned
coordinates or either clock. Null-set versions need not agree pointwise. -/
structure Preparation : Prop where
  members : (E false).observed.member = (E true).observed.member
  initial : ∀ᵐ ω ∂μ, ∀ a,
    (E false).observed.path a 0 ω = (E true).observed.path a 0 ω ∧
    (E false).observed.release a ω = (E true).observed.release a ω ∧
    (E false).observed.pulseRemaining a ω = (E true).observed.pulseRemaining a ω

variable {Pending WorldHistory : Type*}

theorem same_entering (P : Preparation E) (pending : Ω → Pending) (history : Ω → WorldHistory) :
    entering (E false) pending history =ᵐ[μ] entering (E true) pending history := by
  filter_upwards [P.initial] with ω h
  have hs : (fun a ↦ (E false).observed.path a 0 ω) =
      fun a ↦ (E true).observed.path a 0 ω := funext fun a ↦ (h a).1
  have hr : (fun a ↦ (E false).observed.release a ω) =
      fun a ↦ (E true).observed.release a ω := funext fun a ↦ (h a).2.1
  have hp : (fun a ↦ (E false).observed.pulseRemaining a ω) =
      fun a ↦ (E true).observed.pulseRemaining a ω := funext fun a ↦ (h a).2.2
  simp only [entering, hs, hr, hp]

/-- Removing partner channels specifies a world, not an input trajectory.
The resulting trajectory is identified on the original native V history. -/
theorem isolated_receipts
    (privateWorld : ℝ≥0 → (a : A) → FiniteActionHistory (Fin (N a)) → Ω → (Fin (N a) → ℝ))
    (hprivate : ∀ t past ω a,
      (E true).receipts.emit t past ω a = privateWorld t a (past a) ω) :
    ∀ t H : ℝ≥0, t ≤ H → ∀ ω a,
      (E true).observed.input t ω a = privateWorld t a
        (actionPast t ((E true).observed.records H ω a false).val) ω := by
  intro t H ht ω a
  rw [(E true).receipts.actual, hprivate]
  rw [(E true).observed.actionPast_horizon (Nat.le_ceil t) ht ω a]

variable [Nonempty A] [Finite J] {E} {required : (a : A) → Finset (Fin (N a))}
  {H : ℝ≥0} (D : Bounds E required H)

/-- One measurable native event pays for preparation, calibration and every
compared row. Fixed reads have measurable first-time success events; for
arbitrary changing carriers the conclusion uses a measurable success
subevent and explicitly retains strict isolated first-time separation. -/
theorem comparison_certificate (hH : 0 < H) (P : Preparation E)
    (pending : Ω → Pending) (history : Ω → WorldHistory)
    (calibration : Set Ω) (hcalibration : D.enclosure ⊆ calibration) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧ good ⊆ calibration ∧
      1 - price D ≤ μ.real good ∧
      (∀ ω ∈ good, entering (E false) pending history ω =
        entering (E true) pending history ω) ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i) ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H →
        MeasurableSet (success E required everyone role cue meaning t) ∧
        (∀ ω ∈ good, isolatedAbsence D role cue meaning t ω →
          lowerTest D everyone role cue meaning t ω →
          ω ∈ success E required everyone role cue meaning t) ∧
        ((∀ ω ∈ good, isolatedAbsence D role cue meaning t ω ∧
            lowerTest D everyone role cue meaning t ω) →
          1 - price D ≤ μ.real (success E required everyone role cue meaning t)) ∧
        (∀ branch : Set Ω, MeasurableSet branch →
          (∀ ω ∈ branch, isolatedAbsence D role cue meaning t ω ∧
            lowerTest D everyone role cue meaning t ω) →
          ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ calibration ∧ measured ⊆ branch ∧
            measured ⊆ success E required everyone role cue meaning t ∧
            max 0 (μ.real branch - price D) ≤ μ.real measured)) ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H → ∀ branch : Set Ω,
        MeasurableSet branch →
        (∀ ω ∈ branch, lowerTest D everyone role (cue t ω) (meaning t ω) t ω ∧
          (t : WithTop ℝ≥0) < changingFirst (E := E) true false role cue meaning ω) →
        ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ calibration ∧ measured ⊆ branch ∧
          measured ⊆ changingSuccess (E := E) everyone role cue meaning t ∧
          max 0 (μ.real branch - price D) ≤ μ.real measured) := by
  obtain ⟨base, hb, he, hp, hg⟩ := joint_certificate D hH
  obtain ⟨good, hm, hs, hmass, henter⟩ :=
    A617Choice.event_with_ae hb (same_entering E P pending history)
  have hprice : 1 - price D ≤ μ.real good := by
    simpa only [measureReal_def, hmass] using hp
  have hbounds := fun ω hω ↦ hg ω (hs hω)
  have hc : good ⊆ calibration := hs.trans (he.trans hcalibration)
  refine ⟨good, hm, hs.trans he, hc, hprice, henter, hbounds, ?_, ?_⟩
  · intro everyone role cue meaning t ht
    have hx := fixed_transfer D good hbounds
    refine ⟨success_measurable E required everyone role cue meaning t,
      fun ω hω ↦ hx ω hω everyone role cue meaning t ht, ?_, ?_⟩
    · intro htest
      exact hprice.trans (measureReal_mono (fun ω hω ↦
        hx ω hω everyone role cue meaning t ht (htest ω hω).1 (htest ω hω).2))
    · intro branch hmbranch htest
      refine ⟨good ∩ branch, hm.inter hmbranch, inter_subset_left.trans hc, inter_subset_right, ?_,
        branch_transfer μ good branch _ hm hprice (fun _ h ↦ h)⟩
      intro ω hω
      exact hx ω hω.1 everyone role cue meaning t ht (htest ω hω.2).1 (htest ω hω.2).2
  · intro everyone role cue meaning t ht branch hmbranch htest
    refine ⟨good ∩ branch, hm.inter hmbranch, inter_subset_left.trans hc, inter_subset_right, ?_,
      branch_transfer μ good branch _ hm hprice (fun _ h ↦ h)⟩
    intro ω hω
    exact changing_transfer D good hbounds ω hω.1 everyone role cue meaning t ht
      (htest ω hω.2).1 (htest ω hω.2).2

end
end MindFormal.A674GeneralNoise
