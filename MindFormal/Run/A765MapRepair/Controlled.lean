import Mathlib.MeasureTheory.Constructions.Projective
import MindFormal.Run.A759CompleteRestart.Restart

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! OM2.1's complete controlled record channel, obtained by iterating the
same kernel.

Takes: the free play's restart data (its native experiment `E`, its cuts,
its world and return specification `W`, its declared encounter instrument `I`
and GN6's well-posed coupling `P`), and a declared controlled experiment: a
native experiment of the same minds on the same ground, with the
activity-only floor, its own preparation, cuts, world states and world data,
run under the same world and return specification and read by the same
instrument. An adaptive or history-dependent probe, and the opponents'
profile it presents, enter through the controlled experiment's retained state
and world data; its preparation and any hidden-state averaging are its
actual entering law.

Provides, proved: the controlled run is a chain of the same kernel
`kernel W I P` (`ControlledRun.chain`): at every encounter the conditional law
of its record and next complete retained state, given everything at the cut,
is that kernel read at its actual retained state. Its complete record law is
exactly the law on record sequences whose every finite prefix is the record
marginal of the iterated same kernel from its actual entering law
(`ControlledRun.records_law_iff`). A declared family of such experiments, one
for each player, declared experiment and opponents' profile, read by each
player's declared complete received-record instrument, gives the channel
(`ControlledChannels.channel`), computed from actual native paths and
identified with the iteration of the same kernel
(`ControlledChannels.identified`).

Instantiation: supply the controlled experiments' data and use
`ControlledChannels.identified` with the free play's `P`. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared
open scoped NNReal

section Sequences
variable {T : Type*} [MeasurableSpace T]

/-- The first `m` entries of a record sequence. -/
def prefixOf (m : ℕ) (x : ℕ → T) : Fin m → T := fun k ↦ x k

theorem prefixOf_measurable (m : ℕ) : Measurable (prefixOf (T := T) m) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (k : ℕ)

/-- A finite law on record sequences is fixed by the laws of its finite
prefixes. -/
theorem sequence_ext {ρ ν : Measure (ℕ → T)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (h : ∀ m, ρ.map (prefixOf m) = ν.map (prefixOf m)) : ρ = ν := by
  have key : ∀ I : Finset ℕ, ρ.map I.restrict = ν.map I.restrict := by
    intro I
    have hlt : ∀ i ∈ I, i < I.sup id + 1 := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let g : (Fin (I.sup id + 1) → T) → (I → T) := fun y i ↦ y ⟨i, hlt i i.2⟩
    have hg : Measurable g := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hfac : (I.restrict : (ℕ → T) → (I → T)) = g ∘ prefixOf (I.sup id + 1) := rfl
    rw [hfac, ← Measure.map_map hg (prefixOf_measurable _),
      ← Measure.map_map hg (prefixOf_measurable _), h]
  have hν : IsProjectiveLimit ν (fun I : Finset ℕ ↦ ν.map I.restrict) := fun _ ↦ rfl
  exact IsProjectiveLimit.unique (P := fun I : Finset ℕ ↦ ν.map I.restrict) key hν

end Sequences

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- The free play's well-posed coupling read for an experiment of the same
minds: `WellPosed` concerns every native continuation of those minds on the
ground, from any finite stopping time. -/
def WellPosed.transport {memb memb' : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
    {I : Instrument A N n V Λ Zw Ξ Rec} (h : memb' = memb) (P : WellPosed hB memb respond I) :
    WellPosed hB memb' respond I :=
  h ▸ P

omit [Countable J] in
theorem WellPosed.transport_response
    {memb memb' : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {respond : ℝ≥0 → MindsEntering A N n V Λ × Zw → Ξ →
      ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N}
    {I : Instrument A N n V Λ Zw Ξ Rec} (h : memb' = memb) (P : WellPosed hB memb respond I) :
    (WellPosed.transport h P).response = P.response := by
  subst h
  rfl

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {τ : ℕ → Ω → ℝ≥0} {hτ : ∀ j, IsStoppingTime ℱ (fun ω ↦ (τ j ω : WithTop ℝ≥0))}

/-- A declared controlled native experiment: the same minds on the same
ground, activity floored at zero only, its own preparation, encounter cuts
(the instrument's successive stops), world states known at their cuts and
world data, run under the free play's world and return specification `W`
and read by the same instrument `I`. -/
structure ControlledRun (W : HomogeneousWorld hB E τ hτ Zw Ξ)
    (I : Instrument A N n V Λ Zw Ξ Rec) where
  exp : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  member : exp.observed.member = E.observed.member
  floor : A674GeneralNoise.FloorOnly exp
  cuts : ℕ → Ω → ℝ≥0
  cuts_stopping : ∀ j, IsStoppingTime ℱ (fun ω ↦ (cuts j ω : WithTop ℝ≥0))
  state : ℕ → Ω → Zw
  state_known : ∀ j, Measurable[(cuts_stopping j).measurableSpace] (state j)
  data : ℕ → Ω → Ξ
  data_measurable : ∀ j, Measurable (data j)
  actual : ∀ j t h ω, cutEmit exp.observed exp.receipts (cuts j) t h ω =
    W.respond t (entering (cut hB exp cuts cuts_stopping j) ω, state j ω) (data j ω) h
  conditional : ∀ j, EdgeLaw (cuts_stopping j).measurableSpace μ
    (fun ω ↦ ((entering (cut hB exp cuts cuts_stopping j) ω, state j ω),
      BrownianFiltration.futureAt B (cuts j) ω))
    (data j) W.law
  next : ∀ j, ∀ᵐ ω ∂μ, state (j + 1) ω =
    W.update ((entering (cut hB exp cuts cuts_stopping j) ω, state j ω),
      (contRecord (cut hB exp cuts cuts_stopping j) ω, data j ω))
  stops : ∀ j ω, cuts (j + 1) ω =
    cuts j ω + I.duration (contRecord (cut hB exp cuts cuts_stopping j) ω)
  known : ∀ j, Measurable[(cuts_stopping (j + 1)).measurableSpace] (fun ω ↦
    I.record ((entering (cut hB exp cuts cuts_stopping j) ω, state j ω),
      (contRecord (cut hB exp cuts cuts_stopping j) ω, data j ω)))

namespace ControlledRun
variable {W : HomogeneousWorld hB E τ hτ Zw Ξ} {I : Instrument A N n V Λ Zw Ξ Rec}
  (c : ControlledRun W I)

/-- The controlled experiment's world: its own states and data under the free
play's world and return specification. -/
def world : HomogeneousWorld hB c.exp c.cuts c.cuts_stopping Zw Ξ where
  state := c.state
  state_known := c.state_known
  data := c.data
  data_measurable := c.data_measurable
  respond := W.respond
  actual := c.actual
  law := W.law
  law_markov := W.law_markov
  conditional := c.conditional
  update := W.update
  update_measurable := W.update_measurable
  next := c.next

/-- The free play's well-posed coupling, for the controlled experiment. -/
def wellPosed (P : WellPosed hB E.observed.member W.respond I) :
    WellPosed hB c.exp.observed.member W.respond I :=
  WellPosed.transport c.member P

omit [Countable J] in
/-- The construction applied to the controlled experiment gives the same
kernel as the free play. -/
theorem kernel_eq (P : WellPosed hB E.observed.member W.respond I) :
    kernel c.world I (c.wellPosed P) = kernel W I P := by
  have h : outcome c.world I (c.wellPosed P) = outcome W I P := by
    funext p
    simp only [outcome, wellPosed, WellPosed.transport_response]
    rfl
  unfold kernel
  rw [h]
  rfl

/-- The controlled run is a chain of the same kernel: at every encounter the
conditional law of its record and next complete retained state given
everything at the cut is the free play's kernel read at its actual retained
state. -/
theorem chain [Finite J] (P : WellPosed hB E.observed.member W.respond I) :
    Chain μ (fun j ↦ (c.cuts_stopping j).measurableSpace) (retained c.world)
      (record c.world I) (kernel W I P) := by
  rw [← c.kernel_eq P]
  exact restart_chain c.floor c.world I (c.wellPosed P) c.stops c.known

/-- The complete record sequence of the controlled experiment. -/
def records (ω : Ω) : ℕ → Rec := fun k ↦ record c.world I k ω

omit [Countable J] in
theorem records_measurable : Measurable c.records :=
  Measurable.of_eval fun k ↦
    (c.known k).mono (c.cuts_stopping (k + 1)).measurableSpace_le le_rfl

/-- The complete record law of the controlled experiment is exactly the law
on record sequences whose every finite prefix is the record marginal of the
iterated same kernel from the experiment's actual entering law. -/
theorem records_law_iff [Finite J] (P : WellPosed hB E.observed.member W.respond I)
    (ν : Measure (ℕ → Rec)) [IsFiniteMeasure ν] :
    (∀ m, ν.map (prefixOf m) =
      (window (kernel W I P) m ∘ₘ μ.map (retained c.world 0)).map (fun x ↦ x.2.1)) ↔
      ν = μ.map c.records := by
  have := kernel_markov W I P
  have hc := c.chain P
  have hpre : ∀ m, (μ.map c.records).map (prefixOf m) =
      (window (kernel W I P) m ∘ₘ μ.map (retained c.world 0)).map (fun x ↦ x.2.1) := by
    intro m
    rw [← hc.window_law 0 m, Measure.map_map (prefixOf_measurable m) c.records_measurable,
      Measure.map_map measurable_snd.fst
        ((hc.windowAt_measurable 0 m).mono (hc.le _) le_rfl)]
    congr 1
    funext ω k
    simp only [Function.comp_apply, prefixOf, records, Chain.windowAt, zero_add]
  constructor
  · intro h
    exact sequence_ext fun m ↦ (h m).trans (hpre m).symm
  · rintro rfl
    exact hpre

end ControlledRun

/-- The declared controlled experiments of the self-confirmation tests: for
each player, declared experiment and opponents' profile a controlled run, and
each player's declared complete received-record instrument for each
experiment. -/
structure ControlledChannels (W : HomogeneousWorld hB E τ hτ Zw Ξ)
    (I : Instrument A N n V Λ Zw Ξ Rec) (Opp : A → Type*) (Control Y : Type*)
    [MeasurableSpace Y] where
  run : (i : A) → Control → Opp i → ControlledRun W I
  observe : A → Control → (ℕ → Rec) → Y
  observe_measurable : ∀ i e, Measurable (observe i e)

namespace ControlledChannels
variable {W : HomogeneousWorld hB E τ hτ Zw Ξ} {I : Instrument A N n V Λ Zw Ξ Rec}
  {Opp : A → Type*} [∀ i, MeasurableSpace (Opp i)] [∀ i, MeasurableSingletonClass (Opp i)]
  [∀ i, Countable (Opp i)] {Control Y : Type*} [MeasurableSpace Y]
  (F : ControlledChannels W I Opp Control Y)

/-- Player `i`'s complete controlled record channel of experiment `e`: from
each opponents' profile, the law of the player's complete received record,
computed from the actual native paths of the declared controlled run. -/
def channel (i : A) (e : Control) : Kernel (Opp i) Y where
  toFun q := μ.map (fun ω ↦ F.observe i e ((F.run i e q).records ω))
  measurable' := measurable_of_countable _

instance channel_markov (i : A) (e : Control) : IsMarkovKernel (F.channel i e) where
  isProbabilityMeasure q := by
    change IsProbabilityMeasure (μ.map _)
    infer_instance

/-- Every declared controlled experiment is a chain of the kernel `K`; its
complete record law is exactly the law whose every finite prefix is the
record marginal of the iterated `K` from its actual entering law; the channel
is that law read by the player's declared instrument. -/
def Identified (K : Kernel (MindsEntering A N n V Λ × Zw) (Rec × (MindsEntering A N n V Λ × Zw))) :
    Prop :=
  ∀ i e q, Chain μ (fun j ↦ ((F.run i e q).cuts_stopping j).measurableSpace)
      (retained (F.run i e q).world) (record (F.run i e q).world I) K ∧
    (∀ ν : Measure (ℕ → Rec), IsFiniteMeasure ν →
      ((∀ m, ν.map (prefixOf m) =
        (window K m ∘ₘ μ.map (retained (F.run i e q).world 0)).map (fun x ↦ x.2.1)) ↔
        ν = μ.map (F.run i e q).records)) ∧
    F.channel i e q = (μ.map (F.run i e q).records).map (F.observe i e)

/-- The declared controlled channels are identified with the iteration of the
free play's own kernel. -/
theorem identified [Finite J] (P : WellPosed hB E.observed.member W.respond I) :
    F.Identified (kernel W I P) := fun i e q ↦
  ⟨(F.run i e q).chain P, fun ν _ ↦ (F.run i e q).records_law_iff P ν, by
    change μ.map _ = _
    rw [Measure.map_map (F.observe_measurable i e) (F.run i e q).records_measurable]
    rfl⟩

end ControlledChannels

end
end MindFormal.A759CompleteRestart
