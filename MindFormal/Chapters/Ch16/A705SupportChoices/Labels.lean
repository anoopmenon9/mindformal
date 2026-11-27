import MindFormal.Run.A678NativeEncounter.Events
import MindFormal.Run.A678NativeEncounter.Received
import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.GivenCompleteHistory.Native
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.19 (supporting, ORDER L708): shared learned labels can make strangers
choose the same focal response. Every statement is on a supplied admitted
complete encounter (`CompleteExperiment`, OM1's acquired preparations and causal
world, the original finite Brownian ground with each mind's state-dependent
loading, activity reflected only at zero). The query law is the installed
native binding; the full moving reference and its finite bill are A678's checked
reference and transfer budget; the windows are IG1.5's complete event margins.
No common label, successful joint act, partner feedback or law equality is a
premise. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter A674GeneralNoise GivenCompleteHistory
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- IG2.1's integrand for label `ℓ`, competing output `b` and recalled sender `j`:
`M{(1-β)C_j(ℰ_ℓ - ℰ_b) + β[(x_ℓ - x_b)C_j - x_ℓW_ℓj + x_bW_bj]}` on the actual run. -/
def labelWriter (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (ω : Ω) (ℓ b j : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).drift.gain (fun τ c ↦ |assembledResidual (E.observed.member a).drift
      (E.observed.input t ω a) (E.observed.path a t ω) τ c|) *
    ((1 - (E.observed.member a).drift.β) * (E.observed.member a).drift.presence
        (mindTrace (E.observed.path a t ω) j) *
      (((E.observed.member a).drift.drive (E.observed.input t ω a ℓ) (E.observed.rawMode t ω a ℓ)
          (mindValue (E.observed.path a t ω) ℓ) -
        ∑ l, mindRelation (E.observed.path a t ω) ℓ l * mindActivity (E.observed.path a t ω) l) -
       ((E.observed.member a).drift.drive (E.observed.input t ω a b) (E.observed.rawMode t ω a b)
          (mindValue (E.observed.path a t ω) b) -
        ∑ l, mindRelation (E.observed.path a t ω) b l * mindActivity (E.observed.path a t ω) l)) +
      (E.observed.member a).drift.β *
        ((mindActivity (E.observed.path a t ω) ℓ - mindActivity (E.observed.path a t ω) b) *
            (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) j) -
          mindActivity (E.observed.path a t ω) ℓ * mindRelation (E.observed.path a t ω) ℓ j +
          mindActivity (E.observed.path a t ω) b * mindRelation (E.observed.path a t ω) b j))

omit [Finite J] in
theorem writer_difference (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (ω : Ω) (ℓ b j : Fin (N a)) (t : ℝ≥0) :
    writer E a ω t (.inl (ℓ, j)) - writer E a ω t (.inl (b, j)) = labelWriter E a ω ℓ b j t := by
  simp only [writer, assembledDrift, Sum.elim_inl, labelWriter]
  ring

/-- 19.19.1, IG2.1--IG2.2; ORDER L708. On any supplied admitted complete encounter
with activity's zero floor only and measurable OM1 query data (pending
deliveries, causal world history, offer interval and marks): the installed
native binding gives the actual query law; IG2.1 holds exactly on the actual
run, for every mind, label `ℓ`, competing output `b` and recalled sender `j`
(both writers, gain, presence and the original innovation rows), so an initial
link gap plus its cumulative signed drift exceeding the innovation difference
leaves the stronger link to `ℓ`; the recalled sender enters each output's raw
input through its own learned link; and, with A678's full moving reference and
finite bill, IG1.5's complete native event margins whose declared query-slot act
for each mind is its label output `ℓ_a`, and an output-to-act mapping sending
every `ℓ_a` to the same external label, one event of probability at least
`1 - min(1, ε + Σ rowPrice)` has every mind's actual first native act in its
query window equal to `ℓ_a`, all carrying the common label. -/
@[clause "19.19" 1]
theorem result_19_19_1_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (floor : FloorOnly E)
    {Pending WorldHistory Mark : Type*} [MeasurableSpace Pending] [MeasurableSpace WorldHistory]
    [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    (pending : Ω → Pending) (history : Ω → WorldHistory) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (hp : Measurable pending)
    (hh : Measurable history) (ha : Measurable entry) (hx : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool)
    {H : ℝ≥0} (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hme : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (count : A → Bool → ℕ)
    (margins : ∀ ω ∈ enclosure, ∀ a c,
      EventMargins E R ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H)))
    {Label : Type*} (common : Label) (act : (a : A) → Fin (N a) → Label)
    (ℓ : (a : A) → Fin (N a)) (hcommon : ∀ a, act a (ℓ a) = common)
    (query : A → ℕ) (hquery : ∀ a, query a < count a false)
    (declared : ∀ ω (h : ω ∈ enclosure) a, (margins ω h a false).label (query a) = ℓ a) :
    NativeBinding E pending history entry exit marks entryBefore deadlineClosed ∧
    (∀ ω a (l b j : Fin (N a)) t,
      writer E a ω t (.inl (l, j)) - writer E a ω t (.inl (b, j)) = labelWriter E a ω l b j t) ∧
    (∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ, ∀ a (l b j : Fin (N a)) (t : ℝ≥0), t ≤ T →
      (mindRelation (E.observed.path a t ω) l j - mindRelation (E.observed.path a t ω) b j) -
          (mindRelation (E.observed.path a 0 ω) l j - mindRelation (E.observed.path a 0 ω) b j) =
        ((∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (l, j))) -
          ∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (b, j))) +
        (innovation E k a (.inl (l, j)) ω t - innovation E k a (.inl (b, j)) ω t) ∧
      (|innovation E k a (.inl (l, j)) ω t - innovation E k a (.inl (b, j)) ω t| <
          (mindRelation (E.observed.path a 0 ω) l j - mindRelation (E.observed.path a 0 ω) b j) +
            ((∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (l, j))) -
              ∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (b, j))) →
        mindRelation (E.observed.path a t ω) b j < mindRelation (E.observed.path a t ω) l j)) ∧
    (∀ (C : Type*) [Fintype C] (e ρ : C → ℝ) (W : C → C → ℝ) (x : C → ℝ) (l b : C),
      rawInput e ρ W x l - rawInput e ρ W x b =
        (e l - e b) + (ρ l - ρ b) + ∑ k, (W l k - W b k) * x k) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, CountableScopeRepair.rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ enclosure, ∀ a,
        ∃ t ∈ Icc ((margins ω henc a false).L (query a)) ((margins ω henc a false).U (query a)),
          (E.observed.records H ω a false).val.val (query a) = (t, Sum.inl (ℓ a)) ∧
          act a (ℓ a) = common := by
  refine ⟨native_binding E pending history entry exit marks entryBefore deadlineClosed floor
    hp hh ha hx hm, fun ω a l b j t ↦ writer_difference E a ω l b j t, ?_, ?_, ?_⟩
  · filter_upwards [coordinate_dynamics E, floor_only_push E floor,
      finite_horizon_dynamics E] with ω hdyn hpush hfin T
    obtain ⟨k, hk, -⟩ := hfin T
    refine ⟨k, fun a l b j t ht ↦ ?_⟩
    have h1 := (hdyn k a T hk (.inl (l, j))).2 t ht
    have h2 := (hdyn k a T hk (.inl (b, j))).2 t ht
    have p1 := (hpush a t).1 l j
    have p2 := (hpush a t).1 b j
    have heq : (mindRelation (E.observed.path a t ω) l j - mindRelation (E.observed.path a t ω) b j) -
          (mindRelation (E.observed.path a 0 ω) l j - mindRelation (E.observed.path a 0 ω) b j) =
        ((∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (l, j))) -
          ∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (b, j))) +
        (innovation E k a (.inl (l, j)) ω t - innovation E k a (.inl (b, j)) ω t) := by
      simp only [mindRelation]
      rw [h1, h2, p1, p2]
      ring
    refine ⟨heq, fun hgap ↦ ?_⟩
    have := neg_abs_le (innovation E k a (.inl (l, j)) ω t - innovation E k a (.inl (b, j)) ω t)
    linarith
  · intro C _ e ρ W x l b
    have hs : ∑ k, (W l k - W b k) * x k = ∑ k, W l k * x k - ∑ k, W b k * x k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [rawInput, hs]
    ring
  · obtain ⟨good, hgm, hge, hprob, hlab⟩ := complete_native_labels E R floor τ hτ hd0 hb hL hΔ
      cap hc enclosure hme he budget close count margins
    refine ⟨good, hgm, hge, hprob, fun ω hω ↦ ?_⟩
    obtain ⟨henc, hl, -⟩ := hlab ω hω
    refine ⟨henc, fun a ↦ ?_⟩
    obtain ⟨t, ht, hrec, -⟩ := hl a false (query a) (hquery a)
    rw [declared ω henc a] at hrec
    exact ⟨t, ht, hrec, hcommon a⟩

omit [Finite J] in
/-- 19.19.3; ORDER L708. Let the matching instrument withhold feedback until the
query is complete: through the completion time `Hq`, the world's emission to mind
`a` reads each partner's acts only before the query start `S` (its own acts in
full). Then on every sample: (i) everything `a` receives through `Hq` is the
emission on a past in which every partner's current response is erased (or
replaced by anything agreeing before `S`) — the strict-past received record carries
no unobserved current partner response; (ii) almost surely `a`'s whole state path,
every learned link and value, and both native clock records through `Hq` are the
unique solution of `a`'s own received frame: its own entering state, carried
release and pulses, its own original innovations and that received input; and
(iii) any later return, such as a deferred matching reward, leaves the submitted
record through `Hq` unchanged. So the shared-label route learns nothing from an
unobserved current partner response. -/
@[clause "19.19" 3]
theorem result_19_19_3_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (floor : FloorOnly E)
    (a : A) (S Hq : ℝ≥0)
    (withheld : ∀ t : ℝ≥0, t ≤ Hq → ∀ past past' : (b : A) → FiniteActionHistory (Fin (N b)),
      past a = past' a → (∀ b, b ≠ a → actionPast S (past b) = actionPast S (past' b)) → ∀ ω,
        E.receipts.emit t past ω a = E.receipts.emit t past' ω a) :
    (∀ t : ℝ≥0, t ≤ Hq → ∀ ω (alt : (b : A) → FiniteActionHistory (Fin (N b))),
      alt a = actionPast t (E.observed.records Hq ω a false).val →
      (∀ b, b ≠ a → actionPast S (alt b) =
        actionPast S (actionPast t (E.observed.records Hq ω b false).val)) →
      E.observed.input t ω a = E.receipts.emit t alt ω a) ∧
    (∀ t : ℝ≥0, t ≤ Hq → ∀ ω, E.observed.input t ω a = E.receipts.emit t
      (Function.update (fun b ↦ actionPast S (actionPast t (E.observed.records Hq ω b false).val))
        a (actionPast t (E.observed.records Hq ω a false).val)) ω a) ∧
    (∀ᵐ ω ∂μ, ∃ F : ReceivedFrame Hq (N a) (n a) (V a) (Λ a),
      F.member.data = (E.observed.member a).drift ∧
      F.member.start.val = E.observed.path a 0 ω ∧
      F.release = E.observed.release a ω ∧ F.pulse = E.observed.pulseRemaining a ω ∧
      (∀ t, F.input t = E.observed.input t.toNNReal ω a) ∧
      (∀ t c, F.member.driver t c =
        CountableScopeRepair.CompleteProjection.coordinateInnovation E a c ⟨t, t.property.1⟩ ω) ∧
      ∀ x h, F.Solution x h →
        (∀ t, (x t).val = E.observed.path a ⟨t, t.property.1⟩ ω) ∧ h = E.observed.records Hq ω a) ∧
    (∀ T : ℝ≥0, Hq ≤ T → ∀ ω,
      E.observed.records Hq ω a = cutClocks Hq (E.observed.records T ω a)) := by
  have hcausal := (native_binding E (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ 0) (fun _ ↦ ⊤)
    (fun _ ↦ ()) false false floor measurable_const measurable_const measurable_const
    measurable_const measurable_const).causal
  have hi : ∀ t : ℝ≥0, t ≤ Hq → ∀ ω (alt : (b : A) → FiniteActionHistory (Fin (N b))),
      alt a = actionPast t (E.observed.records Hq ω a false).val →
      (∀ b, b ≠ a → actionPast S (alt b) =
        actionPast S (actionPast t (E.observed.records Hq ω b false).val)) →
      E.observed.input t ω a = E.receipts.emit t alt ω a := by
    intro t ht ω alt hself hpart
    rw [hcausal t Hq ht ω]
    exact withheld t ht _ alt hself.symm (fun b hb ↦ (hpart b hb).symm) ω
  refine ⟨hi, fun t ht ω ↦ hi t ht ω _ (by simp) (fun b hb ↦ ?_), ?_,
    fun T hT ω ↦ E.records_restrict hT ω a⟩
  · simp only [Function.update_of_ne hb, actionPast_comp, ← min_assoc, min_self]
  · filter_upwards [native_received_frame E floor a Hq] with ω hω
    obtain ⟨F, x, h1, h2, h3, h4, h5, h6, h7, hsol⟩ := hω
    refine ⟨F, h1, h2, h3, h4, h5, h6, fun y k hy ↦ ?_⟩
    obtain ⟨hxy, hk⟩ := F.unique y x k _ hy hsol
    exact ⟨fun t ↦ by rw [hxy]; exact h7 t, hk⟩

end
end MindFormal.A705SupportChoices
