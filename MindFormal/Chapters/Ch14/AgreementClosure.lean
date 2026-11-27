import MindFormal.Run.AgreementClosure.Finite
import MindFormal.Example.AgreementClosure.Survival
import MindTag
set_option linter.style.header false

namespace MindFormal
noncomputable section
open GroupsWorld AgreementClosure MeasureTheory Set
open scoped NNReal
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N n : Bool → ℕ} {V Λ : Bool → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 17.18.3. P: E is any admitted full native two-trader experiment,
including countably many original sources, singular/correlated state-dependent
rows, all I–V writers, actual normal pushes and causal returned histories;
P is its one-good funded ledger protocol. H: C is the printed finite native
certificate outside failed: actual reverse guard/rival-race inequalities,
and affordable represented forward bilateral races in the actual branch.
C: reverse offers lack bilateral native assent; forward opportunity margins
produce the real two native marks and ledger execution; once the target is
attained it is retained through the endpoint and EVERY subsequent settlement
prefix within a block. No no-reversal or final-owner answer is a field of C,
and no primitive solver or existential witness is a premise. -/
@[clause "17.18" 3]
theorem result_17_18_clause_3_L558
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (m : ℕ) (failed : Set Ω)
    (C : FiniteCertificate P m failed) (ω : Ω) (hf : ω ∉ failed) :
    (∀ k < m, ∀ o ∈ P.book k ω, o.seller = true →
      ¬ o.Assents E.observed (P.cut (k + 1) ω) ω) ∧
    (∀ k < m, ∀ op : TradeTicket.Opportunity E.observed (P.cut (k + 1) ω) ω
        (P.book k ω) (P.state k ω),
      op.offer.Assents E.observed (P.cut (k + 1) ω) ω ∧ P.owner (k + 1) ω = true) ∧
    (∀ i j, i ≤ j → j ≤ m → P.owner i ω = true → P.owner j ω = true) ∧
    (∀ k < m, ∀ before after, P.book k ω = before ++ after →
      (TradeTicket.run E.observed (P.cut (k + 1) ω) ω before (P.state k ω)).owner = true →
      ∀ tail rest, after = tail ++ rest →
        (TradeTicket.run E.observed (P.cut (k + 1) ω) ω tail
          (TradeTicket.run E.observed (P.cut (k + 1) ω) ω before (P.state k ω))).owner = true) := by
  refine ⟨?_, ?_, fun _ _ hij hjm hi ↦ C.retain ω hf hij hjm hi, ?_⟩
  · intro k hk o ho hs
    exact (C.protection ω hf k hk o ho hs).not_assents E.observed _ ω
  · intro k hk op
    exact ⟨op.assents E.observed _ ω, op.executes E.observed _ ω (C.protection ω hf k hk)⟩
  · intro k hk before after hb ht tail rest ha
    exact C.prefix_retention ω hf k hk before after hb ht tail rest ha

/-- 17.18.8. P: an ordinary completed right-continuous Brownian ground for
the admitted heterogeneous bounded/floor example. H: j names one ORIGINAL
Brownian source; the future-increment independence is the ground's, including
independence from all current native histories. No owner, hazard, assent,
execution or survival law is supplied. C: construct full native two-trader
minds, actual reflection/clock records and one all-horizon ledger. Both
native binding standing assents are earned at time zero; a funded represented
agreement executes only when its partner meeting arrives. All I–V writers,
ordinary exposure, own positive noise, subsequent clocks and strictly causal
ownership/payment/cost returns continue. The exact native FIRST-transfer
hazard is 1/(k+2)^2, positive in every block and uniformly on every incoming
history; the survival product is (m+2)/(2(m+1)) and never-transfer mass is
one half. Actual native opportunities execute, with no reverse transfer.
Records/owner events are measurable and compatible across every horizon.
This is a checked finite-source existence witness, not a finite-source
replacement of any universal conditional theorem or a full product-range
primitive constructor. The assents are binding standing contract records;
the evolving minds are never restarted or held fixed between meetings. -/
@[clause "17.18" 8]
theorem result_17_18_clause_8_L558
    {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
    [ℱ.IsRightContinuous] (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (j : ContractPresentation.Coord) :
    ∃ (r : RareNative.Continuation (hB := hB) (j := j)) (L : r.Regulator),
      Nonempty (∀ a, HSInstanceAdmission ((RareNative.experiment r L).observed.member a)) ∧
      (∀ H, Measurable[ℱ H] (L.observed.records H)) ∧
      (∀ S T, S ≤ T → ∀ ω a,
        L.observed.records S ω a = cutClocks S (L.observed.records T ω a)) ∧
      (∀ m, Measurable ((RareNative.protocol r L).owner m) ∧
        MeasurableSet (SparseAgreement.nativeFirstSurvivors (RareNative.protocol r L) m) ∧
        μ.real (SparseAgreement.nativeFirstSurvivors (RareNative.protocol r L) m) =
          (m + 2 : ℝ) / (2 * (m + 1)) ∧
        SparseAgreement.populationHazard μ
          (SparseAgreement.nativeFirstSurvivors (RareNative.protocol r L)) m = rareHazard m ∧
        0 < SparseAgreement.populationHazard μ
          (SparseAgreement.nativeFirstSurvivors (RareNative.protocol r L)) m) ∧
      μ.real (⋂ m, SparseAgreement.nativeFirstSurvivors (RareNative.protocol r L) m) = 1/2 ∧
      (∀ (k : ℕ) (S : Set Ω), MeasurableSet[ℱ (k : ℝ≥0)] S → 0 < μ.real S →
        μ.real (S ∩ meeting B j k) / μ.real S = rareHazard k) ∧
      (∀ᵐ ω ∂μ, ∀ k, ω ∈ meeting B j k →
        Nonempty (TradeTicket.Opportunity L.observed ((k + 1 : ℕ) : ℝ≥0) ω
          ((RareNative.protocol r L).book k ω) ((RareNative.protocol r L).state k ω)) ∧
        (RareNative.protocol r L).owner (k + 1) ω = true) ∧
      (∀ k ω, TradeTicket.NoReverse L.observed ((k + 1 : ℕ) : ℝ≥0) ω
        ((RareNative.protocol r L).book k ω)) ∧
      (∀ ω i k, i ≤ k → (RareNative.protocol r L).owner i ω = true →
        (RareNative.protocol r L).owner k ω = true) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → ∀ a,
        r.rawInput t ω a 2 = 1/4 ∧
        r.rawInput t ω a 10 =
          (if RareNative.metBefore B j t ω then if a then 2/5 else 1/4 else 0) ∧
        r.rawInput t ω a 11 = 1/1000) := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation (RareNative.group hB j) hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  refine ⟨r, L, ⟨(RareNative.experiment r L).admitted⟩, L.observed.measurable_records,
    fun _ _ h _ _ ↦ L.observed.records_prefix h _ _, ?_,
    RareNative.native_never_mass r L, ?_, ?_, RareNative.no_reverse r L,
    fun _ _ _ h hi ↦ RareNative.retain r L _ h hi, RareNative.actual_returns r L⟩
  · intro m
    refine ⟨RareNative.native_owner_measurable hnull r L m,
      RareNative.native_survivors_measurable hnull r L m,
      RareNative.native_survival_mass r L m, RareNative.native_population_hazard r L m, ?_⟩
    rw [RareNative.native_population_hazard r L m]
    exact (rareHazard_range m).1
  · intro k S hS hp
    rw [meeting_on_history hB j k hS]
    exact mul_div_cancel_left₀ _ hp.ne'
  · filter_upwards [r.initial] with ω hi k hm
    have hop := RareNative.opportunity r L k ω hi hm
    exact ⟨hop, hop.elim fun op ↦ op.executes L.observed _ ω (RareNative.no_reverse r L k ω)⟩

end
end MindFormal
