import MindFormal.Run.RefusalRoutes.Native
import MindFormal.Run.AgreementClosure.Finite
import MindFormal.Example.RefusalRoutes.Counterfamily
import MindTag
set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open GroupsWorld RefusalRoutes AgreementClosure MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N n : Bool → ℕ} {V Λ : Bool → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

/-- 17.9.1. P: E is any admitted complete native two-trader experiment,
including the given-equation route with countably many correlated original
sources and state-dependent rows. Its I–V/D4 dynamics, normal pushes, clocks
and causal returns are retained. H: first/next describe actual measurable
rounds; enter is the entering history, c codes the actual raw inputs, and
refusal is a measurable subset of the COMPLETE post-response context, of
positive mass. C: the actual two-round law composes with the actual next
kernel; the selected context law is normalized; its next-acceptance read
is exactly the conditional joint probability. The context includes all
first-round paths, pushes, inputs and both clock records, not just a label.
No reset, independent-trader or finite-original-source assumption occurs. -/
@[clause "17.9" 1]
theorem result_17_9_clause_1_L558
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {refusal : Set (X × OfferRecord Bool N n V Λ Mark)} (hr : MeasurableSet refusal)
    (hp : 0 < μ.real ((first.context E.observed enter) ⁻¹' refusal))
    {accept : Set (OfferRecord Bool N n V Λ Mark)} (ha : MeasurableSet accept) :
    (μ.map (first.context E.observed enter)) ⊗ₘ
        (next.kernel E.observed c (first.context E.observed enter)) =
      μ.map (fun ω ↦ (first.context E.observed enter ω, next.record E.observed ω)) ∧
    IsProbabilityMeasure (selectedLaw μ (first.context E.observed enter) refusal) ∧
    (∫ x, (next.kernel E.observed c (first.context E.observed enter) x).real accept
        ∂selectedLaw μ (first.context E.observed enter) refusal) =
      μ.real (((first.context E.observed enter) ⁻¹' refusal) ∩
        ((next.record E.observed) ⁻¹' accept)) /
        μ.real ((first.context E.observed enter) ⁻¹' refusal) :=
  ⟨next.two_round_law E.observed c first he,
    selectedLaw_probability (first.measurable_context E.observed he) hr hp,
    next.selected_acceptance E.observed c (first.measurable_context E.observed he) hr ha⟩

/-- 17.9.2 (TX4.1). P: the same complete native process and actual full
post-response context as 17.9.1. H: refusal has positive mass; K0 is the
declared matched alternative continuation kernel on this SAME context
space and record space. It specifies the baseline at every context, not a
restart at an earlier mind. Both kernels are probability kernels, so their
acceptance reads are measurable and integrable under the original and
selected laws. C: actual conditional next acceptance minus the matched
baseline splits into selection plus continuation difference. All actual
prior writing is already in the context law; no zero-write inference is
made from a refusal label or from zero receiver prediction error. -/
@[clause "17.9" 2]
theorem result_17_9_clause_2_L558
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {refusal : Set (X × OfferRecord Bool N n V Λ Mark)} (hr : MeasurableSet refusal)
    (hp : 0 < μ.real ((first.context E.observed enter) ⁻¹' refusal))
    (K0 : Kernel (X × OfferRecord Bool N n V Λ Mark) (OfferRecord Bool N n V Λ Mark))
    [IsMarkovKernel K0]
    {accept : Set (OfferRecord Bool N n V Λ Mark)} (ha : MeasurableSet accept) :
    μ.real (((first.context E.observed enter) ⁻¹' refusal) ∩
        ((next.record E.observed) ⁻¹' accept)) /
        μ.real ((first.context E.observed enter) ⁻¹' refusal) -
      (∫ x, (K0 x).real accept ∂μ.map (first.context E.observed enter)) =
    ((∫ x, (K0 x).real accept ∂selectedLaw μ (first.context E.observed enter) refusal) -
      (∫ x, (K0 x).real accept ∂μ.map (first.context E.observed enter))) +
    (∫ x, (next.kernel E.observed c (first.context E.observed enter) x).real accept -
      (K0 x).real accept ∂selectedLaw μ (first.context E.observed enter) refusal) := by
  let ctx := first.context E.observed enter
  let K := next.kernel E.observed c ctx
  have : IsProbabilityMeasure (selectedLaw μ ctx refusal) :=
    selectedLaw_probability (first.measurable_context E.observed he) hr hp
  have : IsMarkovKernel K := next.kernel_probability E.observed c ctx
  have integrable_read (L : Kernel (X × OfferRecord Bool N n V Λ Mark)
      (OfferRecord Bool N n V Λ Mark)) [IsMarkovKernel L] :
      Integrable (fun x ↦ (L x).real accept) (selectedLaw μ ctx refusal) := by
    apply Integrable.of_bound
      (ENNReal.measurable_toReal.comp (L.measurable_coe ha)).aestronglyMeasurable 1
    exact .of_forall fun x ↦ by
      change ‖(L x).real accept‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  rw [← next.selected_acceptance E.observed c
    (first.measurable_context E.observed he) hr ha]
  exact selection_continuation _ _ _ _ (integrable_read K) (integrable_read K0)

/-- 17.9.3. P: two arbitrary admitted native experiments and their actual
finite one-good protocols, on possibly different original grounds. H: in
each arm, every received reverse offer has a preserved native guard/race
barrier, and every certified initial non-target branch reaches an affordable
represented bilateral native race opportunity. There are no failed paths
in this exact comparison. C: actual ledger execution sends both assignments
to target true and hence gives the same final owner. Prices, cash, minds,
returns and histories may differ; neither exhaustive coverage of all prices
nor a fixed quasilinear representation is added. -/
@[clause "17.9" 3]
theorem result_17_9_clause_3_L558
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB' : BrownianFiltration μ' ℱ' B'}
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (E' : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (P : NativeTradeProtocol E.observed) (P' : NativeTradeProtocol E'.observed)
    (m m' : ℕ) (C : FiniteCertificate P m ∅) (C' : FiniteCertificate P' m' ∅) :
    ∀ ω ω', P.owner m ω = true ∧ P'.owner m' ω' = true ∧
      P.owner m ω = P'.owner m' ω' := by
  intro ω ω'
  have h := C.target ω (notMem_empty _)
  have h' := C'.target ω' (notMem_empty _)
  exact ⟨h, h', h.trans h'.symm⟩

/-- 17.9.4 (TX4.3). P: the named protected fixed quasilinear whole-bundle
comparison, with positive money slopes. H: seller/buyer are the represented
good coefficients; cash and price are represented feasible monetary reads.
C: exact seller and buyer gains have mutual strict improvement exactly
between their cutoffs. The open interval is nonempty exactly in the strict
cutoff order, and the same equivalence retains nonnegative price and buyer
affordability. These are comparison statements, not a native learning or
calibration theorem, and do not assert that every beneficial price is offered. -/
@[clause "17.9" 4]
theorem result_17_9_clause_4_L558
    (seller buyer slopeS slopeB cashS cashB price : ℝ)
    (hs : 0 < slopeS) (hb : 0 < slopeB) :
    (slopeS * (cashS + price) - (seller + slopeS * cashS) =
      slopeS * (price - seller / slopeS)) ∧
    (buyer + slopeB * (cashB - price) - slopeB * cashB =
      slopeB * (buyer / slopeB - price)) ∧
    ((0 < slopeS * (cashS + price) - (seller + slopeS * cashS) ∧
      0 < buyer + slopeB * (cashB - price) - slopeB * cashB) ↔
      seller / slopeS < price ∧ price < buyer / slopeB) ∧
    ((∃ p, seller / slopeS < p ∧ p < buyer / slopeB) ↔ seller / slopeS < buyer / slopeB) ∧
    ((0 ≤ price ∧ price ≤ cashB ∧
      0 < slopeS * (cashS + price) - (seller + slopeS * cashS) ∧
      0 < buyer + slopeB * (cashB - price) - slopeB * cashB) ↔
      0 ≤ price ∧ price ≤ cashB ∧ seller / slopeS < price ∧ price < buyer / slopeB) := by
  obtain ⟨h1, h2, h3⟩ := quasilinear_trade seller buyer slopeS slopeB cashS cashB price hs hb
  exact ⟨h1, h2, h3, interval_nonempty _ _, by rw [h3]⟩

omit [StandardBorelSpace Mark] [Nonempty Mark] in
/-- 17.9.5. P: two actual native rounds of an arbitrary complete experiment;
read0/read1 project their records to the specified response marks. H: one
joint coupling with reference marks has mismatch mass at most epsilon,
nonnegative and strictly below reference refusal mass. C: the difference
of conditional next-acceptance ratios is at most the clipped allowance
2 epsilon/(p_ref-epsilon). The same mismatch event controls numerator and
denominator; no separate marginal comparison or uniform rare-refusal bound
is assumed. The actual records retain all intervening writes and returns. -/
@[clause "17.9" 5]
theorem result_17_9_clause_5_L558
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark))
    (read0 read1 : OfferRecord Bool N n V Λ Mark → Bool)
    (reference : Ω → Bool × Bool) {epsilon : ℝ} (he : 0 ≤ epsilon)
    (hm : μ.real {ω | (read0 (first.record E.observed ω),
      read1 (next.record E.observed ω)) ≠ reference ω} ≤ epsilon)
    (hp : epsilon < μ.real {ω | (reference ω).1 = false}) :
    |μ.real {ω | read0 (first.record E.observed ω) = false ∧
        read1 (next.record E.observed ω) = true} /
        μ.real {ω | read0 (first.record E.observed ω) = false} -
      μ.real {ω | (reference ω).1 = false ∧ (reference ω).2 = true} /
        μ.real {ω | (reference ω).1 = false}| ≤
      min 1 (2 * epsilon / (μ.real {ω | (reference ω).1 = false} - epsilon)) :=
  joint_conditional_allowance _ reference he hm hp

/-- 17.9.6 (TX4.4). P: any full native experiment and its actual finite
protocol. H: T supplies branch-uniform conditional first-test failure bounds
on its reached certified incoming histories; the finite native certificate
C supplies actual affordable forward races and reverse guard/race barriers
outside their union. These include both assents, release, competitors and
all intervening writes/returns. C: final wrong-owner mass is at most the
sum of the test bills clipped at one. Each unreached test costs zero.
Tests and traders may be dependent; no final-owner answer is supplied. -/
@[clause "17.9" 6]
theorem result_17_9_clause_6_L558
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (m q : ℕ) (T : FiniteTests μ q)
    (C : FiniteCertificate P m T.failed) :
    μ.real {ω | P.owner m ω ≠ true} ≤ min 1 T.bill ∧
      ∀ j, T.reached j = ∅ → μ.real (T.reached j ∩ T.fault j) = 0 :=
  ⟨C.failure_bound T, T.unreached⟩

/-- 17.9.7 (TX4.4). P: arbitrary complete native experiments and their
actual finite protocols on their respective original grounds. H: each arm
has its own branch-uniform conditional test bill and affordable forward /
reverse native certificate; actual endpoint owners are measurable. C:
derive actual target-owner concentration separately in BOTH arms, then
bound TV of their owner laws by the clipped sum of their bills. The two
minds, payment amounts, histories, offered prices and noises need not agree. -/
@[clause "17.9" 7]
theorem result_17_9_clause_7_L558
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : J → ℝ≥0 → Ω' → ℝ}
    {hB' : BrownianFiltration μ' ℱ' B'}
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (E' : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (P : NativeTradeProtocol E.observed) (P' : NativeTradeProtocol E'.observed)
    (m m' q q' : ℕ) (T : FiniteTests μ q) (T' : FiniteTests μ' q')
    (C : FiniteCertificate P m T.failed) (C' : FiniteCertificate P' m' T'.failed)
    (ho : Measurable (P.owner m)) (ho' : Measurable (P'.owner m')) :
    μ.real {ω | P.owner m ω ≠ true} ≤ min 1 T.bill ∧
    μ'.real {ω | P'.owner m' ω ≠ true} ≤ min 1 T'.bill ∧
    Page.totalVariation (μ.map (P.owner m)) (μ'.map (P'.owner m')) ≤
      min 1 (T.bill + T'.bill) := by
  have h := C.failure_bound T
  have h' := C'.failure_bound T'
  refine ⟨h, h', ?_⟩
  simpa only [zero_add] using actual_owner_totalVariation ho ho' true
    (product := 0) (epsilon := T.bill) (epsilon' := T'.bill)
    (by simpa only [zero_add] using h.trans (min_le_right _ _))
    (h'.trans (min_le_right _ _))

/-- 17.9.8. P: the named fixed ownership-cutoff corner has p1 < p2,
but p1+d1 > p2 and p2+d2 > p1. H: hB is an ordinary completed Brownian
ground for the admitted heterogeneous bounded/floor example, not an assumed
owner or assent process. C: both beneficial intervals are empty; moreover
an ACTUAL complete noisy two-trader continuation and native ledger family
exist in which each initial assignment receives one represented affordable
offer in every block, yet both native-assent tests are blocked by a real
rival mark and the initial owner is retained at every finite endpoint.
Every I–V writer, both clocks, own positive noise, ordinary exposure and
strict-past act costs continue; no nonexistent trade emits ownership/payment
delivery. Thus repeating an offer label supplies no successful native test.
The cutoff formulas are a named comparison corner, not a numerical utility
bank imposed on the evolving native minds. Funding, coverage of a beneficial
native opportunity and execution/protection remain separate conditions. -/
@[clause "17.9" 8]
theorem result_17_9_clause_8_L558
    {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
    [ℱ.IsRightContinuous] (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (p1 p2 d1 d2 : ℝ) (h12 : p1 < p2) (hgap : p2 < p1 + d1)
    (hother : p1 < p2 + d2) :
    (¬ ∃ p, p1 + d1 < p ∧ p < p2) ∧
    (¬ ∃ p, p2 + d2 < p ∧ p < p1) ∧
    ∃ (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true)) (L : r.Regulator),
      Nonempty (∀ a, HSInstanceAdmission ((GroupsTrade.nativeExperiment r L).observed.member a)) ∧
      (∀ᵐ ω ∂μ, ∀ initial m,
        (Counterfamily.protocol r L initial).owner m ω = initial ∧
        (Counterfamily.protocol r L initial).book m ω = [Counterfamily.offered initial m] ∧
        (Counterfamily.offered initial m).price ≤
          ((Counterfamily.protocol r L initial).state m ω).cash (!initial) ∧
        ¬ (Counterfamily.offered initial m).Assents L.observed (m + 1) ω) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → ∀ a,
        r.rawInput t ω a 2 = 1/4 ∧ r.rawInput t ω a 10 = 0 ∧
          r.rawInput t ω a 11 = 1/1000) := by
  have hg := ownership_gap p1 p2 d1 d2 h12 hgap hother
  exact ⟨hg.1, hg.2.1, Counterfamily.exists_native hB hnull⟩

end
end MindFormal
