import MindFormal.Chapters.Ch14.GroupsTrade.FiniteOwner
import MindFormal.Run.SparseAgreement.FirstHit
import MindFormal.Example.SparseAgreement.Harmonic
import MindTag
set_option linter.style.header false
set_option maxSynthPendingDepth 8

namespace MindFormal
noncomputable section
open GroupsWorld SparseAgreement MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N n : Bool → ℕ} {V Λ : Bool → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

/-- 17.18.2 (TR1.1–2). P: E is an arbitrary admitted heterogeneous
two-trader native experiment, by either the primitive construction or the
separate complete-equation/normal-reflection route, on its own countable
square-summable original Brownian ground, with state-dependent loading and
all I–V writers and actual returned histories. P is its one-good protocol.
H: m is the finite endpoint; C supplies entry-measurable certified survivors,
actual offer-kernel lower hazards p in [0,1], affordable represented native
first-act margins, and reverse barriers through that endpoint. Its failure
events accumulate; hf prices their union through m by epsilon. These are
the printed certificate hypotheses, not an assumed final owner. C: actual
wrong ownership has mass at most the product plus epsilon, charged once.
No independence or conditioning on future certificate validity is used;
no whole-run conclusion is inferred from this finite allowance. -/
@[clause "17.18" 2]
theorem result_17_18_clause_2_L536
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (m : ℕ) (p : ℕ → ℝ)
    (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p)
    {epsilon : ℝ} (hf : μ.real (C.failed m) ≤ epsilon) :
    μ.real {ω | P.owner m ω ≠ true} ≤ survivalProduct p m + epsilon :=
  C.transfer_bound hf

/-- 17.18.4. P: E and E' are arbitrary native experiments on their
possibly different original grounds, retaining heterogeneous complete I–V
dynamics, countable original sources, state-dependent loadings, normal
reflection and actual received returns. P and P' are their actual one-good
protocols with common target true. H: C gives affordable native opportunities,
entry-measurable survivor-conditioned lower bounds p and accumulated finite
protection through m. C' supplies the other arm's reverse barriers. hi starts
that arm at the target; ho/ho' make the final owners measurable. hf/hf' pay
each arm's accumulated failure once, separately. C: TV of actual final-owner
laws is at most min(1, product + epsilon + epsilon'). Numerical banks, prices,
payments and mental histories need not agree. No comparison coupling,
exhaustive offers or whole-run validity is added. -/
@[clause "17.18" 4]
theorem result_17_18_clause_4_L536
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
    {B' : J → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (E' : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (P : NativeTradeProtocol E.observed) (P' : NativeTradeProtocol E'.observed)
    (m : ℕ) (p : ℕ → ℝ)
    (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p)
    (C' : P'.FiniteProtection m)
    (hi : ∀ ω, (P'.initial ω).owner = true)
    (ho : Measurable (P.owner m)) (ho' : Measurable (P'.owner m))
    {epsilon epsilon' : ℝ} (hf : μ.real (C.failed m) ≤ epsilon)
    (hf' : μ'.real (C'.failed m) ≤ epsilon') :
    Page.totalVariation (μ.map (P.owner m)) (μ'.map (P'.owner m)) ≤
      min 1 (survivalProduct p m + epsilon + epsilon') :=
  (GroupsTrade.finite_native_owner_comparison E E' P P' m p C C' hi ho ho' hf hf').2.2

/-- 17.18.5. P: E/P retain the full admitted native two-trader
scope and original ground. H: C is one compatible family of the printed
finite opportunity/execution/reverse certificates for the complete run,
with one accumulated failure sequence. The deterministic hazards p lie in
[0,1] by these certificates. hdiv says their partial sums diverge, or one
hazard equals one. C: their survival product tends to zero; almost every
path on which certificates never fail eventually reaches and permanently
retains target true. No future survival is conditioned on. This conclusion
does not assert that the never-failing event has mass one, or extend any
finite-horizon failure allowance to infinity. -/
@[clause "17.18" 5]
theorem result_17_18_clause_5_L536
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (p : ℕ → ℝ)
    (C : WholeOpportunities (X := X) (Mark := Mark) P p)
    (hdiv : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, p k) atTop atTop ∨ ∃ k, p k = 1) :
    Tendsto (survivalProduct p) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, ω ∈ C.neverFails → ∃ k, ∀ j ≥ k, P.owner j ω = true) := by
  have hp (k : ℕ) : 0 ≤ p k ∧ p k ≤ 1 :=
    (C.finite (k + 1)).hazard_range k (Nat.lt_succ_self k)
  have hz : Tendsto (survivalProduct p) atTop (𝓝 0) := hdiv.elim
    (survivalProduct_tendsto_zero_of_sum hp) survivalProduct_tendsto_zero_of_one
  exact ⟨hz, C.eventual_retention hz⟩

/-- 17.18.6. P: E/P are the actual full native experiment/protocol,
with no independence, finite-source, constant-gain or fresh-world restriction.
H: p is a constant in (0,1]; C supplies compatible native opportunities and
reverse protection for every block. hwhole makes the union of all failure
events null: this is a whole-run hypothesis, not a small finite error.
hS makes the actual first-transfer survivor events measurable. C: the untruncated extended first-hit
waiting expectation is at most 1/p blocks, and the event of infinite wait
is null. extendedWait sums actual first-survivor indicators over every
settlement prefix within each block, including a same-block reversal; it equals the
first hit index on a finite hit and infinity on never-hit paths. Thus null
never-hit paths are retained in the random variable and in the integral.
No claim about the mean follows merely from finite-horizon certification. -/
@[clause "17.18" 6]
theorem result_17_18_clause_6_L536
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (C : WholeOpportunities (X := X) (Mark := Mark) P (fun _ ↦ p))
    (hS : ∀ m, MeasurableSet (nativeFirstSurvivors P m))
    (hwhole : μ (⋃ m, C.failed m) = 0) :
    (∫⁻ ω, extendedWait (nativeFirstSurvivors P) ω ∂μ) ≤ ENNReal.ofReal (1 / p) ∧
      μ {ω | extendedWait (nativeFirstSurvivors P) ω = ⊤} = 0 := by
  have hb (m : ℕ) : μ.real (nativeFirstSurvivors P m) ≤ (1 - p) ^ m := by
    simpa only [survivalProduct, Finset.prod_const, Finset.card_range] using
      native_first_survival_bound C hwhole m
  refine ⟨mean_wait_le_geometric hS hp hp1 hb, ?_⟩
  have hz : Tendsto (survivalProduct (fun _ ↦ p)) atTop (𝓝 0) := by
    apply (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hp1) (show 1 - p < 1 by linarith)).congr
    intro m
    simp [survivalProduct]
  have hn := intersection_zero_of_product_bound (native_first_survival_bound C hwhole) hz
  have he : {ω | extendedWait (nativeFirstSurvivors P) ω = ⊤} =
      ⋂ m, nativeFirstSurvivors P m := by
    ext ω
    simp only [mem_ofPred_eq, extendedWait_eq_top_iff (nativeFirstSurvivors_antitone P), mem_iInter]
  rw [he]
  exact hn

/-- 17.18.7 (TR1.3). P: E/P are an arbitrary actual native experiment
and its one-good protocol, including full noisy intervening learning and
received returns. H: hS makes the actual first-transfer survivor events measurable;
hi starts at the lower owner false. No execution or retention assumption
is needed for this first-hit identity. populationHazard is the actual mass
of first hits divided by the selected population still waiting, set to zero
after survival mass vanishes. Every native settlement prefix is tested,
including arrival and reversal within one block. C: every finite survival mass equals its exact
hazard product, and the never-hit event is null iff the extended sum of
-log(1-h) is infinite. A hazard one contributes infinity; later hazards on
zero survival are irrelevant. First hit is distinct from final retention.
The constructed harmonic counting law has actual hazards 1/(j+1), j≥1,
survival 1/(m+1), finite first hit on every outcome and infinite untruncated
mean. This explicit counting corner is not a fresh-trader hazard evaluation
or a native blank-state acquisition assertion. -/
@[clause "17.18" 7]
theorem result_17_18_clause_7_L536
    (E : NativeExperiment (A := Bool) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (P : NativeTradeProtocol E.observed) (hS : ∀ m, MeasurableSet (nativeFirstSurvivors P m))
    (hi : ∀ ω, (P.initial ω).owner = false) :
    (∀ m, μ.real (nativeFirstSurvivors P m) =
      survivalProduct (populationHazard μ (nativeFirstSurvivors P)) m) ∧
    (μ (⋂ m, nativeFirstSurvivors P m) = 0 ↔
      ∑' k, logHazard (populationHazard μ (nativeFirstSurvivors P) k) = ⊤) ∧
    (∀ k, populationHazard harmonicLaw.toMeasure harmonicSurvivors k = harmonicHazard k) ∧
    (∀ m, harmonicLaw.toMeasure.real (harmonicSurvivors m) = 1 / ((m : ℝ) + 1)) ∧
    harmonicLaw.toMeasure (⋂ m, harmonicSurvivors m) = 0 ∧
    (∫⁻ k, extendedWait harmonicSurvivors k ∂harmonicLaw.toMeasure) = ⊤ ∧
    (∀ k, extendedWait harmonicSurvivors k = (k + 1 : ℕ)) := by
  have hmass : μ.real (nativeFirstSurvivors P 0) = 1 := by
    rw [nativeFirstSurvivors_zero P hi, probReal_univ]
  exact ⟨population_survival_product hS (nativeFirstSurvivors_antitone P) hmass,
    population_first_hit_criterion hS (nativeFirstSurvivors_antitone P) hmass,
    harmonic_actual_hazard, harmonic_survival_mass, harmonic_almost_sure_infinite_mean⟩

end
end MindFormal
