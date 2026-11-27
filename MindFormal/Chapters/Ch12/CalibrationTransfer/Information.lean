import MindFormal.Run.CalibrationTransfer.Paired
import MindFormal.Tools.CalibrationTransfer.Information
import MindTag
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal ENNReal

/-- The two specified worlds are genuine pushforwards of one probability
law. The construction, selector independence, conditional fairness and test
posteriors are included, rather than just a pair of supplied marginal tables. -/
structure PairTables (μ : ℝ) (hμ : 0 < μ) (hhalf : μ ≤ 1 / 2) : Prop where
  plus_law : ∀ z, ((casePMF μ hμ.le hhalf).map plusCase) z = ENNReal.ofReal (plusWeight μ z)
  minus_law : ∀ z, ((casePMF μ hμ.le hhalf).map minusCase) z = ENNReal.ofReal (minusWeight μ z)
  mixture : 0 ≤ μ / (1 - μ) ∧ μ / (1 - μ) ≤ 1 ∧
    (1 - μ) * (μ / (1 - μ)) / 2 = μ / 2 ∧
    (1 - μ) * (1 - μ / (1 - μ)) / 2 = (1 - 2 * μ) / 2
  fair : ∀ h b, mass (plusWeight μ) (fun z ↦ z.1 = h ∧ z.2.1 = b) =
      (if h then μ else 1 - μ) / 2 ∧
    mass (plusWeight μ) (fun z ↦ z.1 = h ∧ z.2.2 = b) = (if h then μ else 1 - μ) / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = h ∧ z.2.1 = b) = (if h then μ else 1 - μ) / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = h ∧ z.2.2 = b) = (if h then μ else 1 - μ) / 2
  selector : ∀ z s,
    mass (caseWeight μ) (fun c ↦ plusCase c = z ∧ c.2.2.1 = s) = plusWeight μ z / 2 ∧
    mass (caseWeight μ) (fun c ↦ minusCase c = z ∧ c.2.2.1 = s) = minusWeight μ z / 2
  training : ∀ z,
    ((casePMF μ hμ.le hhalf).map (fun c ↦ presented c.2.2.1 (plusCase c))) z =
      ENNReal.ofReal (presentedWeight μ z) ∧
    ((casePMF μ hμ.le hhalf).map (fun c ↦ presented c.2.2.1 (minusCase c))) z =
      ENNReal.ofReal (presentedWeight μ z)
  cell : mass (plusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (plusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) = μ / 2 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) = 0
  posteriors :
    mass (plusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) /
      mass (plusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = 1 ∧
    mass (minusWeight μ) (fun z ↦ z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) /
      mass (minusWeight μ) (fun z ↦ z.2.1 = true ∧ z.2.2 = true) = 0

theorem pair_tables {μ : ℝ} (hμ : 0 < μ) (hhalf : μ ≤ 1 / 2) : PairTables μ hμ hhalf := by
  refine ⟨?_, ?_, minus_mixture hμ hhalf, individual_bits μ,
    selector_independent μ, ?_, test_cell μ, test_posterior hμ⟩
  · intro z
    rw [casePMF_map, plus_marginal]
  · intro z
    rw [casePMF_map, minus_marginal]
  · intro z
    have hp : ((casePMF μ hμ.le hhalf).map
        (fun c ↦ presented c.2.2.1 (plusCase c))) z = ENNReal.ofReal (presentedWeight μ z) := by
      rw [casePMF_map, presented_marginal]
    refine ⟨hp, ?_⟩
    simpa only [presented_equal] using hp

variable {Ω A J Seed : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (response : (ℕ → PresentedCase) → Seed → Ω)

/-- 15.18.5; L582. P: every 0<mu<=1/2; the printed same admissible
response kernel/program, supplied complete original-noise native history,
and a common original seed, with no hidden joint-bit feedback. H: the
explicit plus/minus PMFs and infinitely fresh cases, including the independent
selector, are constructed here. The response's only data argument is the
entire presented stream; acts and causal deliveries are part of its native
output. C: the complete single-bit/outcome training laws agree, both bits
are fair conditional on either outcome, the full histories and native
original drivers/innovations, gain/values/traces, focus/acts and query reads
agree under the displayed coupling, while pair11 has mass mu/2 and the
posteriors are 1 and 0. Arbitrary common randomized kernels also have the
same full native-sample law. No latest-news sufficiency or history equality
is assumed. No universal native solver is asserted; J is unrestricted. -/
@[clause "15.18" 5]
theorem result_15_18_5_L582 [MeasurableSpace Seed]
    {m : ℝ} (hm : 0 < m) (hh : m ≤ 1 / 2) :
    PairTables m hm hh ∧ NativePair E response ∧
      ∀ (ρ : Measure ((ℕ → CoupledCase) × Seed))
        (K : Kernel ((ℕ → PresentedCase) × Seed) Ω),
        K ∘ₘ ρ.map (fun z ↦ (plusPresented z.1, z.2)) =
          K ∘ₘ ρ.map (fun z ↦ (minusPresented z.1, z.2)) :=
  ⟨pair_tables hm hh, native_pair E response, full_kernel_equal⟩

/-- 15.18.6; L582. P: the same constructed rare-outcome pair, common
admissible accessible response and original seed; any probability law on
the coupled fresh cases/seed, any native query x/chi, measurable response,
and epsilon<1/2. H: neither distinguishability nor equality of reports is
a premise: both follow from the explicit private completions and the
response's accessible arguments. C: the native query reports coincide;
their two accuracy events are disjoint, probabilities sum to <=1 and one
is <=1/2. Their extended expected absolute errors sum to >=1 and one is
>=1/2, without a hidden integrability premise. The external constant-half
report attains both expected errors; no native realization of that report
or latest-news sufficiency is asserted. All original-source indices remain
unrestricted. The law may in particular be caseStream.prod seedLaw. -/
@[clause "15.18" 6]
theorem result_15_18_6_L582 [MeasurableSpace Seed]
    {m : ℝ} (hm : 0 < m) (hh : m ≤ 1 / 2)
    (ρ : Measure ((ℕ → CoupledCase) × Seed)) [IsProbabilityMeasure ρ]
    (hr : Measurable fun z : (ℕ → PresentedCase) × Seed ↦ response z.1 z.2)
    (a : A) (χ : ℝ) (t : ℝ≥0) (i : Fin (N a)) {ε : ℝ} (hε : ε < 1 / 2) :
    let R := fun z ↦ likelihood E.observed a χ t (plusSample response z) i
    PairTables m hm hh ∧ NativePair E response ∧
      (∀ z, R z = likelihood E.observed a χ t (minusSample response z) i) ∧
      Disjoint {z | |R z - 1| ≤ ε} {z | |R z| ≤ ε} ∧
      (ρ.real {z | |R z - 1| ≤ ε} + ρ.real {z | |R z| ≤ ε} ≤ 1 ∧
        (ρ.real {z | |R z - 1| ≤ ε} ≤ 1 / 2 ∨ ρ.real {z | |R z| ≤ ε} ≤ 1 / 2)) ∧
      1 ≤ expectedError ρ R 1 + expectedError ρ R 0 ∧
      ((1 / 2 : ℝ≥0∞) ≤ expectedError ρ R 1 ∨ (1 / 2 : ℝ≥0∞) ≤ expectedError ρ R 0) ∧
      (expectedError ρ (fun _ ↦ (1 / 2 : ℝ)) 1 = 1 / 2 ∧
        expectedError ρ (fun _ ↦ (1 / 2 : ℝ)) 0 = 1 / 2) := by
  let R := fun z ↦ likelihood E.observed a χ t (plusSample response z) i
  have hR : Measurable R :=
    (likelihood_measurable E.observed a χ t i).comp (measurable_plusSample response hr)
  exact ⟨pair_tables hm hh, native_pair E response,
    fun z ↦ (native_pair E response).queries z a χ t i, accuracy_disjoint R hε,
    accuracy_probability ρ R hR hε, expected_error_sum ρ R hR,
    expected_error_half ρ R hR, external_half_sharp ρ⟩

end
end MindFormal.CalibrationTransfer
