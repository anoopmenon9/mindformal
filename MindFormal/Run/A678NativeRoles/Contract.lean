import MindFormal.Run.A678NativeRoles.Stationary
import MindFormal.Run.A678NativeRoles.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open A674GeneralNoise A617Market Set
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators

variable {Ω Ω' A J J' X : Type*}
  [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
  {B' : J' → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB')

/-- MY1.2, with actual finite returns and actual preparation laws. -/
def FiniteIdentity
    (q : ℕ → Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (q' : ℕ → Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (S : ℕ → PrimaryReturn A N n V Λ) (K : ℕ) : Prop :=
  let P := fun j ↦ scoredTransition E (q j) (S j)
  let Q := fun j ↦ scoredTransition E' (q' j) (S j)
  let g := fun j ↦ expectedReturn E (q j) (S j)
  let h := fun j ↦ expectedReturn E' (q' j) (S j)
  actualTotal E' q' S K - actualTotal E q S K =
    ((∫ x, FinitePerformance.value P g K 0 x ∂enteringLaw (q' 0) (μ := μ')) -
      (∫ x, FinitePerformance.value P g K 0 x ∂enteringLaw (q 0) (μ := μ))) +
    ∑ j ∈ Finset.range K, ∫ x, FinitePerformance.correction P Q g h K j x
      ∂enteringLaw (q' j) (μ := μ')

/-- MY1.3, together with the constructed bounded centered Poisson solution.
All three numerator terms and the free denominator remain explicit. -/
def StationaryIdentity
    (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (p' : Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (S : PrimaryReturn A N n V Λ) (π π' : Measure X) : Prop :=
  let G := scoreRow E p S
  let G' := scoreRow E' p' S
  let w := freeRow E p S
  let w' := freeRow E' p' S
  let q := KernelPoisson.freeRatio π G w
  let H := KernelPoisson.solution (scoredTransition E p S) (fun x ↦ G x - q * w x)
  (Measurable H ∧ (∃ C, ∀ x, ‖H x‖ ≤ C) ∧ (∫ x, H x ∂π) = 0 ∧
    ∀ x, H x - (∫ y, H y ∂scoredTransition E p S x) = G x - q * w x) ∧
  settledReturn E' p' S π' - settledReturn E p S π =
    (∫ x, G' x - G x - q * (w' x - w x) +
      ((∫ y, H y ∂scoredTransition E' p' S x) - (∫ y, H y ∂scoredTransition E p S x)) ∂π') /
        (∫ x, w' x ∂π')

/-- Conditional finite-writer expectations, retaining original innovation
means and actual floor pushes. This premise is used only for these writer
expectations, not for the bounded finite-return performance identity. -/
def FiniteWrites : Prop := ∀ (τ : Ω → ℝ≥0) a
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)),
  Integrable (fun ω ↦ E.observed.path a 0 ω c) μ →
  Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) μ →
  Integrable (fun ω ↦ E.observed.push a (τ ω) ω c) μ →
  Integrable (fun ω ↦ coordinateInnovation E a c (τ ω) ω) μ →
  (∫ ω, E.observed.path a (τ ω) ω c ∂μ) - (∫ ω, E.observed.path a 0 ω c ∂μ) =
    (∫ ω, ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure ∂μ) +
      (∫ ω, E.observed.push a (τ ω) ω c ∂μ) +
      (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ)

/-- Full source-specific performance law for supplied native continuations.
The finite branch uses only bounded actual primary scoring and successive
retention. Its identity does not infer Markov sufficiency. On OM1's complete
sufficient retained instrument it is precisely MY1.2. Stationary response
is a separate conditional branch with the printed invariant, mixing and
positive-free-mass holds. No universal restart or existence is asserted. -/
structure PerformanceLaw (floor : FloorOnly E) (floor' : FloorOnly E') : Prop where
  finite : ∀ (q : ℕ → Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (q' : ℕ → Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : ℕ → PrimaryReturn A N n V Λ) (K : ℕ),
    (∀ j < K, ActualReturn E (q j) (S j)) →
    (∀ j < K, ActualReturn E' (q' j) (S j)) →
    (∀ j < K, (q (j+1)).enter =ᵐ[μ] fun ω ↦ (q j).retain ((q j).enter ω, actualRecord E (q j) ω)) →
    (∀ j < K, (q' (j+1)).enter =ᵐ[μ'] fun ω ↦ (q' j).retain ((q' j).enter ω, actualRecord E' (q' j) ω)) →
    FiniteIdentity E E' q q' S K
  conditional : ∀ (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : PrimaryReturn A N n V Λ),
    ActualReturn E p S →
    μ[fun ω ↦ S.raw E (actualRecord E p ω) | MeasurableSpace.comap p.enter inferInstance] =ᵐ[μ]
      fun ω ↦ expectedReturn E p S (p.enter ω)
  conditional' : ∀ (p : Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : PrimaryReturn A N n V Λ),
    ActualReturn E' p S →
    μ'[fun ω ↦ S.raw E' (actualRecord E' p ω) | MeasurableSpace.comap p.enter inferInstance] =ᵐ[μ']
      fun ω ↦ expectedReturn E' p S (p.enter ω)
  commonFinite : ∀ (q : ℕ → Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : ℕ → PrimaryReturn A N n V Λ)
      (ζC ζL : Measure X) [IsProbabilityMeasure ζC] [IsProbabilityMeasure ζL] (K : ℕ),
    let P := fun j ↦ scoredTransition E (q j) (S j)
    let g := fun j ↦ expectedReturn E (q j) (S j)
    FinitePerformance.total (FinitePerformance.propagate P ζL) g K -
      FinitePerformance.total (FinitePerformance.propagate P ζC) g K =
      (∫ x, FinitePerformance.value P g K 0 x ∂ζL) -
        (∫ x, FinitePerformance.value P g K 0 x ∂ζC)
  stationary : ∀
    (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (p' : Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : PrimaryReturn A N n V Λ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞),
    ε ≤ 1 → ε ≠ 0 → ∀ m : ℕ, 0 < m →
    (∀ x, ε • ν ≤ MinorizedInvariant.power (scoredTransition E p S) m x) →
    ∀ (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π'],
    scoredTransition E p S ∘ₘ π = π → scoredTransition E' p' S ∘ₘ π' = π' →
    0 < (∫ x, freeRow E p S x ∂π) → 0 < (∫ x, freeRow E' p' S x ∂π') →
    (∀ᵐ r ∂(scoredKernel E p S ∘ₘ π), ‖S.mark r‖ ≤ S.bound) →
    (∀ᵐ r ∂(scoredKernel E' p' S ∘ₘ π'), ‖S.mark r‖ ≤ S.bound) →
    StationaryIdentity E E' p p' S π π'
  commonStationary : ∀
    (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : PrimaryReturn A N n V Λ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞),
    ε ≤ 1 → ε ≠ 0 → ∀ m : ℕ,
    (∀ x, ε • ν ≤ MinorizedInvariant.power (scoredTransition E p S) m x) →
    ∀ (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π'],
    scoredTransition E p S ∘ₘ π = π → scoredTransition E p S ∘ₘ π' = π' →
    π' = π ∧ settledReturn E p S π' = settledReturn E p S π
  writers : ContinuingWriters E floor
  writers' : ContinuingWriters E' floor'
  finiteWrites : FiniteWrites E
  finiteWrites' : FiniteWrites E'

theorem performance_law (floor : FloorOnly E) (floor' : FloorOnly E') :
    PerformanceLaw (X := X) E E' floor floor' := by
  refine ⟨(fun q q' S K hb hb' hs hs' ↦ finite_difference E q E' q' S K hb hb' hs hs'),
    conditional_return E, conditional_return E',
    common_initial_performance E, ?_, common_stationary E,
    continuing_writers E floor, continuing_writers E' floor', finite_increment E,
    finite_increment E'⟩
  intro p p' S ν hν ε hε hε0 m hm minor π π' hπ hπ' hi hi' hp hp' hb hb'
  exact ⟨return_poisson E p S ν ε hε hε0 m hm minor π hi hp,
    stationary_response E p E' p' S ν ε hε hε0 m hm minor π π' hi hi' hp hp' hb hb'⟩

end
end MindFormal.A678NativeRoles
