import MindFormal.Run.CompanionTransactions.Stationarity
import MindFormal.Run.CompanionTransactions.Opportunity
import MindFormal.Tools.CompanionTransactions.MeanFibers
import MindFormal.Run.CompanionTransactions.RejectionWitness
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- 18.2.2. The specified signed two-point mark and a zero mark have
equal means but different distributions. Opposite couplings with the same
individual means give opposite joint welfare products. Two actual native
zero-return runs also have identical rejection labels and different hidden
value anchors; all of their dynamics and original noise remain present. -/
@[clause "18.2" 2]
theorem result_18_2_2 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) (ω : Ω) :
    ((∫ b, signedMark b ∂fairPriceCoin) = 0 ∧
      (∫ b, -signedMark b ∂fairPriceCoin) = 0 ∧
      (∫ _ : Bool, (0 : ℝ) ∂fairPriceCoin) = 0) ∧
    fairPriceCoin.map signedMark ≠ fairPriceCoin.map (fun _ : Bool ↦ (0 : ℝ)) ∧
    ((∫ b, signedMark b * signedMark b ∂fairPriceCoin) = 1 ∧
      (∫ b, signedMark b * (-signedMark b) ∂fairPriceCoin) = -1) ∧
    (∀ H j, (((RejectionWitness.run false G hG ω).native H false).search j).event =
      (((RejectionWitness.run true G hG ω).native H false).search j).event) ∧
    mindValue ((RejectionWitness.run false G hG ω).realPath 0).val 0 0 () = 1 ∧
    mindValue ((RejectionWitness.run true G hG ω).realPath 0).val 0 0 () = 2 := by
  refine ⟨signedMark_means, signedMark_laws, signedMark_joint, ?_,
    (RejectionWitness.retained_differ G hG ω).2.2.2.2.1,
    (RejectionWitness.retained_differ G hG ω).2.2.2.2.2.1⟩
  intro H j
  rw [RejectionWitness.rejected, RejectionWitness.rejected]

/-- 18.5.3. The actual native IV pulse on any admitted physical global
run is serial. Its fixed positive duration and both chronological records
are retained, including half-open endpoints. -/
@[clause "18.5" 3]
theorem result_18_5_3 {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i j : Fin N)
    (hi : G.pulse t i = 1) (hj : G.pulse t j = 1) : i = j :=
  focus_serial (G.native t true) t i j hi hj

/-- 18.6.2. A constant allocation is stationary at every epoch of an
actual positive-loading native run whose declared world carries an ignored
integer counter. The complete physical/clock/world law changes at every
epoch; any homogeneous full-state kernel respecting that counter has no
invariant probability. The mind's sensed ports and equations are fixed. -/
@[clause "18.6" 2]
theorem result_18_6_2 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (κ : Kernel CompanionSocial.DriftingWorld.JointSnapshot
      CompanionSocial.DriftingWorld.JointSnapshot)
    (world : ∀ x, (κ x).map Prod.snd = Measure.dirac (Nat.succ x.2)) :
    (∀ n : ℕ, G.μ.map (fun _ : Ω ↦ ((), n).1) = Measure.dirac ()) ∧
    (∀ n, G.μ.map (CompanionSocial.DriftingWorld.originalSnapshot G hG n) ≠
      G.μ.map (CompanionSocial.DriftingWorld.originalSnapshot G hG (n + 1))) ∧
    ¬ ∃ π : Measure CompanionSocial.DriftingWorld.JointSnapshot,
      IsProbabilityMeasure π ∧ κ ∘ₘ π = π := by
  let : IsProbabilityMeasure G.μ := G.probability
  refine ⟨?_, CompanionSocial.DriftingWorld.native_original_laws_differ G hG,
    CompanionSocial.DriftingWorld.native_kernel_no_invariant κ world⟩
  intro n
  simp only [Measure.map_const, measure_univ, one_smul]

/-- 18.6.3. Stationarity is invariance on the complete sufficient state,
and therefore implies every measurable allocation marginal is unchanged.
For explicitly time-indexed kernels the full consistent marginal family
propagates instead. No closure of the allocation read is inferred. -/
@[clause "18.6" 3]
theorem result_18_6_3 {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
    (P : Kernel S S) (μ : Measure S) (allocation : S → R)
    (inhomogeneous : ℕ → Kernel S S) (marginal : ℕ → Measure S)
    (consistent : ∀ n, inhomogeneous n ∘ₘ marginal n = marginal (n + 1)) :
    ((∀ n, iteratedHistoryLaw μ (fun _ ↦ P) n = μ) ↔ P ∘ₘ μ = μ) ∧
    (P ∘ₘ μ = μ → (P ∘ₘ μ).map allocation = μ.map allocation) ∧
    (∀ n, iteratedHistoryLaw (marginal 0) inhomogeneous n = marginal n) :=
  ⟨stationary_history P μ, fun h ↦ congrArg (fun η : Measure S ↦ η.map allocation) h,
    indexed_history inhomogeneous marginal consistent⟩

section Opportunity
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)

/-- 18.5.1. A permitted opportunity is precisely an implemented actual
native continuation in the declared protocol family. Every such
implementation has the same fixed mind, including its original ports. -/
@[clause "18.5" 1]
theorem result_18_5_1
    (member : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
    (allowed : Set (FixedContinuation hB member))
    (test : FixedContinuation hB member → Prop) :
    ((∃ E : Opportunity hB allowed, test E.val) ↔ ∃ E ∈ allowed, test E) ∧
    (∀ E : Opportunity hB allowed, E.val.val.observed.member = member) := by
  constructor
  · constructor
    · rintro ⟨E, ht⟩
      exact ⟨E.val, E.property, ht⟩
    · rintro ⟨E, hE, ht⟩
      exact ⟨⟨E, hE⟩, ht⟩
  · intro E
    exact E.val.property
end Opportunity

end
end MindFormal.CompanionTransactions
