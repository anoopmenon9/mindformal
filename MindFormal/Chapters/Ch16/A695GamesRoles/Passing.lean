import MindTag
import MindFormal.Run.A695GamesRoles.Passing

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open Filter Topology Page
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : X → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (D : ∀ x, FiniteComparison (E x) H)
  (a : A) (port : Fin (N a)) (slot : ∀ x, Fin ((D x).count a false))

/-- 19.20.1, IG3.1--IG3.2, L697. The supplied complete conditional
node starts and their actual native continuations retain the received
continuation rewards, strict-past labels and all transformed TD writers.
The favorable start set has uniformly checked complete pass races and
their original-row failure budgets. Actual pass frequency is a conclusion
from those races, then integration gives the start-mass times survival
bound. The separate full III identity includes all kinds/rates, traces,
forecast subtraction and original innovations, without centering them.
The continuation consistency and input conditions belong to the supplied
actual conditional starts, not a freely chosen cooperative opponent. -/
@[clause "19.20" 1]
theorem result_19_20_1_L697 (floor : ∀ x, FloorOnly (E x))
    (π : Measure X) [IsProbabilityMeasure π] (S : Set X) (hS : MeasurableSet S)
    (hq : Measurable (nativePassProbability E D a port slot))
    {ε : ℝ} (budget : ∀ x ∈ S, (D x).error ≤ ε)
    (passLabel : ∀ x ∈ S, ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val=port) :
    (π.real S*(1-ε) ≤ ∫ x, nativePassProbability E D a port slot x ∂π) ∧
    (1/2 < π.real S*(1-ε) →
      1/2 < ∫ x, nativePassProbability E D a port slot x ∂π) ∧
    (∀ x (b : A) (ell : V b → Fin (n b) → ℝ) (i j : Fin (N b)),
      ∀ᵐ ω ∂μ, ∀ T : ℝ, 0 ≤ T →
      A630GameLearning.nativeSigned (E x) b ell i j T ω-
        A630GameLearning.nativeSigned (E x) b ell i j 0 ω =
      (∫ t in (0:ℝ)..T, A630GameLearning.nativeCreditWriter (E x) b ell i j t ω)+
        A630GameLearning.nativeCreditInnovation (E x) b ell i j T.toNNReal ω) := by
  have h := native_passing E D a port slot floor π S hS hq budget passLabel
  exact ⟨h,fun hs ↦ hs.trans_le h,
    fun x b ell i j ↦ A630GameLearning.native_credit_identity (E x) (floor x) b ell i j⟩

/-- 19.20.5, L697. The supplied full encounter invariant law is
actually approached in TV. Its positive actual node mass yields the
corresponding node-conditioned limit. A strict limiting start-mass times
certified survival margin is propagated through the same native conditional
continuations, giving stationary and sufficiently late passing majorities.
No existence or attraction theorem, separately chosen invariant opponent,
or infinite-time use of one finite comparison error is asserted. -/
@[clause "19.20" 5]
theorem result_19_20_5_L697 (floor : ∀ x, FloorOnly (E x))
    (laws : ℕ → Measure X) [∀ j, IsProbabilityMeasure (laws j)]
    (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X X) [IsMarkovKernel K] (invariant : K ∘ₘ π=π)
    (approach : Tendsto (fun j ↦ totalVariation (laws j) π) atTop (𝓝 0))
    (node S : Set X) (hn : MeasurableSet node) (hS : MeasurableSet S)
    (visit : 0 < π.real node) (hq : Measurable (nativePassProbability E D a port slot))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (budget : ∀ x ∈ S, (D x).error ≤ ε)
    (passLabel : ∀ x ∈ S, ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val=port)
    (strict : 1/2 < (cond π node).real S*(1-ε)) :
    K ∘ₘ π=π ∧
    Tendsto (fun j ↦ totalVariation (cond (laws j) node) (cond π node)) atTop (𝓝 0) ∧
    (1/2 < ∫ x, nativePassProbability E D a port slot x ∂cond π node) ∧
    ∀ᶠ j in atTop, 0 < (laws j).real node ∧
      1/2 < ∫ x, nativePassProbability E D a port slot x ∂cond (laws j) node :=
  stationary_passing E D a port slot floor laws π K invariant approach node S hn hS
    visit hq hε hε1 budget passLabel strict

end
end MindFormal.A695GamesRoles
