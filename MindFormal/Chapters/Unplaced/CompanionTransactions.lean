import MindFormal.Chapters.Unplaced.CompanionTransactions.Coefficients
import MindFormal.Chapters.Unplaced.CompanionTransactions.Comparisons
import MindFormal.Chapters.Unplaced.CompanionTransactions.Evolution
import MindFormal.Chapters.Unplaced.CompanionTransactions.FirstCrossing
import MindFormal.Chapters.Unplaced.CompanionTransactions.FocusPersistence
import MindFormal.Chapters.Unplaced.CompanionTransactions.Graph
import MindFormal.Chapters.Unplaced.CompanionTransactions.Interface
import MindFormal.Chapters.Unplaced.CompanionTransactions.MarkovQuotient
import MindFormal.Chapters.Unplaced.CompanionTransactions.NativeCountercases
import MindFormal.Chapters.Unplaced.CompanionTransactions.RehearsalReturn
import MindFormal.Chapters.Unplaced.CompanionTransactions.TubeInvariance
import MindFormal.Chapters.Unplaced.CompanionTransactions.ValueContrast
import MindFormal.Chapters.Unplaced.CompanionTransactions.ZeroSurprise
import MindFormal.Example.CompanionTransactions.KernelWitness.FairKernel
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory KernelWitness
open scoped NNReal ENNReal

/-- 17.1.6. The declared two-content, two-value member with three fixed
positive original Brownian loadings realizes the exact homogeneous flag
kernel and integer-deadline acceptance law. The flag retains the ACTUAL
first native V record, while all hidden physical coordinates and clocks
continue. Only primitive revealed fresh fair coins are supplied: no native
event, state decoder, transition law or acceptance probability is assumed.
The same physical member with all failed coins has zero acceptance. -/
@[clause "17.1" 6]
theorem result_17_1_6
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (C : FairCoins G) :
    InstanceAdmission (mind P) ∧
    (∀ z : InstanceArguments 2 2 Unit Unit,
      (∀ i, 0 < (mind P).amplitude z (.inr (.inl i)) 0) ∧
      (∀ i j, 0 < (mind P).amplitude z (.inl (i,j)) 1) ∧
      (∀ i b t, 0 < (mind P).amplitude z (.inr (.inr (.inl (i,b,t)))) 2)) ∧
    (fairFlagKernel false false = 1/2 ∧ fairFlagKernel false true = 1/2 ∧
      fairFlagKernel true false = 0 ∧ fairFlagKernel true true = 1) ∧
    FiniteMarkovCertificate G.μ (integerPast G.filtration)
      (nativeFlag P G hG C.toRevealedCoins) fairFlagKernel ∧
    (∀ n ω, nativeFlag P G hG C.toRevealedCoins n ω = true ↔
      ∃ t : ℝ, (global P G hG (coinWorld P G C.toRevealedCoins) ω).finiteEvent n false 0 =
        some (t,0)) ∧
    (∀ n ω, nativeFlag P G hG C.toRevealedCoins n ω = true →
      nativeFlag P G hG C.toRevealedCoins (n+1) ω = true) ∧
    (∀ᵐ ω ∂G.μ, ∀ n : ℕ,
      nativeFlag P G hG C.toRevealedCoins n ω = prefixFlag C.bit n ω) ∧
    (∀ n : ℕ, G.μ.real {ω | nativeFlag P G hG C.toRevealedCoins n ω = true} =
      1-(1/2 : ℝ)^n) ∧
    (∀ᵐ ω ∂G.μ,
      (∀ t : ℝ, (global P G hG (coinWorld P G (failedCoins G)) ω).input t = 0) ∧
        ∀ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = false) ∧
    G.μ {ω | ∃ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = true} = 0 := by
  exact ⟨admission P,original_loading_positive P,fairFlagKernel_entries,
    native_certificate P G hG C,nativeFlag_retains P G hG C.toRevealedCoins,
    nativeFlag_absorbs P G hG C.toRevealedCoins,
    ae_nativeFlag_prefix P G hG C.toRevealedCoins,native_probability P G hG C,
    (all_failure_control P G hG).1,(all_failure_control P G hG).2⟩

end
end MindFormal.CompanionTransactions
