import MindFormal.Example.CompanionTransactions.ZeroSurprise.Witness
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- 18.3.3. A constructed admitted native family has identically zero full
surprise and zero systematic III change although ell^T p is strictly positive
at every time. The original three Brownian sources load every nontrace row;
the signed value innovations cancel in the shared residual through a proved
content/sign symmetry. No zero-surprise event or solved history is supplied. -/
@[clause "18.3" 3]
theorem result_18_3_3 {Ω : Type*} [MeasurableSpace Ω]
    (P : KernelWitness.Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    InstanceAdmission (ZeroSurprise.mind P) ∧
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      assembledResidual (ZeroSurprise.global P G hG ω).data
        ((ZeroSurprise.global P G hG ω).input t)
        ((ZeroSurprise.global P G hG ω).state t) = 0 ∧
      0 < (∑ i, ZeroSurprise.direction i * (ZeroSurprise.mind P).presence
        (mindTrace ((ZeroSurprise.global P G hG ω).state t) i)) ∧
      (∑ i, ZeroSurprise.direction i * assembledDrift (ZeroSurprise.global P G hG ω).data
        ((ZeroSurprise.global P G hG ω).input t) ((ZeroSurprise.global P G hG ω).pulse t)
        ((ZeroSurprise.global P G hG ω).state t) (.inr (.inr (.inl (i,0,()))))) = 0 ∧
      (∫ s in (0:ℝ)..t, ∑ i, ZeroSurprise.direction i *
        assembledDrift (ZeroSurprise.global P G hG ω).data
          ((ZeroSurprise.global P G hG ω).input s) ((ZeroSurprise.global P G hG ω).pulse s)
          ((ZeroSurprise.global P G hG ω).state s) (.inr (.inr (.inl (i,0,()))))) = 0 :=
  ⟨ZeroSurprise.admission P,ZeroSurprise.zero_systematic_without_balance P G hG⟩

end
end MindFormal.CompanionTransactions
