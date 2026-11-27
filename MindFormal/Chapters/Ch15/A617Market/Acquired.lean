import MindTag
import MindFormal.Example.A617Market.Acquired.Execution

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ReceiptTiming Acquired
open scoped BigOperators

/-- 18.29.1,5--6, L618. P: each finite N>=2, the complete original Brownian
ground, and any 0<zeta<1. C: constructs finite blank-bank acquisition, positive
epsilon and gamma, and ONE population event of probability at least 1-zeta.
The same actual runs acquire Jstar=2, start the use interval with positive
continuous convex locally nonsatiated whole-budget maximizers at equal prices,
then at S+10 have cyclic gains >0.53 and native reassignment advantages >0.13.
The endpoint requests are proved from their actual releases, all output rivals
and qualification; they execute the feasible cyclic allocation and change
later cues and primary receipts. All 28 nontrace state innovations are original
positive epsilon, gain is nonconstant, the two value rates are unequal, and
both native focus histories occur. ExecutionOutcome exposes the joint paths, acts, allocation, returned packets
and the loss of the positive entering certificate.
The event bill is paid once for the finite population, allowing dependence;
the proof fixes finite acquisition and stopped constants before noise sizes.
No comparison, acquired state, successful history or response is an input. -/
theorem result_18_29_5_6_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    ∃ F : Acquired.ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,ExecutionOutcome F G hG ω) ∧
        (∀ _ω : Ω,∀ h : Fin N → FiniteActionHistory Content,∀ g : Fin N,
          (∑ i,unitBundle (allocation F.A.P h i) g)=∑ i,unitBundle i g) := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  exact joint_population_outcome hN hζ hζ1 G hG

/-- 18.29.1, L618. P: each finite N>=2, the complete original Brownian
ground, and any 0<zeta<1. C: constructs finite blank-bank acquisition, positive
epsilon and gamma, and ONE population event of probability at least 1-zeta.
The same actual runs acquire Jstar=2, start the use interval with positive
continuous convex locally nonsatiated whole-budget maximizers at equal prices,
then at S+10 have cyclic gains >0.53 and native reassignment advantages >0.13.
The endpoint requests are proved from their actual releases, all output rivals
and qualification; they execute the feasible cyclic allocation and change
later cues and primary receipts. All 28 nontrace state innovations are original
positive epsilon, gain is nonconstant, the two value rates are unequal, and
both native focus histories occur. ExecutionOutcome exposes the joint paths, acts, allocation, returned packets
and the loss of the positive entering certificate.
The event bill is paid once for the finite population, allowing dependence;
the proof fixes finite acquisition and stopped constants before noise sizes.
No comparison, acquired state, successful history or response is an input. -/
@[clause "18.29" 1]
theorem result_18_29_1_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    ∃ F : Acquired.ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,ExecutionOutcome F G hG ω) ∧
        (∀ _ω : Ω,∀ h : Fin N → FiniteActionHistory Content,∀ g : Fin N,
          (∑ i,unitBundle (allocation F.A.P h i) g)=∑ i,unitBundle i g) :=
  result_18_29_5_6_L618 hN hζ hζ1 G hG

/-- 18.29.5, L618. P: each finite N>=2, the complete original Brownian
ground, and any 0<zeta<1. C: constructs finite blank-bank acquisition, positive
epsilon and gamma, and ONE population event of probability at least 1-zeta.
The same actual runs acquire Jstar=2, start the use interval with positive
continuous convex locally nonsatiated whole-budget maximizers at equal prices,
then at S+10 have cyclic gains >0.53 and native reassignment advantages >0.13.
The endpoint requests are proved from their actual releases, all output rivals
and qualification; they execute the feasible cyclic allocation and change
later cues and primary receipts. All 28 nontrace state innovations are original
positive epsilon, gain is nonconstant, the two value rates are unequal, and
both native focus histories occur. ExecutionOutcome exposes the joint paths, acts, allocation, returned packets
and the loss of the positive entering certificate.
The event bill is paid once for the finite population, allowing dependence;
the proof fixes finite acquisition and stopped constants before noise sizes.
No comparison, acquired state, successful history or response is an input. -/
@[clause "18.29" 5]
theorem result_18_29_5_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    ∃ F : Acquired.ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,ExecutionOutcome F G hG ω) ∧
        (∀ _ω : Ω,∀ h : Fin N → FiniteActionHistory Content,∀ g : Fin N,
          (∑ i,unitBundle (allocation F.A.P h i) g)=∑ i,unitBundle i g) :=
  result_18_29_5_6_L618 hN hζ hζ1 G hG

/-- 18.29.6, L618. P: each finite N>=2, the complete original Brownian
ground, and any 0<zeta<1. C: constructs finite blank-bank acquisition, positive
epsilon and gamma, and ONE population event of probability at least 1-zeta.
The same actual runs acquire Jstar=2, start the use interval with positive
continuous convex locally nonsatiated whole-budget maximizers at equal prices,
then at S+10 have cyclic gains >0.53 and native reassignment advantages >0.13.
The endpoint requests are proved from their actual releases, all output rivals
and qualification; they execute the feasible cyclic allocation and change
later cues and primary receipts. All 28 nontrace state innovations are original
positive epsilon, gain is nonconstant, the two value rates are unequal, and
both native focus histories occur. ExecutionOutcome exposes the joint paths, acts, allocation, returned packets
and the loss of the positive entering certificate.
The event bill is paid once for the finite population, allowing dependence;
the proof fixes finite acquisition and stopped constants before noise sizes.
No comparison, acquired state, successful history or response is an input. -/
@[clause "18.29" 6]
theorem result_18_29_6_L618 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
    ∃ F : Acquired.ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,ExecutionOutcome F G hG ω) ∧
        (∀ _ω : Ω,∀ h : Fin N → FiniteActionHistory Content,∀ g : Fin N,
          (∑ i,unitBundle (allocation F.A.P h i) g)=∑ i,unitBundle i g) :=
  result_18_29_5_6_L618 hN hζ hζ1 G hG

end
end MindFormal.A617Market
