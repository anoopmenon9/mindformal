import MindFormal.Run.A641Awareness.RowVariation
import MindFormal.Run.A641Awareness.ValueCredit
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory ReceiptTiming
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- MC1.3 on the actual complete history. The inverse fundamental matrix is
adapted before any original innovation is transported; the terminal factor
is outside the integral. Every value element retains its own III rate,
nonlinear response and horizon, separately from the relation-row system. -/
@[clause "21.11" 5]
theorem result_21_11_5_L645
    (lowerW : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upperW : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    (lowerV : ∀ a i b v,(E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none)
    (upperV : ∀ a i b v,(E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none) :
    (∀ a i (H : ℝ≥0) t, t ∈ Icc (0:ℝ) H →
      Measurable[ℱ t.toNNReal] (fun ω ↦ (CompleteRowVariation.fundamental E a i H ω).U t) ∧
      Measurable[ℱ t.toNNReal] (fun ω ↦ (CompleteRowVariation.fundamental E a i H ω).V t)) ∧
    (∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)),let F := CompleteRowVariation.fundamental E a i H ω
        (fun j ↦ meanWeight E a ω i j H)=matrixApply (F.U H)
          ((fun j ↦ meanWeight E a ω i j 0)+
            (fun j ↦ ∫ t in (0:ℝ)..(H:ℝ),matrixApply (F.V t)
              (CompleteRowVariation.forcing E a ω i t) j)+
            (fun j ↦ ∑ l,transportedInnovation (fun t ↦ F.V t j l)
              (innovation E k a (.inl (i,l)) ω) H))) ∧
    (∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      mindValue (E.observed.path a H ω) i b v-mindValue (E.observed.path a 0 ω) i b v=
        (E.observed.member a).η b*(∫ t in (0:ℝ)..(H:ℝ),valueResponse E a ω i b v t)+
          innovation E k a (.inr (.inr (.inl (i,b,v)))) ω H) := by
  exact ⟨fun a i H ↦ CompleteRowVariation.fundamental_adapted E a i H,
    CompleteRowVariation.full_row E lowerW upperW,value_credit E lowerV upperV⟩

end
end MindFormal.A641Awareness
