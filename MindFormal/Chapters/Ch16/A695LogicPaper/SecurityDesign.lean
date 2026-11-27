import MindFormal.Chapters.Ch16.A695LogicPaper.NativeSecurityPayment

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.PrivateSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic Logic.L82.Paper
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal

/-- One positive admitted parameter tuple is chosen before execution.
It serves the whole compiled optimizer/sampler at the declared finite budget;
the repertoire and all parameters are independent of the realized bits. -/
theorem security_native_design {m n : ℕ}
    (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ) (hQ : 1≤Q)
    {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
    (complete : CompletedEquationGround ground) {ε : ℝ} (hε : 0<ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=paperDelivery (viewCount Symbol) ∧
      0<P.parameters.σ ∧ 0<σs ∧ executionPrice estimate Q attempts P σs<ε ∧
      ∀ (v : Fin (viewCount Symbol+4) → PageFamily.Values) (B : Set Ω),
        MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ {ω | nativeAction estimate Q (SecurityProgram.bitCount Q) attempts
          P σs hs ground complete v ω≠idealAction estimate Q (SecurityProgram.bitCount Q)
            attempts P σs hs ground complete v ω})≤ε*ground.μ.real B := by
  let count := deadline estimate Q (SecurityProgram.bitCount Q) attempts
  let draws := attempts*SecurityProgram.bitCount Q
  let δ := ε/((count : ℝ)+draws+1)
  have hd : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨P,σs,hs,hκ,ho,hp⟩ := choose_draw_parameters (viewCount Symbol) hd
  have heq : ((count : ℝ)+draws+1)*δ=ε := by
    dsimp only [δ]
    field_simp
  have hb : executionPrice estimate Q attempts P σs<ε := by
    have h₁ := mul_le_mul_of_nonneg_left ho.le (Nat.cast_nonneg (α := ℝ) count)
    have h₂ := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) draws)
    change (count : ℝ)*ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
      (draws : ℝ)*couplingPrice (viewCount Symbol) P σs<ε
    nlinarith
  refine ⟨P,σs,hs,mind_admitted P hs,hκ,P.parameters.σ_pos,
    P.parameters.σ_pos.trans_le hs,hb,?_⟩
  intro v B hB
  let := ground.probability
  exact (action_error estimate Q (SecurityProgram.bitCount Q) attempts P σs hs ground
    complete v (by omega) hB).trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans hb.le) measureReal_nonneg)

end
end MindFormal.A695LogicPaper.PrivateSecurity
