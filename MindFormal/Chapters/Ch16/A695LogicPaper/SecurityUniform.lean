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

/-- The one finite mind is chosen before all tables, grid sizes and attempt
counts within a declared finite primitive budget. No new command content or
noise amplitude is introduced by a larger paper program in that battery. -/
theorem uniform_security_design {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
    (complete : CompletedEquationGround ground) (ordinary draws : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=paperDelivery (viewCount Symbol) ∧
      0<P.parameters.σ ∧ 0<σs ∧
      ∀ (m n : ℕ) (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ),1≤Q →
        deadline estimate Q (SecurityProgram.bitCount Q) attempts≤ordinary →
        attempts*SecurityProgram.bitCount Q≤draws →
        executionPrice estimate Q attempts P σs<ε ∧
        ∀ (v : Fin (viewCount Symbol+4) → PageFamily.Values) (B : Set Ω),
          MeasurableSet[ground.filtration 0] B →
          ground.μ.real (B ∩ {ω | nativeAction estimate Q (SecurityProgram.bitCount Q) attempts
            P σs hs ground complete v ω≠idealAction estimate Q (SecurityProgram.bitCount Q)
              attempts P σs hs ground complete v ω})≤ε*ground.μ.real B := by
  let δ := ε/((ordinary : ℝ)+draws+1)
  have hd : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨P,σs,hs,hκ,ho,hp⟩ := choose_draw_parameters (viewCount Symbol) hd
  have heq : ((ordinary : ℝ)+draws+1)*δ=ε := by
    dsimp only [δ]
    field_simp
  refine ⟨P,σs,hs,mind_admitted P hs,hκ,P.parameters.σ_pos,
    P.parameters.σ_pos.trans_le hs,?_⟩
  intro m n estimate Q attempts hQ hcount hdraw
  have h₁ := mul_le_mul_of_nonneg_left ho.le
    (Nat.cast_nonneg (α := ℝ) (deadline estimate Q (SecurityProgram.bitCount Q) attempts))
  have h₂ := mul_le_mul_of_nonneg_left hp.le
    (Nat.cast_nonneg (α := ℝ) (attempts*SecurityProgram.bitCount Q))
  have hc : (deadline estimate Q (SecurityProgram.bitCount Q) attempts : ℝ)≤ordinary :=
    by exact_mod_cast hcount
  have hd' : (attempts*SecurityProgram.bitCount Q : ℕ)≤(draws : ℝ) :=
    by exact_mod_cast hdraw
  have hb : executionPrice estimate Q attempts P σs<ε := by
    unfold executionPrice
    nlinarith
  refine ⟨hb,?_⟩
  intro v B hB
  let := ground.probability
  exact (action_error estimate Q (SecurityProgram.bitCount Q) attempts P σs hs ground
    complete v (by omega) hB).trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans hb.le) measureReal_nonneg)

end
end MindFormal.A695LogicPaper.PrivateSecurity
