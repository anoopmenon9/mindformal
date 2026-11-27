import MindFormal.Chapters.Ch16.A695LogicPaper.DrawComposition
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawDesign
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Choose one admitted mind before the finite battery. Its alphabet,
ordinary table, two bit writes, parameters and amplitudes are thereafter
fixed, universally across all prepared programs within the declared primitive
budgets. More work on this member spends its fixed error allowances. -/
theorem fixed_native_battery {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
    (complete : CompletedEquationGround ground)
    (draw : View Γ) (bit : Bool → Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (ordinary draws : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=paperDelivery (viewCount Γ) ∧
      0<P.parameters.σ ∧ 0<σs ∧
      (ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
        (draws : ℝ)*couplingPrice (viewCount Γ) P σs<ε ∧
      ∀ (H : ℝ≥0) (v : Fin (viewCount Γ+4) → PageFamily.Values) (initial : Tape Γ)
        (count : ℕ), (count : ℝ≥0) ≤ H →
        (∀ u : ℕ → Bool,((Finset.range count).filter
          (fun k ↦ (idealTape initial draw bit start table u k).view≠draw)).card ≤ ordinary) →
        (∀ u : ℕ → Bool,((Finset.range count).filter
          (fun k ↦ (idealTape initial draw bit start table u k).view=draw)).card ≤ draws) →
        ∀ (B : Set Ω),MeasurableSet[ground.filtration 0] B →
          ground.μ.real (B ∩ {ω | (∃ k ≤ count,
            ¬ programReady P σs hs ground complete H v initial draw bit start table k ω) ∨
            ∃ k<count,¬ programStepRecord P σs hs ground complete H v initial
              draw bit start table k ω}) ≤
              ε*ground.μ.real B := by
  let := ground.probability
  let δ := ε/((ordinary : ℝ)+draws+1)
  have hd : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨P,σs,hs,hκ,ho,hp⟩ := choose_draw_parameters (viewCount Γ) hd
  have heq : ((ordinary : ℝ)+draws+1)*δ=ε := by
    dsimp only [δ]
    field_simp
  have hb : (ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
      (draws : ℝ)*couplingPrice (viewCount Γ) P σs<ε := by
    have h₁ := mul_le_mul_of_nonneg_left ho.le (Nat.cast_nonneg (α := ℝ) ordinary)
    have h₂ := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) draws)
    nlinarith
  refine ⟨P,σs,hs,mind_admitted P hs,hκ,P.parameters.σ_pos,
    P.parameters.σ_pos.trans_le hs,hb,?_⟩
  intro H v initial count hH hOrd hDraw B hB
  have hn := program_native_coupling P σs hs ground complete H v initial draw bit start table
    count ordinary draws hH hOrd hDraw hB
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans hb.le) measureReal_nonneg)

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper

/-- 19.59.6. The finite repertoire and one chosen positive admitted parameter
tuple serve the whole finite battery. The fixed per-operation prices accumulate;
arbitrary accuracy is obtained by design before execution, not by changing a
member during its run or resetting its learning/value state. -/
@[clause "19.59" 6]
theorem result_19_59_6_L696 : type_of% @PrivatePaper.fixed_native_battery :=
  @PrivatePaper.fixed_native_battery

end MindFormal.A695LogicPaper
