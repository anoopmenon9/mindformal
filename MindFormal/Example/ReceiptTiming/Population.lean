import MindFormal.Example.ReceiptTiming.Mind
import MindFormal.Run.ReceiptTiming.Population
import MindFormal.Tools.ReceiptTiming.Price

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- W0.4 on the 28N original coordinates. Receipt arms use this same set;
there is no factor for the number of arms and no person-independence premise. -/
theorem population_original_tube {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : 0 < H) (ε b : ℝ) (hε : 0 < ε) (hb : 0 < b) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-56*N*Real.exp (-(b^2/(2*H*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ person j t, t ≤ H →
        ε*|G.brownian (person,j) t ω| ≤ b := by
  obtain ⟨good,hm,hp,hbnd⟩ := original_source_tube G hG H hH ε b hε hb
  refine ⟨good,hm,?_,fun ω hω person j t ht ↦ hbnd ω hω (person,j) t ht⟩
  convert hp using 1
  simp only [Fintype.card_prod,Fintype.card_fin,source_count,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem population_choose_noise {N : ℕ} (hN : 2 ≤ N) {H b ζ cap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hcap : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ cap ∧
      56*N*Real.exp (-(b^2/(2*H*ε^2))) ≤ ζ := by
  apply exists_positive_price hH hb _ hζ hζ1 hcap
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  linarith

end
end MindFormal.ReceiptTiming
