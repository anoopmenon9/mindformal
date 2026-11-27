import MindFormal.Example.AstraCarried.Entrance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried CoholdingCertificate
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- Quantitative acquisition evidence for the same native entrance.
The full deterministic path solves II and III with zero controls on them;
the only controls are finite-energy activity drives. Every original noisy
coordinate remains in the two-term product. The radius also pays the
deterministic distance to the computed block-bank entrance. -/
def PricedEntrance (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (c H : ℝ≥0)
    (z : MindState (Fin N) n Unit Unit) (δ : ℝ) : Prop :=
  ∃ D : Preparation (C.setting hn P e he G hG c),
    D.clearance + ‖D.path ⟨c, c.coe_nonneg, le_rfl⟩ - z‖ ≤ δ ∧
      ∃ b : ℝ, 0 < b ∧ 0 < D.price _ (fun _ ↦ e) b ∧
        D.price _ (fun _ ↦ e) b ≤
          G.μ.real (entrance (C.experiment hn P e he G hG H) c z δ)

theorem priced_entrance_certificate (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (c H : ℝ≥0) (hc : 0 < c) (hcH : c ≤ H)
    (D : Preparation (C.setting hn P e he G hG c))
    (z : MindState (Fin N) n Unit Unit) {δ : ℝ}
    (hz : D.clearance + ‖D.path ⟨c, c.coe_nonneg, le_rfl⟩ - z‖ ≤ δ) :
    PricedEntrance C hn P he G hG c H z δ := by
  let := G.probability
  obtain ⟨b,hb,hp,hprice⟩ := priced_entrance C hn P he G hG c H hc hcH D
  refine ⟨D,hz,b,hb,hp,hprice.trans ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have ht := dist_triangle
    (((C.experiment hn P e he G hG H).supportHistory ω).state c)
    (D.path ⟨c, c.coe_nonneg, le_rfl⟩) z
  simp only [dist_eq_norm] at ht
  change ‖((C.experiment hn P e he G hG H).supportHistory ω).state c -
    D.path ⟨c, c.coe_nonneg, le_rfl⟩‖ < D.clearance at hω
  change ‖((C.experiment hn P e he G hG H).supportHistory ω).state c - z‖ < δ
  linarith

theorem PricedEntrance.positive {C : Calendar N} {hn : 1 ≤ n} {P : Parameters}
    {e : ℝ} {he : 0 < e} {G : EquationGround Ω (Sources N n)}
    {hG : CompletedEquationGround G} {c H : ℝ≥0}
    {z : MindState (Fin N) n Unit Unit} {δ : ℝ}
    (h : PricedEntrance C hn P he G hG c H z δ) :
    0 < G.μ.real (entrance (C.experiment hn P e he G hG H) c z δ) := by
  obtain ⟨D,_,b,_,hp,hpA⟩ := h
  exact hp.trans_le hpA

end
end MindFormal.A699Shared
