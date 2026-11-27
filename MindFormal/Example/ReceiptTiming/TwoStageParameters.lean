import MindFormal.Example.ReceiptTiming.TubeParameters

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section

theorem choose_entering_accuracy {L δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ,0 < e ∧ e < 1/1000 ∧
      4*e*Real.exp (2*L*10) ≤ δ/4 := by
  let e := min (1/2000) (δ/(32*Real.exp (2*L*10)))
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1/2000 := min_le_left _ _
  have heδ : e ≤ δ/(32*Real.exp (2*L*10)) := min_le_right _ _
  have hh := (le_div_iff₀ (by positivity : 0 < 32*Real.exp (2*L*10))).mp heδ
  exact ⟨e,he,by linarith,by nlinarith⟩

/-- The preparation length and both stopped-set constants are fixed before
these strictly positive parameters. The second driver is an increment, so
its allowance is twice the one event's original-driver allowance. -/
theorem choose_two_stage_parameters {S Lp Lm e δ : ℝ}
    (hS : 0 < S) (hLp : 0 ≤ Lp) (hLm : 0 ≤ Lm) (he : 0 < e) (hδ : 0 < δ)
    (heδ : 4*e*Real.exp (2*Lm*10) ≤ δ/4) :
    ∃ b γ cap : ℝ,0 < b ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < cap ∧ cap ≤ 1 ∧
      ∀ ε : ℝ,0 < ε → ε ≤ cap →
        2*(S*(Lp*(ε+γ+2*ε^2))+b)*Real.exp (2*Lp*S) < e ∧
        2*(2*e+10*(Lm*(ε+γ+2*ε^2))+2*b)*Real.exp (2*Lm*10) < δ := by
  obtain ⟨bp,gp,cp,hbp,hgp,hgp1,hcp,hcp1,hp⟩ := choose_tube_parameters hS hLp he
  obtain ⟨bm,gm,cm,hbm,hgm,hgm1,hcm,hcm1,hm⟩ :=
    choose_tube_parameters (by norm_num : (0:ℝ) < 10) hLm (half_pos hδ)
  let b := min bp (bm/2)
  let γ := min gp gm
  let cap := min cp cm
  have hb : 0 < b := by dsimp [b]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hc : 0 < cap := by dsimp [cap]; positivity
  have hγp : γ ≤ gp := min_le_left _ _
  have hγm : γ ≤ gm := min_le_right _ _
  have hbp' : b ≤ bp := min_le_left _ _
  have hbm' : b ≤ bm/2 := min_le_right _ _
  refine ⟨b,γ,cap,hb,hγ,hγp.trans hgp1,hc,(min_le_left _ _).trans hcp1,?_⟩
  intro ε hε hεc
  have hp' := hp ε hε (hεc.trans (min_le_left _ _))
  have hm' := hm ε hε (hεc.trans (min_le_right _ _))
  constructor
  · calc
      _ ≤ 2*(S*(Lp*(ε+gp+2*ε^2))+bp)*Real.exp (2*Lp*S) := by gcongr
      _ < e := hp'
  · have hrem : 2*(10*(Lm*(ε+γ+2*ε^2))+2*b)*Real.exp (2*Lm*10) < δ/2 := by
      calc
        _ ≤ 2*(10*(Lm*(ε+gm+2*ε^2))+bm)*Real.exp (2*Lm*10) := by gcongr; linarith
        _ < _ := hm'
    nlinarith

end
end MindFormal.ReceiptTiming
