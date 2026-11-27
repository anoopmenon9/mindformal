import MindFormal.Chapters.Ch10.L82.NGReadReference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Noncircular positive-noise selection for the constructed finite
NG1 interval. A conservative 60-coordinate price includes the six zero
trace rows, so no independence shortcut or omitted value row is needed. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

def constructionAllowance (ε : ℝ) (hε : 0 < ε) (duration : ℝ) : ℝ :=
  constructionTolerance ε hε duration/
    (4*Real.exp (2*referenceLipschitz ε hε duration
      (constructionHorizon ε hε duration)*constructionHorizon ε hε duration))

theorem constructionAllowance_positive (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    0<constructionAllowance ε hε duration :=
  div_pos (constructionTolerance_bounds ε hε duration).1 (by positivity)

theorem constructionAllowance_error (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    2*constructionAllowance ε hε duration*
      Real.exp (2*referenceLipschitz ε hε duration (constructionHorizon ε hε duration)*
        constructionHorizon ε hε duration)=constructionTolerance ε hε duration/2 := by
  unfold constructionAllowance
  field_simp
  ring

def constructionNoise (ε : ℝ) (hε : 0 < ε) (duration : ℝ) : ℝ :=
  constructionAllowance ε hε duration/(100*((constructionHorizon ε hε duration:ℝ)+1))

theorem constructionNoise_positive (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    0<constructionNoise ε hε duration := by
  apply div_pos (constructionAllowance_positive ε hε duration)
  positivity

/-- This explicit identity cancels only positive finite quantities. The
positive horizon and raw allowance branches are kept out of division by zero. -/
theorem constructionNoise_exponent (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    constructionAllowance ε hε duration^2/
      (2*constructionNoise ε hε duration^2*constructionHorizon ε hε duration)=
        5000*((constructionHorizon ε hε duration:ℝ)+1)^2/
          constructionHorizon ε hε duration := by
  have hb := (constructionAllowance_positive ε hε duration).ne'
  have hH := (constructionHorizon_positive ε hε duration).ne'
  unfold constructionNoise
  field_simp
  ring

theorem constructionNoise_exponent_lower (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    20000≤constructionAllowance ε hε duration^2/
      (2*constructionNoise ε hε duration^2*constructionHorizon ε hε duration) := by
  have hH : (0:ℝ)<(constructionHorizon ε hε duration:ℝ) :=
    constructionHorizon_positive ε hε duration
  rw [constructionNoise_exponent,le_div_iff₀ hH]
  nlinarith [sq_nonneg ((constructionHorizon ε hε duration:ℝ)-1)]

theorem constructionNoise_price (ε : ℝ) (hε : 0 < ε) (duration : ℝ) :
    (Fintype.card Coord:ℝ)*(2*Real.exp (-(constructionAllowance ε hε duration^2/
      (2*constructionNoise ε hε duration^2*constructionHorizon ε hε duration))))<1/100 := by
  have hE : (20001:ℝ)≤Real.exp 20000 := by
    linarith [Real.add_one_le_exp (20000:ℝ)]
  have hi : Real.exp (-20000)≤1/20001 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hE
  have hx := (Real.exp_le_exp.mpr (neg_le_neg
    (constructionNoise_exponent_lower ε hε duration))).trans hi
  have hc : Fintype.card Coord=60 := by simp [Coord,CoordinateIndex]
  rw [hc]
  norm_num only [Nat.cast_ofNat]
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A genuine high-mass finite event for the admitted noisy construction.
The reference, allowance, amplitude and complete coefficient bound have
all been selected and proved before this event is constructed. -/
theorem construction_event (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let H := constructionHorizon ε hε duration
    let σ := constructionNoise ε hε duration
    let hσ := constructionNoise_positive ε hε duration
    let E := quietExperiment ε hε σ hσ G hG H duration
    ∃ good : Set Ω,MeasurableSet good ∧ (99/100:ℝ)<G.μ.real good ∧
      ∀ ω ∈ good,E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (H:ℝ),
          ‖(E.supportHistory ω).state t-(reference ε hε 0 1 duration H).path t‖ ≤
            constructionTolerance ε hε duration/2 := by
  dsimp only
  have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
    linarith [constructionHorizon_small ε hε duration]
  have he : 2*constructionAllowance ε hε duration*
      Real.exp (2*referenceLipschitz ε hε duration (constructionHorizon ε hε duration)*
        constructionHorizon ε hε duration)<1 := by
    rw [constructionAllowance_error]
    linarith [(constructionTolerance_bounds ε hε duration).2.1]
  obtain ⟨good,hm,hp,hgood⟩ := quiet_reference_event ε hε
    (constructionNoise ε hε duration) (constructionNoise_positive ε hε duration)
    G hG (constructionHorizon ε hε duration) hH duration
    (constructionAllowance ε hε duration) (constructionAllowance_positive ε hε duration) he
  refine ⟨good,hm,?_,fun ω hω ↦ ⟨(hgood ω hω).1,fun t ↦ ?_⟩⟩
  · have hprice := constructionNoise_price ε hε duration
    have hmin := min_le_right (1:ℝ) ((Fintype.card Coord:ℝ)*
      (2*Real.exp (-(constructionAllowance ε hε duration^2/
        (2*constructionNoise ε hε duration^2*constructionHorizon ε hε duration)))))
    linarith
  · simpa only [constructionAllowance_error] using (hgood ω hω).2 t

end
end MindFormal.Logic.L82.NG1
