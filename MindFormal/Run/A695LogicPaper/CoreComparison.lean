import MindFormal.Run.A695LogicPaper.CoreFields

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.NativeCore
noncomputable section
variable {N : ℕ}
open Set MeasureTheory
open scoped NNReal Topology

/-- Whole closed-horizon closure for the actual projected native paths.
The local field estimate need hold only through first contact. Neither the
event histories nor the value states are identified by this comparison. -/
theorem core_comparison {n m : ℕ} (G : PhysicalGlobalData N n Unit Unit)
    (R : PhysicalGlobalData N m Unit Unit) (H : ℝ≥0)
    (hs : coreState G.start.val=coreState R.start.val)
    (hw : ∀ t : HorizonTime (H:ℝ),
      coreState (G.driver ⟨t,t.property.1⟩)=coreState (R.driver ⟨t,t.property.1⟩))
    {L F ε rad : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F) (hε : 0 ≤ ε)
    (hrad : 0 < rad)
    (hfield : ∀ t ∈ Icc (0:ℝ) H,
      ‖coreState (G.state t)-coreState (R.state t)‖ ≤ rad →
      ‖coreState (assembledDrift G.data (G.input t) (G.pulse t) (G.state t))-
        coreState (assembledDrift R.data (R.input t) (R.pulse t) (R.state t))‖ ≤
        L*‖coreState (G.state t)-coreState (R.state t)‖+F*ε)
    (hclose : 2*(F*ε*H)*Real.exp (2*L*H) < rad) :
    ∀ t ∈ Icc (0:ℝ) H,
      ‖coreState (G.state t)-coreState (R.state t)‖ ≤
        2*(F*ε*H)*Real.exp (2*L*H) ∧
      ‖coreState (G.state t)-coreState (R.state t)‖ < rad := by
  let D := G.toFinite H
  let E := R.toFinite H
  let x := corePath G H
  let y := corePath R H
  let f := coreForcing D D.coupledHistory
  let g := coreForcing E E.coupledHistory
  have hstart : ‖coreState D.start.val-coreState E.start.val‖ ≤ (0:ℝ) := by
    change ‖coreState G.start.val-coreState R.start.val‖ ≤ 0
    simp only [hs,sub_self,norm_zero,le_refl]
  have hdriver (t : HorizonTime (H:ℝ)) :
      ‖projectPath (coreIndex n) D.driver t-projectPath (coreIndex m) E.driver t‖ ≤ (0:ℝ) := by
    change ‖coreState (G.driver ⟨t,t.property.1⟩)-coreState (R.driver ⟨t,t.property.1⟩)‖ ≤ 0
    simp only [hw t,sub_self,norm_zero,le_refl]
  have hfg (t : HorizonTime (H:ℝ)) (ht : ‖x t-y t‖ ≤ rad) :
      ‖f t-g t‖ ≤ L*‖x t-y t‖+F*ε := by
    simpa only [f,g,D,E,coreForcing_global,x,y,corePath_state] using
      hfield t t.property (by simpa only [x,y,corePath_state] using ht)
  have hzero : ‖x ⟨0,le_rfl,H.coe_nonneg⟩-y ⟨0,le_rfl,H.coe_nonneg⟩‖ < rad := by
    simp only [x,y,corePath_zero,hs,sub_self,norm_zero]
    exact hrad
  have hh := reflectedForcing_corridor_closed H.coe_nonneg coreFloor f g
    (core_integrable D D.coupledHistory) (core_integrable E E.coupledHistory)
    (coreState D.start.val) (coreState E.start.val)
    (projectPath (coreIndex n) D.driver) (projectPath (coreIndex m) E.driver) x y
    (core_reflected D D.coupledHistory) (core_reflected E E.coupledHistory)
    (d0:=0) (dw:=0) (L:=L) (Δ:=F*ε*H) (R:=rad)
    le_rfl le_rfl hL (by positivity) hstart
    (fun _ _ s _ ↦ hdriver s) (fun _ ↦ F*ε) intervalIntegrable_const
    (fun s ↦ by
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left s.property.2 (mul_nonneg hF hε))
    (fun s hs ↦ hfg s hs) hzero (by simpa only [zero_add] using hclose)
  intro t ht
  simpa only [zero_add,x,y,corePath_state] using hh ⟨t,ht⟩

/-- A finite positive live parameter clears any finite collection of strict
read and first-exit clearances. There is no asymptotic process assumption. -/
theorem finite_live_choice {H L F d : ℝ} (hH : 0 ≤ H) (_hL : 0 ≤ L)
    (hF : 0 ≤ F) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2*ε < d ∧
      2*(F*ε*H)*Real.exp (2*L*H) < d := by
  let C := 2*F*H*Real.exp (2*L*H)+3
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (1/2:ℝ) (d/(2*C))
  have he : 0 < ε := lt_min (by norm_num) (div_pos hd (by positivity))
  have hehalf : ε ≤ 1/2 := min_le_left _ _
  have heC : ε*C ≤ d/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (d/(2*C))) hC.le
    dsimp only [ε]
    calc min (1/2:ℝ) (d/(2*C))*C ≤ d/(2*C)*C := hh
      _ = d/2 := by field_simp
  have hco : 2 ≤ C := by
    dsimp [C]
    have hn : 0 ≤ 2*F*H*Real.exp (2*L*H) := by positivity
    linarith
  have hfirst : 2*ε < d := by nlinarith [mul_le_mul_of_nonneg_right hco he.le]
  refine ⟨ε,he,by linarith,hfirst,?_⟩
  have heqn : 2*(F*ε*H)*Real.exp (2*L*H)=ε*(C-3) := by dsimp [C]; ring
  rw [heqn]
  nlinarith

end
end MindFormal.A695LogicPaper.NativeCore
