import MindFormal.Example.A617Transaction.IndependentMind
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ProbabilityTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A continuous version of the fifth original source. Subtracting its
value at zero makes the entering ordinary contrast exactly Δ everywhere. -/
def pairTilt (ε Δ : ℝ) (G : EquationGround Ω (Fin 5)) (H : ℝ≥0) (ω : Ω) :
    C(HorizonTime (H:ℝ),ℝ) :=
  ⟨fun t ↦ Δ/2+ε*((G.isBrownian 4).toIsPreBrownianReal.mk (G.brownian 4) ⟨t,t.property.1⟩ ω-
    (G.isBrownian 4).toIsPreBrownianReal.mk (G.brownian 4) 0 ω), by
      have hc := (G.isBrownian 4).toIsPreBrownianReal.continuous_mk ω
      apply Continuous.add continuous_const
      apply Continuous.const_mul
      apply Continuous.sub _ continuous_const
      exact hc.comp (by fun_prop)⟩

def pairData {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    PhysicalCouplingData H 3 2 Unit (Fin 2) :=
  tiltedData ((run hε G hG ω).toFinite H) (pairTilt ε Δ G H ω)

def pairContrast {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (t : HorizonTime (H:ℝ)) (ω : Ω) : ℝ :=
  mindValue ((pairData hε Δ G hG H ω).coupledPath t).val 1 1 ()-
    mindValue ((pairData hε Δ G hG H ω).coupledPath t).val 2 1 ()

/-- The modified pair solves the actual native fixed point. Its own IV
history and V times give its own returned input, even when its V labels
change. The full contrast is consequently a fifth-source Brownian read. -/
theorem pair_contrast {ε : ℝ} (hε : 0 < ε) (Δ : ℝ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t : HorizonTime (H:ℝ), pairContrast hε Δ G hG H t ω=
      Δ+2*ε*G.brownian 4 ⟨t,t.property.1⟩ ω := by
  let S := (data hε G hG).toPhysicalNoiseData
  filter_upwards [realized_symmetry hε G hG,physicalBrownian_global_identification S,
    (G.isBrownian 4).mk_ae_forall_eq,(G.isBrownian 4).eval_zero_ae_eq_zero]
    with ω hsym hi hmk hz
  let D := (run hε G hG ω).toFinite H
  have hs : ∀ t, state swap (D.response D.coupledHistory t)=D.response D.coupledHistory t := by
    intro t
    have ht := physicalGlobal_state_eq (run hε G hG ω) H t t.property
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_val H.coe_nonneg _ t] at ht
    change (run hε G hG ω).state t = D.response D.coupledHistory t at ht
    rw [← ht]
    exact hsym t t.property.1
  have hw : ∀ t h h', RetainedClock.nextIndex (actionPast t h)=RetainedClock.nextIndex (actionPast t h') →
      D.world.read t (actionPast t h)=D.world.read t (actionPast t h') := by
    intro t h h' he
    change (S.globalData ω).read t (actionPast t h)=(S.globalData ω).read t (actionPast t h')
    rw [hi.2.1,hi.2.1]
    change menu (select t (actionPast t h))=menu (select t (actionPast t h'))
    congr 1
    apply Fin.ext
    change RetainedClock.nextIndex (actionPast t h) % 2=RetainedClock.nextIndex (actionPast t h') % 2
    rw [he]
  have hp := tilted_native D (by rfl) (by rfl) (by intro c; change (↑(1:ℚ):ℝ)=1; norm_num) (by rfl)
    (pairTilt ε Δ G H ω) hs hw
  intro t
  unfold pairContrast pairData
  rw [hp]
  change mindValue (tilt (D.response D.coupledHistory t) (pairTilt ε Δ G H ω t)) 1 1 ()-
    mindValue (tilt (D.response D.coupledHistory t) (pairTilt ε Δ G H ω t)) 2 1 ()=_
  rw [tilt_contrast (hs t)]
  simp only [pairTilt,ContinuousMap.coe_mk,hmk,hz,sub_zero]
  ring

/-- All stochastic forcing is the specified modified mind's original
matrix loading on the common ground, not a new noise inserted in a solved
contrast. Only activities carry the ordinary zero-floor regulator. -/
theorem pair_original_driver {ε : ℝ} (hε : 0 < ε) (Δ : ℝ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t c, (pairData hε Δ G hG H ω).driver t c=
      ∑ j, independentMatrix ε c j*G.brownian j ⟨t,t.property.1⟩ ω := by
  let S := (data hε G hG).toPhysicalNoiseData
  filter_upwards [physicalBrownian_global_identification S,
    (G.isBrownian 4).mk_ae_forall_eq,(G.isBrownian 4).eval_zero_ae_eq_zero]
    with ω hi hmk hz t c
  change ((run hε G hG ω).driver ⟨t,t.property.1⟩) c+
    (pairTilt ε Δ G H ω t-pairTilt ε Δ G H ω ⟨0,le_rfl,H.coe_nonneg⟩)*contrastDirection c=_
  change ((S.globalData ω).driver ⟨t,t.property.1⟩) c+_=_
  rw [hi.1]
  change (∑ j, (constantNoise ε).matrix c j*G.brownian j ⟨t,t.property.1⟩ ω)+_=_
  simp only [independentMatrix,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,pairTilt,ContinuousMap.coe_mk,hmk,hz,sub_zero]
  have hz' : G.brownian 4 (⟨0,by positivity⟩ : ℝ≥0) ω=0 := hz
  rw [hz']
  ring

end
end MindFormal.A617Transaction.Symmetric
