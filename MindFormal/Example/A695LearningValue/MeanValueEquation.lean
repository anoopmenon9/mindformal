import MindFormal.Example.A695LearningValue.MeanWorld
import MindFormal.Run.RestartedBounds
import MindFormal.Run.TraceWindowBounds
import MindFormal.Tools.A695LearningValue.BrownianExponential
import MindFormal.Tools.ReflectedLinear.Bounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def drift : MindDriftData (Fin 4) 2 Unit Unit := canonicalPresenceData (mind 1).drift

theorem drift_presence (r : Unit → ℝ) : drift.presence r=r () := native_presence 1 r

theorem drift_gradient (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    drift.presenceDerivative r l=1 := by
  have hp : (mind 1).drift.presence=(fun s : Unit → ℝ ↦ s ()) :=
    funext (native_presence 1)
  dsimp only [drift,canonicalPresenceData,canonicalPresenceGradient]
  rw [hp]
  have he := (hasFDerivWithinAt_apply () r {r : Unit → ℝ | 0 ≤ r}).fderivWithin
    (orthant_uniqueDiffOn Unit r hr)
  rw [he]
  cases l
  simp

theorem drift_rate (l : Unit) : drift.rate l=1 := by
  norm_num [drift,mind,A595Carried.Source.withGain,ValueFamily.withDrive,
    canonicalPresenceData,EquationInstance.drift,RationalMind.toInstance,
    data,Concept.data,A630GameLearning.Source.data]

theorem drift_horizon (a : Unit) : drift.τ a=1 := by
  norm_num [drift,mind,A595Carried.Source.withGain,ValueFamily.withDrive,
    canonicalPresenceData,EquationInstance.drift,RationalMind.toInstance,
    data,Concept.data,A630GameLearning.Source.data]

theorem drift_response (z : Fin 2 → ℝ) (b : Fin 2) : drift.response z b=z b := by
  fin_cases b <;>
    norm_num [drift,mind,A595Carried.Source.withGain,ValueFamily.withDrive,
      canonicalPresenceData,EquationInstance.drift,RationalMind.toInstance,
      data,Concept.data,A630GameLearning.Source.data,Fin.sum_univ_two]

theorem drift_eta (b : Fin 2) : drift.η b=if b=0 then 1 else 2 := by
  fin_cases b <;>
    norm_num [drift,mind,A595Carried.Source.withGain,ValueFamily.withDrive,
      canonicalPresenceData,EquationInstance.drift,RationalMind.toInstance,
      data,Concept.data,A630GameLearning.Source.data]

def x (G : PhysicalGlobalData 4 2 Unit Unit) (i : Fin 4) (t : ℝ) : ℝ :=
  mindActivity (G.state t) i

def r (G : PhysicalGlobalData 4 2 Unit Unit) (i : Fin 4) (t : ℝ) : ℝ :=
  mindTrace (G.state t) i ()

def v (G : PhysicalGlobalData 4 2 Unit Unit) (i : Fin 4) (b : Fin 2) (t : ℝ) : ℝ :=
  mindValue (G.state t) i b ()

def delta (G : PhysicalGlobalData 4 2 Unit Unit) (b : Fin 2) (t : ℝ) : ℝ :=
  1/10+∑ j,(x G j t-2*r G j t)*v G j b t

def valueDrift (G : PhysicalGlobalData 4 2 Unit Unit) (i : Fin 4) (b : Fin 2) (t : ℝ) : ℝ :=
  drift.η b*r G i t*delta G b t

theorem delta_continuous (G : PhysicalGlobalData 4 2 Unit Unit) (b : Fin 2) :
    Continuous (delta G b) := by
  unfold delta x r v mindActivity mindTrace mindValue
  fun_prop

theorem valueDrift_continuous (G : PhysicalGlobalData 4 2 Unit Unit)
    (i : Fin 4) (b : Fin 2) : Continuous (valueDrift G i b) := by
  unfold valueDrift r mindTrace
  exact (continuous_const.mul ((continuous_apply _).comp G.state.continuous)).mul
    (delta_continuous G b)

theorem presenceRate_original (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (i : Fin 4) (t : ℝ) :
    assembledPresenceRate G.data (G.state t) i=x G i t-r G i t := by
  have hr : 0 ≤ mindTrace (G.state t) i := (G.realPath t).property.2 i
  simp only [assembledPresenceRate,hd,Fintype.sum_unique,drift_gradient _ hr,drift_rate,
    one_mul,x,r]

theorem residual_original (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (hprimary : ∀ t b, G.data.reward (G.input t) b = 1 / 10) (b : Fin 2) (t : ℝ) :
    assembledResidual G.data (G.input t) (G.state t) () b=delta G b t := by
  have hp : drift.reward (G.input t) b=1/10 := by rw [← hd]; exact hprimary t b
  have hr (j : Fin 4) : assembledPresenceRate drift (G.state t) j=x G j t-r G j t := by
    rw [← hd]; exact presenceRate_original G hd j t
  simp only [assembledResidual,hd,hp,hr,drift_presence,drift_horizon,div_one,delta,r,v]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem valueDrift_original (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (hprimary : ∀ t b, G.data.reward (G.input t) b = 1 / 10)
    (i : Fin 4) (b : Fin 2) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,()))))=valueDrift G i b t := by
  have he : assembledResidual drift (G.input t) (G.state t) () b=delta G b t := by
    rw [← hd]; exact residual_original G hd hprimary b t
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hd,
    drift_presence,drift_response,he,valueDrift,r]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_drift {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (ω : Ω) : (native hn B hB side ω).data=drift := rfl

theorem native_primary {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (side : Bool) :
    ∀ᵐ ω ∂B.μ, ∀ t b,(native hn B hB side ω).data.reward
      ((native hn B hB side ω).input t) b=1/10 := by
  filter_upwards [native_fields hn B hB side] with ω hω t b
  have hi : (native hn B hB side ω).input t=
      input (max t 0,actionPast (max t 0)
        (((native hn B hB side ω).toFinite t.toNNReal).coupledHistory false).val) := hω.2 _ _
  rw [hi]
  change (mind 1).drift.reward _ b=1/10
  rw [native_reward]
  fin_cases b <;> norm_num [input]

end
end MindFormal.A695LearningValue.NativeMean
