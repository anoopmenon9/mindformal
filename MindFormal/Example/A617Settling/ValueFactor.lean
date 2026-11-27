import MindFormal.Example.A617Settling.Native
import MindFormal.Example.A617Settling.Damping
import MindFormal.Tools.StieltjesWithin
import MindFormal.Tools.A617Settling.Product
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The actual ST8 factor: its one-sided D4 derivative, finite variation,
bounded inverse and predictability on the original group filtration. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

def valueFactor (η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit) (t : ℝ) :=
  multiplier η (presence (R.state t))

def valueFactorRate (η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit) (t : ℝ) :=
  -η * presence (R.state t) * valueFactor η R t * presenceRate (R.state t)

theorem presence_derivative (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ presence (R.state s)) (presenceRate (R.state t)) (Ici 0) t := by
  have hd := physicalGlobal_trace_derivative R t ht 0 ()
  rw [hR] at hd
  have hr1 : (coefficients ε).rate () = 1 := rfl
  rw [hr1, one_mul] at hd
  change HasDerivWithinAt (fun s ↦ trace (R.state s))
    (activity (R.state t) - trace (R.state t)) (Ici 0) t at hd
  have hr : 0 ≤ trace (R.state t) := (R.realPath t).property.2 0 ()
  have hc := hd.div (hd.const_add 1) (show 1 + trace (R.state t) ≠ 0 by positivity)
  have he : ((activity (R.state t) - trace (R.state t)) * (1 + trace (R.state t)) -
      trace (R.state t) * (activity (R.state t) - trace (R.state t))) /
        (1 + trace (R.state t)) ^ 2 = presenceRate (R.state t) := by
    unfold presenceRate
    congr 1
    ring
  rw [he] at hc
  exact hc

theorem valueFactor_continuous (η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit) :
    Continuous (valueFactor η R) := by
  have hc := presence_continuous.comp R.realPath.continuous
  change Continuous (fun t ↦ Real.exp (-η * presence (R.state t) ^ 2 / 2))
  exact Real.continuous_exp.comp (((hc.pow 2).const_mul (-η)).div_const 2)

theorem valueFactorRate_continuous (η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit) :
    Continuous (valueFactorRate η R) := by
  exact ((continuous_const.mul (presence_continuous.comp R.realPath.continuous)).mul
    (valueFactor_continuous η R)).mul (presenceRate_continuous.comp R.realPath.continuous)

theorem valueFactor_derivative (ε η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (valueFactor η R) (valueFactorRate η R t) (Ici 0) t := by
  exact (multiplier_hasDerivAt η (presence (R.state t))).comp_hasDerivWithinAt t
    (presence_derivative ε R hR ht)

theorem valueFactor_ac (ε η : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (T : ℝ≥0) :
    AbsolutelyContinuousOnInterval (valueFactor η R) 0 T :=
  ac_of_continuous_within_derivative T _ _ (valueFactorRate_continuous η R).continuousOn
    (fun _ ht ↦ valueFactor_derivative ε η R hR ht.1)

theorem valueFactor_bounds (η : ℝ) (hη : 0 ≤ η)
    (R : PhysicalGlobalData 1 2 Unit Unit) (t : ℝ) :
    Real.exp (-η / 2) ≤ valueFactor η R t ∧ valueFactor η R t ≤ 1 :=
  multiplier_bounds hη ⟨(presence_bounds (R.realPath t)).1,
    (presence_bounds (R.realPath t)).2.le⟩

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_valueFactor_predictable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (η : ℝ) :
    IsStronglyPredictable G.filtration (fun t : ℝ≥0 ↦
      fun ω ↦ valueFactor η (native ε hε G complete s bits a ω) t) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro t
    have hs := (physicalBrownian_adapted_stopping
      (experiment ε hε G complete s bits a).data.toPhysicalBrownianData).1 t
    change Measurable[G.filtration t]
      (fun ω ↦ (native ε hε G complete s bits a ω).path t) at hs
    have hf : Continuous (fun z : Physical ↦ multiplier η (presence z.val)) := by
      unfold multiplier
      exact Real.continuous_exp.comp
        (((presence_continuous.pow 2).const_mul (-η)).div_const 2)
    have hm := hf.measurable.comp hs
    convert hm.stronglyMeasurable using 1
    funext ω
    simp only [valueFactor, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe]
    rfl
  · intro ω t
    exact ((valueFactor_continuous η (native ε hε G complete s bits a ω)).comp
      NNReal.continuous_coe).continuousWithinAt

end
end MindFormal.A617Settling
