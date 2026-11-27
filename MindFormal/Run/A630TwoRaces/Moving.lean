import MindFormal.Tools.A630TwoRaces.Moving
import MindFormal.Run.A617Judgment.Reflected
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Actual-path TR1.7, with the original innovation and physical regulator.
The comparison target is evaluated on this same moving path. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory CountableContinuationRepair A617Judgment ReflectedOU
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def physicalPush (G : SharpPath N n T Λ) (i : Fin N) (H : NNReal) :
    C(HorizonTime (H : ℝ), ℝ) := ⟨fun t ↦ G.realPush t i, by fun_prop⟩

/-- These are the C1 integration-by-parts versions of the exponentially
weighted original innovation and the Stieltjes physical lower push. -/
def pathRemainder (G : SharpPath N n T Λ) (i : Fin N) (H : NNReal)
    (t : HorizonTime (H : ℝ)) : ℝ :=
  Real.exp (-G.data.activity.ν*t) * lift H.coe_nonneg G.data.activity.ν
    (activityDriver G i H) t +
  Real.exp (-G.data.activity.ν*t) * lift H.coe_nonneg G.data.activity.ν
    (physicalPush G i H) t

theorem actual_moving_formula (G : SharpPath N n T Λ) (i : Fin N) (H : NNReal)
    (t : HorizonTime (H : ℝ)) :
    mindActivity (G.state t) i = G.targetConv i t + pathRemainder G i H t := by
  let x := activityState G i H
  let w := activityDriver G i H + physicalPush G i H
  have hx (r : HorizonTime (H : ℝ)) : x r = mindActivity (G.state 0) i +
      (∫ s in (0 : ℝ)..(r : ℝ), G.data.activity.ν *
        (G.target i s - x.IccExtend H.coe_nonneg s)) + w r := by
    have hh := G.activity_increment i le_rfl r.property.1
    rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, (G.reflection_field i).1] at hh
    have he : (∫ s in (0 : ℝ)..(r : ℝ), G.data.activity.ν *
        (G.target i s - x.IccExtend H.coe_nonneg s)) =
        ∫ s in (0 : ℝ)..(r : ℝ), G.data.activity.ν *
          (G.target i s - mindActivity (G.state s) i) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le r.property.1] at hs
      let z : HorizonTime (H : ℝ) := ⟨s, hs.1, hs.2.trans r.property.2⟩
      dsimp only
      rw [show x.IccExtend H.coe_nonneg s = x z from Set.IccExtend_val _ x z]
      rfl
    change mindActivity (G.state r) i = _
    rw [he]
    change mindActivity (G.state r) i = _ +
      (activityDriver G i H r + G.realPush r i)
    rw [activityDriver_eq]
    linarith
  have hf := linear_formula H.coe_nonneg G.data.activity.ν_pos.le
    (mindActivity (G.state 0) i) (G.target i) (G.target_integrable i H.coe_nonneg) x w hx t
  dsimp only [w] at hf
  rw [lift_add, ContinuousMap.add_apply, mul_add] at hf
  exact hf

theorem expConv_split {ν x t : ℝ} {A B : ℝ → ℝ}
    (hA : IntervalIntegrable A volume 0 t) (hB : IntervalIntegrable B volume 0 t) :
    expConv ν x (A + B) t = expConv ν x A t + expConv ν 0 B t := by
  have ha := hA.continuousOn_mul (by fun_prop : ContinuousOn
    (fun s : ℝ ↦ Real.exp (ν*s)) (uIcc 0 t))
  have hb := hB.continuousOn_mul (by fun_prop : ContinuousOn
    (fun s : ℝ ↦ Real.exp (ν*s)) (uIcc 0 t))
  simp only [expConv, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add ha hb]
  ring

def directPulse (G : SharpPath N n T Λ) (base : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) := expConv G.data.activity.ν 0 (G.target i - base i) t

theorem moving_decomposition (G : SharpPath N n T Λ) (H : NNReal)
    (base : Fin N → ℝ → ℝ)
    (hi : ∀ i, IntervalIntegrable (base i) volume 0 (H : ℝ))
    (t : HorizonTime (H : ℝ)) :
    (∀ i, mindActivity (G.state t) i =
      expConv G.data.activity.ν (mindActivity (G.state 0) i) (base i) t +
        directPulse G base i t + pathRemainder G i H t) ∧
    (∀ head rival, mindActivity (G.state t) head - mindActivity (G.state t) rival =
      (expConv G.data.activity.ν (mindActivity (G.state 0) head) (base head) t -
        expConv G.data.activity.ν (mindActivity (G.state 0) rival) (base rival) t) -
      (directPulse G base rival t - directPulse G base head t) +
        pathRemainder G head H t - pathRemainder G rival H t) := by
  have he (i) : mindActivity (G.state t) i =
      expConv G.data.activity.ν (mindActivity (G.state 0) i) (base i) t +
        directPulse G base i t + pathRemainder G i H t := by
    rw [actual_moving_formula G i H t]
    have ha := (hi i).mono_set (by
      rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2)
    have hb := G.target_integrable i t.property.1
    have hs := expConv_split (ν := G.data.activity.ν)
      (x := mindActivity (G.state 0) i) ha (hb.sub ha)
    have hid : base i + (fun s ↦ G.target i s - base i s) = G.target i := by ext s; simp
    rw [hid] at hs
    exact congrArg (· + pathRemainder G i H t) hs
  exact ⟨he, fun head rival ↦ by rw [he head, he rival]; ring⟩

end
end MindFormal.A630TwoRaces
