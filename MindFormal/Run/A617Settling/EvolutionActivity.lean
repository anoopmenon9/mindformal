import MindFormal.Run.A617Settling.Evolution
import MindFormal.Tools.A617Settling.ScalarWindow
import MindFormal.Run.ScalarTargetComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The existing activity comparison applied to arbitrary residual physical
solutions, with their actual changing input, pulse and original driver. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem reflected_eq (R : Evolution N n T Λ) (H : ℝ≥0) :
    reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift R.data (R.input t) (R.pulse t) (R.state t))
      (R.drift_integrable le_rfl H.coe_nonneg) R.start.val (R.finiteDriver H) =
        R.finitePath H := by
  obtain ⟨_, _, hi, he⟩ := R.solution H
  have hc := reflectedForcing_congr_on H.coe_nonneg mindFloor _ _ hi
    (R.drift_integrable le_rfl H.coe_nonneg) R.start.val (R.finiteDriver H)
    (fun t ht ↦ congrArg (assembledDrift R.data (R.input t) (R.pulse t))
      (R.state_finite H t ht).symm)
  exact hc.symm.trans he

theorem scalar_dynamics (R : Evolution N n T Λ) (H : ℝ≥0) (i : Fin N) :
    ScalarDynamics H.coe_nonneg (pathCoordinate (R.finitePath H) (.inr (.inl i)))
      (pathCoordinate (R.finiteDriver H) (.inr (.inl i)))
      (fun t ↦ R.data.activity.ν * (R.target i t -
        (pathCoordinate (R.finitePath H) (.inr (.inl i))).IccExtend H.coe_nonneg t)) := by
  let f := fun t ↦ assembledDrift R.data (R.input t) (R.pulse t) (R.state t)
  let j : CoordinateIndex (Fin N) n T Λ := .inr (.inl i)
  let x := pathCoordinate (R.finitePath H) j
  let w := pathCoordinate (R.finiteDriver H) j
  let F := pathCoordinate (forcingInput H.coe_nonneg f
    (R.drift_integrable le_rfl H.coe_nonneg) R.start.val (R.finiteDriver H)) j
  have hi := R.drift_coordinate_integrable j le_rfl H.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hF (t : HorizonTime (H : ℝ)) : F t = mindActivity R.start.val i +
      (∫ s in (0 : ℝ)..(t : ℝ), f s j) + (w t - w ⟨0, le_rfl, H.coe_nonneg⟩) := by
    have hip := R.drift_integrable le_rfl t.property.1
    have hc := proj.intervalIntegral_comp_comm hip
    change (∫ s in (0 : ℝ)..(t : ℝ), f s j) =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) j at hc
    change R.start.val j + (∫ s in (0 : ℝ)..(t : ℝ), f s) j +
      R.driver ⟨t, t.property.1⟩ j = R.start.val j + _ +
      (R.driver ⟨t, t.property.1⟩ j - R.driver 0 j)
    rw [← hc, R.driver_zero]
    simp only [Pi.zero_apply, sub_zero]
  have hx : floorReflection F = x := by
    ext t
    exact congrArg (fun p : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ p t j)
      (R.reflected_eq H)
  have hd := scalarDynamics_of_reflection H.coe_nonneg x w F (fun t ↦ f t j)
    hi (R.start.property.1 i) hF hx
  apply hd.congr_forcing
  intro t ht
  have he : x.IccExtend H.coe_nonneg t = mindActivity (R.state t) i := by
    change Set.IccExtend H.coe_nonneg x t = _
    rw [Set.IccExtend_val H.coe_nonneg x ⟨t, ht.1.le, ht.2.le⟩]
    exact congrArg (fun z ↦ mindActivity z i)
      (R.state_at H ⟨t, ht.1.le, ht.2.le⟩).symm
  change R.data.activity.ν * (R.target i t - mindActivity (R.state t) i) =
    R.data.activity.ν * (R.target i t - x.IccExtend H.coe_nonneg t)
  rw [he]

def activityBlock (R : Evolution N n T Λ) (i : Fin N) (a H : ℝ) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ mindActivity (R.state (a + t)) i, by unfold mindActivity; fun_prop⟩

def innovationBlock (R : Evolution N n T Λ) (i : Fin N) (a H : ℝ) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ R.driver (a + t : ℝ).toNNReal (.inr (.inl i)), by fun_prop⟩

theorem activity_block_dynamics (R : Evolution N n T Λ) (i : Fin N)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) :
    ScalarDynamics hL (activityBlock R i a L) (innovationBlock R i a L)
      (fun t ↦ R.data.activity.ν * (R.target i (a + t) -
        (activityBlock R i a L).IccExtend hL t)) := by
  let H : ℝ≥0 := ⟨a + L, add_nonneg ha hL⟩
  let τ := windowTime a L ha (show a + L ≤ (H : ℝ) from le_rfl)
  let x := pathCoordinate (R.finitePath H) (.inr (.inl i))
  let w := pathCoordinate (R.finiteDriver H) (.inr (.inl i))
  have hd := scalar_window H.coe_nonneg hL x w _ (R.scalar_dynamics H i)
    a ha (show a + L ≤ (H : ℝ) from le_rfl)
  have hx : x.comp τ = activityBlock R i a L := by
    ext t
    exact congrArg (fun z ↦ mindActivity z i) (R.state_at H (τ t)).symm
  have hw : w.comp τ = innovationBlock R i a L := by
    ext t
    change R.driver ⟨a + t, _⟩ (.inr (.inl i)) =
      R.driver (a + t : ℝ).toNNReal (.inr (.inl i))
    exact congrArg (fun u : ℝ≥0 ↦ R.driver u (.inr (.inl i)))
      (Subtype.ext (Real.coe_toNNReal (a + t) (by linarith [t.property.1]))).symm
  change ScalarDynamics hL (x.comp τ) (w.comp τ) _ at hd
  rw [hx, hw] at hd
  apply hd.congr_forcing
  intro t ht
  have hxt : x.IccExtend H.coe_nonneg (a + t) = mindActivity (R.state (a + t)) i := by
    change Set.IccExtend H.coe_nonneg x (a + t) = _
    let u : HorizonTime (H : ℝ) := ⟨a + t, by linarith [ht.1], by
      change a + t ≤ a + L
      linarith [ht.2]⟩
    rw [Set.IccExtend_val H.coe_nonneg x u]
    exact congrArg (fun z ↦ mindActivity z i) (R.state_at H u).symm
  have hblock : (activityBlock R i a L).IccExtend hL t =
      mindActivity (R.state (a + t)) i :=
    Set.IccExtend_val hL (activityBlock R i a L) ⟨t, ht.1.le, ht.2.le⟩
  dsimp only
  rw [hxt, hblock]

end
end MindFormal.A617Settling.Evolution
