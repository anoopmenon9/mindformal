import MindFormal.Run.ScalarTargetComparison
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

/-! The scalar activity equation on a translated block of the constructed
global run. Targets, innovations and the zero-floor regulator are its own. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activityBlock (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a H : ℝ) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ mindActivity (G.state (a + t)) i, by unfold mindActivity; fun_prop⟩

def innovationBlock (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a H : ℝ) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ G.driver (a + t : ℝ).toNNReal (.inr (.inl i)), by fun_prop⟩

/-- At every nonnegative cut, the original global activity restricted to a
finite block solves the scalar reflected equation with the changing actual
target. No new initial state, innovation, pulse or world is substituted. -/
theorem activity_block_dynamics (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) :
    ScalarDynamics hH (activityBlock G i a H) (innovationBlock G i a H)
      (fun s ↦ G.data.activity.ν * (G.target i (a + s) -
        (activityBlock G i a H).IccExtend hH s)) := by
  let f := fun s ↦ G.data.activity.ν *
    (G.target i (a + s) - mindActivity (G.state (a + s)) i)
  have hi : IntervalIntegrable f volume 0 H := by
    have hd := physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha
      (le_add_of_nonneg_right hH)
    change IntervalIntegrable (fun s ↦ assembledDrift G.data
      (G.input (a + s)) (G.pulse (a + s)) (G.state (a + s)) (.inr (.inl i))) volume 0 H
    simpa only [add_sub_cancel_left, sub_self] using hd.comp_add_left a
  have he (s : ℝ) (hs : s ∈ Icc 0 H) :
      (activityBlock G i a H).IccExtend hH s = mindActivity (G.state (a + s)) i :=
    Set.IccExtend_val hH (activityBlock G i a H) ⟨s, hs⟩
  have hc : IntervalIntegrable (fun s ↦ G.data.activity.ν *
      (G.target i (a + s) - (activityBlock G i a H).IccExtend hH s)) volume 0 H := by
    apply hi.congr
    intro s hs
    rw [uIoc_of_le hH] at hs
    change f s = G.data.activity.ν *
      (G.target i (a + s) - (activityBlock G i a H).IccExtend hH s)
    rw [he s ⟨hs.1.le, hs.2⟩]
  let k : C(HorizonTime H, ℝ) :=
    ⟨fun t ↦ G.realPush (a + t) i - G.realPush a i, by fun_prop⟩
  have hp := physicalGlobal_reflection_field G i
  refine ⟨hc, ⟨k, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [k]
  · intro s t hst
    exact sub_le_sub_right (hp.2.2.1 (add_nonneg ha s.property.1)
      (add_nonneg ha t.property.1) (add_le_add le_rfl (show (s : ℝ) ≤ t from hst))) _
  · intro s t hst hpos
    change G.realPush (a + s) i - _ = G.realPush (a + t) i - _
    congr 1
    apply hp.2.2.2 (a + s) (a + t) (add_nonneg ha s.property.1)
      (add_le_add le_rfl (show (s : ℝ) ≤ t from hst))
    intro u hu
    let v : HorizonTime H := ⟨u - a, by linarith only [hu.1, s.property.1],
      by linarith only [hu.2, t.property.2]⟩
    have hv := hpos v ⟨by change (s : ℝ) ≤ u - a; linarith only [hu.1],
      by change u - a ≤ (t : ℝ); linarith only [hu.2]⟩
    simpa only [activityBlock, ContinuousMap.coe_mk, v, add_sub_cancel] using hv
  · intro t
    have hinc := G.activity_increment i ha
      (le_add_of_nonneg_right t.property.1)
    have htrans := intervalIntegral.integral_comp_add_left
      (fun s ↦ G.data.activity.ν * (G.target i s - mindActivity (G.state s) i))
      a (a := 0) (b := (t : ℝ))
    simp only [add_zero] at htrans
    have heq : (∫ s in (0 : ℝ)..(t : ℝ), G.data.activity.ν *
        (G.target i (a + s) - (activityBlock G i a H).IccExtend hH s)) =
        ∫ s in a..(a + t), G.data.activity.ν *
          (G.target i s - mindActivity (G.state s) i) := by
      rw [← htrans]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [he s ⟨hs.1, hs.2.trans t.property.2⟩]
    rw [heq]
    change mindActivity (G.state (a + t)) i = mindActivity (G.state (a + 0)) i + _ +
      (G.driver (a + t : ℝ).toNNReal (.inr (.inl i)) -
        G.driver (a + 0 : ℝ).toNNReal (.inr (.inl i))) +
      (G.realPush (a + t) i - G.realPush a i)
    simp only [add_zero]
    linarith
  · intro t
    exact (G.realPath (a + t)).property.1 i

/-- Every native block dominates the constructed zero-target reflected OU
started at zero, with exactly its own activity innovation. The actual
target remains adapted and may switch at every native input or pulse event. -/
theorem activity_block_lower_OU (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (t : HorizonTime H) :
    scalarOU hH ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ 0 0
      (innovationBlock G i a H) t ≤ activityBlock G i a H t := by
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  apply scalar_same_innovation_order hH _ _ (innovationBlock G i a H) _ _
    (scalarOU_dynamics hH ν 0 (by norm_num : (0 : ℝ) ≤ 0) _)
    (activity_block_dynamics G i ha hH) t
  · rw [scalarOU_initial hH ν 0 (by norm_num : (0 : ℝ) ≤ 0)]
    exact (G.realPath (a + 0)).property.1 i
  · intro s _ hs
    have hleft := Set.IccExtend_val hH
      (scalarOU hH ν 0 0 (innovationBlock G i a H)) s
    have hright := Set.IccExtend_val hH (activityBlock G i a H) s
    change (scalarOU hH ν 0 0 (innovationBlock G i a H)).IccExtend hH s = _ at hleft
    change (activityBlock G i a H).IccExtend hH s = _ at hright
    rw [hleft, hright]
    change G.data.activity.ν * (0 - _) ≤ G.data.activity.ν * (G.target i (a + s) - _)
    apply mul_le_mul_of_nonneg_left _ G.data.activity.ν_pos.le
    linarith [(G.target_bounds i (a + s)).1]

end
end MindFormal.A617Settling
