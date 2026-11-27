import MindFormal.Run.A695LearningValue.ControlledCorridor
import MindFormal.Run.PhysicalShift
import MindFormal.Tools.ReceiptTiming.ReferenceReflection
import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A short continuation stays in a complete state box around a
physical entering center. The computed drift bill includes I, both II
writers, every III element and D4. The actual solution may already have
a long native history; `PhysicalFixedSolution.shift` supplies its equation.
No frozen writer or observed box membership is a premise. -/
theorem fixed_short_box_uniform {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (start : MindState (Fin N) n T Λ)
    (w x : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x)
    (center : PhysicalState N n T Λ) {B C d0 dw : ℝ}
    (hC : 0 < C) (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw)
    (hc : ‖center.val‖ ≤ B)
    (hs : ‖start - center.val‖ ≤ d0)
    (hw : ∀ t, ‖w t‖ ≤ dw)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ t ∈ Icc 0 H, ∀ z, ‖z‖ ≤ B + C → (∀ i, 0 ≤ mindTrace z i) →
      ‖assembledDrift d (u t) (q t) z‖ ≤ M)
    (hclose : 2 * (d0 + dw + M * H) < C) :
    ∀ t, ‖x t-center.val‖ ≤ 2*(d0+dw+M*H) ∧
      ‖x t-center.val‖ < C := by
  let y : C(HorizonTime H,MindState (Fin N) n T Λ) := ContinuousMap.const _ center.val
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  obtain ⟨hx0,hxp,hf,he⟩ := hx
  have hy : reflectedForcing hH mindFloor (fun _ ↦ 0) intervalIntegrable_const
      center.val 0=y := by
    apply ReceiptTiming.integral_reference_reflected
    · intro t
      simp [y]
    · intro t c hf
      rcases c with ij | (i | (iba | il))
      · simp [mindFloor] at hf
      · exact center.property.1 i
      · simp [mindFloor] at hf
      · simp [mindFloor] at hf
  have hlocal (t : HorizonTime H) (ht : ‖x t-y t‖ ≤ C) :
      ‖f t-(0:MindState (Fin N) n T Λ)‖ ≤ 0*‖x t-y t‖+M := by
    have hb : ‖x t‖ ≤ B+C := by
      have hh := norm_le_norm_sub_add (x t) center.val
      change ‖x t-center.val‖ ≤ C at ht
      linarith
    have hh := bound t t.property (x t) hb (hxp t).2
    dsimp only [f]
    rw [show x.IccExtend hH (t:ℝ)=x t from Set.IccExtend_val hH x t]
    simpa only [sub_zero,zero_mul,zero_add] using hh
  have hb (t : HorizonTime H) : (∫ _s in (0:ℝ)..(t:ℝ),M) ≤ M*H := by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right t.property.2 hM
  have hz : ‖x ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩‖ < C := by
    rw [hx0]
    exact hs.trans_lt (by nlinarith [mul_nonneg hM hH])
  simpa only [y,ContinuousMap.const_apply,zero_mul,mul_zero,Real.exp_zero,mul_one] using
    reflectedForcing_corridor_closed hH mindFloor f (fun _ ↦ 0) hf
      intervalIntegrable_const start center.val w 0 x y he hy hd0 hdw le_rfl
      (mul_nonneg hM hH) hs (fun _ _ t _ ↦ by simpa using hw t)
      (fun _ ↦ M) intervalIntegrable_const hb hlocal hz (by simpa using hclose)

theorem global_short_box_uniform (G : PhysicalGlobalData N n T Λ) {a H : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (center : PhysicalState N n T Λ)
    {B C d0 dw : ℝ} (hC : 0 < C)
    (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hc : ‖center.val‖ ≤ B)
    (hs : ‖G.state a - center.val‖ ≤ d0)
    (hw : ∀ t ∈ Icc a (a + H),
      ‖G.driver t.toNNReal - G.driver a.toNNReal‖ ≤ dw)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ t ∈ Icc a (a + H), ∀ z, ‖z‖ ≤ B + C → (∀ i, 0 ≤ mindTrace z i) →
      ‖assembledDrift G.data (G.input t) (G.pulse t) z‖ ≤ M)
    (hclose : 2 * (d0 + dw + M * H) < C) :
    ∀ t ∈ Icc a (a + H), ‖G.state t - center.val‖ < C := by
  let K : ℝ≥0 := ⟨a + H,add_nonneg ha hH⟩
  let D := G.toFinite K
  let c : HorizonTime (K : ℝ) := ⟨a,ha,by change a ≤ a + H; linarith⟩
  let x := D.response D.coupledHistory
  have hKH : (K : ℝ) - c = H := by change (a + H) - a = H; ring
  have hxe (s : HorizonTime (K : ℝ)) : x s = G.state s := by
    exact ((physicalGlobal_state_eq G K s s.property).trans
      (Set.IccExtend_val K.coe_nonneg x s)).symm
  have hue (s : ℝ) (hs : s ∈ Icc 0 (K : ℝ)) :
      D.world.input (D.coupledHistory false).val s = G.input s :=
    (physicalGlobal_input_eq G K s hs).symm
  have hw0 (s : HorizonTime (K : ℝ)) : D.driver s = G.driver (s : ℝ).toNNReal := by
    change G.driver ⟨s,s.property.1⟩ = _
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ s.property.1).symm
  have he := fixed_short_box_uniform (sub_nonneg.mpr c.property.2) G.data
    (fun t ↦ D.world.input (D.coupledHistory false).val (c + t))
    (fun t ↦ historyPulse (D.pause true) (D.coupledHistory true).val (c + t))
    (x c) (shiftDriver c D.driver) (shiftPath c x)
    ((physical_response_spec D D.coupledHistory).shift c) center
    hC hd0 hdw hc
    (by rw [hxe]; exact hs)
    (by
      intro t
      change ‖D.driver (shiftTime c t) - D.driver c‖ ≤ dw
      rw [hw0,hw0]
      have htH : (t : ℝ) ≤ H := t.property.2.trans_eq hKH
      exact hw _ ⟨by change a ≤ a + t; linarith [t.property.1],
        by change a + t ≤ a + H; linarith⟩)
    M hM
    (by
      intro t ht z hz hzr
      have hct : (c : ℝ) + t ∈ Icc 0 (K : ℝ) :=
        ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [hue _ hct]
      have hqe : historyPulse (D.pause true) (D.coupledHistory true).val ((c:ℝ)+t) =
          G.pulse ((c:ℝ)+t) := (funext (physicalGlobal_pulse_eq G K _ hct)).symm
      rw [hqe]
      exact bound _ ⟨by change a ≤ a+t; linarith [ht.1],hct.2⟩ z hz hzr)
    (by simpa only [hKH] using hclose)
  intro t ht
  let s : HorizonTime ((K : ℝ) - c) := ⟨t - a,by linarith [ht.1],by
    rw [hKH]; linarith [ht.2]⟩
  have hsx : shiftPath c x s = G.state t := by
    rw [show shiftPath c x s = x (shiftTime c s) from rfl,hxe]
    congr 1
    change a + (t - a) = t
    ring
  rw [← hsx]
  exact (he s).2


end
end MindFormal.A695LearningValue
