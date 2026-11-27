import MindFormal.Run.PendingLearning
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Prefix comparison on the original global state. Finite restriction and
translation are identities of that state and driver, rather than a new run. -/
theorem PhysicalGlobalData.compare_before (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ))
    {dr : MindDriftData (Fin N) n T Λ}
    (R : LearningReference dr ⟨(H : ℝ)-c,sub_nonneg.mpr c.property.2⟩)
    (cap : HorizonTime ((H : ℝ)-c)) {d0 b L Δ room : ℝ}
    (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖G.state c-R.start.val‖ ≤ d0)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 ((H : ℝ)-c))
    (hbudget : ∀ t,t ≤ cap → (∫ s in (0 : ℝ)..(t : ℝ),m s) ≤ Δ)
    (hnoise : ∀ t,t ≤ cap →
      (∀ s,s ≤ t → ‖G.state (c+s)-R.path s‖ ≤ room) →
      ∀ s,s ≤ t → ‖G.driver ((c : ℝ)+s).toNNReal-G.driver (c : ℝ).toNNReal‖ ≤ b)
    (hlocal : ∀ t,t ≤ cap → ∀ z : MindState (Fin N) n T Λ,
      PhysicalMindState z → ‖z-R.path t‖ ≤ room →
      ‖assembledDrift G.data (G.input (c+t)) (G.pulse (c+t)) z-
        learningForcing dr (sub_nonneg.mpr c.property.2) R.input R.mode R.path t‖ ≤
        L*‖z-R.path t‖+m t)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*((H : ℝ)-c)) < room) :
    ∀ t,t ≤ cap →
      ‖G.state (c+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*((H : ℝ)-c)) ∧
      ‖G.state (c+t)-R.path t‖ < room := by
  let D := G.toFinite H
  let x := D.response D.coupledHistory
  have hx : PhysicalFixedSolution H.coe_nonneg G.data
      (D.world.input (D.coupledHistory false).val)
      (historyPulse (D.pause true) (D.coupledHistory true).val)
      D.start.val D.driver x := physical_response_spec D D.coupledHistory
  have hstate (t : HorizonTime (H : ℝ)) : x t=G.state t :=
    ((physicalGlobal_state_eq G H t t.property).trans
      (Set.IccExtend_val H.coe_nonneg x t)).symm
  have hdriver (t : HorizonTime (H : ℝ)) : D.driver t=G.driver (t : ℝ).toNNReal := by
    change G.driver ⟨t,t.property.1⟩=G.driver (t : ℝ).toNNReal
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
  have hs (t : HorizonTime ((H : ℝ)-c)) : shiftPath c x t=G.state (c+t) :=
    hstate (shiftTime c t)
  have hw (t : HorizonTime ((H : ℝ)-c)) :
      shiftDriver c D.driver t=G.driver ((c : ℝ)+t).toNNReal-G.driver (c : ℝ).toNNReal := by
    change D.driver (shiftTime c t)-D.driver c=_
    rw [hdriver,hdriver]
    rfl
  have he := hx.compare_before c R cap hd0 hb hL hΔ (by simpa only [hstate] using hstart)
    m hm hbudget (by
      intro t ht hh s hst
      rw [hw]
      exact hnoise t ht (fun v hv ↦ by simpa only [hs] using hh v hv) s hst)
    (by
      intro t ht z hz he
      have hct : (c : ℝ)+t ∈ Icc 0 (H : ℝ) :=
        ⟨add_nonneg c.property.1 t.property.1,by linarith [t.property.2]⟩
      have hu := physicalGlobal_input_eq G H (c+t) hct
      have hq := funext (physicalGlobal_pulse_eq G H (c+t) hct)
      change G.input (c+t)=D.world.input (D.coupledHistory false).val (c+t) at hu
      change G.pulse (c+t)=historyPulse (D.pause true) (D.coupledHistory true).val (c+t) at hq
      rw [← hu,← hq]
      exact hlocal t ht z hz he) hroom
  simpa only [hs] using he

/-- Fixed-duration form of the same pending comparison. The start is the
attained full state and the noise is its original increment. -/
theorem PhysicalGlobalData.compare_window_before (G : PhysicalGlobalData N n T Λ)
    (p H : ℝ≥0) {dr : MindDriftData (Fin N) n T Λ}
    (R : LearningReference dr H) (cap : HorizonTime (H : ℝ)) {d0 b L Δ room : ℝ}
    (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖G.state p-R.start.val‖ ≤ d0)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ t,t ≤ cap → (∫ s in (0 : ℝ)..(t : ℝ),m s) ≤ Δ)
    (hnoise : ∀ t,t ≤ cap →
      (∀ s,s ≤ t → ‖G.state ((p : ℝ)+s)-R.path s‖ ≤ room) →
      ∀ s,s ≤ t → ‖G.driver ((p : ℝ)+s).toNNReal-G.driver p‖ ≤ b)
    (hlocal : ∀ t,t ≤ cap → ∀ z : MindState (Fin N) n T Λ,
      PhysicalMindState z → ‖z-R.path t‖ ≤ room →
      ‖assembledDrift G.data (G.input ((p : ℝ)+t)) (G.pulse ((p : ℝ)+t)) z-
        learningForcing dr H.coe_nonneg R.input R.mode R.path t‖ ≤
        L*‖z-R.path t‖+m t)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*H) < room) :
    ∀ t,t ≤ cap →
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*H) ∧
      ‖G.state ((p : ℝ)+t)-R.path t‖ < room := by
  let c : HorizonTime (p+H : ℝ≥0) :=
    ⟨p,p.coe_nonneg,by simp only [NNReal.coe_add]; linarith [H.coe_nonneg]⟩
  let K : ℝ≥0 := ⟨((p+H : ℝ≥0) : ℝ)-c,sub_nonneg.mpr c.property.2⟩
  have he := G.compare_before (p+H) c (dr := dr)
  change ∀ (R : LearningReference dr K) (cap : HorizonTime (K : ℝ))
      {d0 b L Δ room : ℝ}, 0 ≤ d0 → 0 ≤ b → 0 ≤ L → 0 ≤ Δ →
      ‖G.state p-R.start.val‖ ≤ d0 →
      ∀ m : ℝ → ℝ, IntervalIntegrable m volume 0 K →
      (∀ t,t ≤ cap → (∫ s in (0 : ℝ)..(t : ℝ),m s) ≤ Δ) →
      (∀ t,t ≤ cap → (∀ s,s ≤ t → ‖G.state ((p : ℝ)+s)-R.path s‖ ≤ room) →
        ∀ s,s ≤ t → ‖G.driver ((p : ℝ)+s).toNNReal-G.driver (p : ℝ).toNNReal‖ ≤ b) →
      (∀ t,t ≤ cap → ∀ z : MindState (Fin N) n T Λ,
        PhysicalMindState z → ‖z-R.path t‖ ≤ room →
        ‖assembledDrift G.data (G.input ((p : ℝ)+t)) (G.pulse ((p : ℝ)+t)) z-
          learningForcing dr K.coe_nonneg R.input R.mode R.path t‖ ≤
          L*‖z-R.path t‖+m t) →
      2*(d0+b+Δ)*Real.exp (2*L*K) < room → ∀ t,t ≤ cap →
        ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*K) ∧
        ‖G.state ((p : ℝ)+t)-R.path t‖ < room at he
  have hK : K=H := by
    apply Subtype.ext
    change ((p+H : ℝ≥0) : ℝ)-(p : ℝ)=(H : ℝ)
    simp only [NNReal.coe_add]
    ring
  rw [hK] at he
  simp only [Real.toNNReal_coe] at he
  exact he R cap hd0 hb hL hΔ hstart m hm hbudget hnoise hlocal hroom

end
end MindFormal
