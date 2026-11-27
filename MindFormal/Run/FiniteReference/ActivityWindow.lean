import MindFormal.Run.RestartedActivity
import MindFormal.Tools.IntegralShift
import MindFormal.Tools.ForcedCorridor
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Projection and restart of the actual full reflected equation. This is
an identity of the original run, not a new activity solution or innovation. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem PhysicalGlobalData.activity_window_equation
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : HorizonTime (H : ℝ)) :
    ∃ (f : ℝ → Fin N → ℝ) (hf : IntervalIntegrable f volume 0 ((H : ℝ)-c))
      (w x : C(HorizonTime ((H : ℝ)-c), Fin N → ℝ)),
      reflectedForcing (sub_nonneg.mpr c.property.2) (fun _ ↦ true) f hf
        (mindActivity (G.state c)) w = x ∧
      ∀ t, x t = mindActivity (G.state (c+t)) ∧
        (∀ i, w t i = G.driver ((c : ℝ)+t).toNNReal (.inr (.inl i))-
          G.driver (c : ℝ).toNNReal (.inr (.inl i))) ∧
        ∀ i, f t i = G.data.activity.ν*(G.target i (c+t)-x t i) := by
  let D := G.toFinite H
  let z := D.response D.coupledHistory
  let f := fun u ↦ assembledDrift G.data (D.coupledInput u) (D.coupledMode u)
    (z.IccExtend H.coe_nonneg u)
  obtain ⟨_,_,hf,he⟩ := physical_response_spec D D.coupledHistory
  have he' : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = z := he
  let p : Fin N → CoordinateIndex (Fin N) n T Λ := fun i ↦ .inr (.inl i)
  let fs := fun u ↦ f (c+u)
  have hfs := forcing_shift_integrable H.coe_nonneg c f hf
  let fp := fun u i ↦ fs u (p i)
  have hfp := forcing_project_integrable p hfs
  let ws := shiftDriver c D.driver
  let xp := projectPath p (shiftPath c z)
  let wp := projectPath p ws
  have hs := reflectedForcing_shift H.coe_nonneg c mindFloor f hf D.start.val D.driver
  rw [he'] at hs
  have hp := reflectedForcing_project (sub_nonneg.mpr c.property.2) p mindFloor fs hfs (z c) ws
  rw [hs] at hp
  have hstart : (z c) ∘ p = mindActivity (G.state c) := by
    funext i
    exact G.window_activity H i c
  have hfloor : mindFloor ∘ p = fun _ ↦ true := rfl
  rw [hstart,hfloor] at hp
  refine ⟨fp,hfp,wp,xp,hp.symm,fun t ↦ ?_⟩
  have htime : (c : ℝ)+t ∈ Icc 0 (H : ℝ) :=
    ⟨by linarith [c.property.1,t.property.1],by linarith [t.property.2]⟩
  have hxt : xp t = mindActivity (G.state (c+t)) := by
    funext i
    exact G.shift_activity H c i t
  refine ⟨hxt,fun i ↦ ?_,fun i ↦ ?_⟩
  · change D.driver (shiftTime c t) (p i)-D.driver c (p i) = _
    change pathCoordinate (G.toFinite H).driver (.inr (.inl i)) (shiftTime c t)-
      pathCoordinate (G.toFinite H).driver (.inr (.inl i)) c = _
    rw [G.window_driver H i (shiftTime c t),G.window_driver H i c]
    rfl
  · have hst : z.IccExtend H.coe_nonneg (c+t) = G.state (c+t) :=
      (physicalGlobal_state_eq G H (c+t) htime).symm
    have hin : D.coupledInput (c+t) = G.input (c+t) :=
      (physicalGlobal_input_eq G H (c+t) htime).symm
    have hq : D.coupledMode (c+t) = G.pulse (c+t) :=
      (funext (physicalGlobal_pulse_eq G H (c+t) htime)).symm
    change assembledDrift G.data (D.coupledInput (c+t)) (D.coupledMode (c+t))
      (z.IccExtend H.coe_nonneg (c+t)) (.inr (.inl i)) = _
    rw [hst,hin,hq,hxt]
    rfl

/-- The same identity with an explicitly named window length. This only
transports the horizon equality; it adds no equation or probability premise. -/
theorem PhysicalGlobalData.activity_window_equation_length
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : HorizonTime (H : ℝ))
    (h : ℝ) (hh : 0 ≤ h) (hlen : (H : ℝ)-(c : ℝ) = h) :
    ∃ (f : ℝ → Fin N → ℝ) (hf : IntervalIntegrable f volume 0 h)
      (w x : C(HorizonTime h, Fin N → ℝ)),
      reflectedForcing hh (fun _ ↦ true) f hf (mindActivity (G.state c)) w = x ∧
      ∀ t, x t = mindActivity (G.state (c+t)) ∧
        (∀ i, w t i = G.driver ((c : ℝ)+t).toNNReal (.inr (.inl i))-
          G.driver (c : ℝ).toNNReal (.inr (.inl i))) ∧
        ∀ i, f t i = G.data.activity.ν*(G.target i (c+t)-x t i) := by
  subst h
  exact G.activity_window_equation H c

end
end MindFormal
