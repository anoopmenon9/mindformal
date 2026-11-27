import MindFormal.Example.A695LogicPaper.Fields

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
open Set A617Judgment.EpisodeFamily NativeCore
variable {N : ℕ}
open scoped NNReal

/-- Compare the complete physical paths before instantiating the solver
records. The hypotheses are primitive data equalities and the neutral
event's bounds, not an assumed live enclosure. -/
theorem live_path_transfer (P : Parameters) (ε α : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (hα : 0 < α) (H : ℝ≥0) (U R : ℝ) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (G : PhysicalGlobalData N 2 Unit Unit) (Q : PhysicalGlobalData N 1 Unit Unit)
    (hG : G.data=liveData P ε α hε hα) (hQ : Q.data=neutralData P)
    (hs : coreState G.start.val=coreState Q.start.val)
    (hw : ∀ t : HorizonTime (H:ℝ),
      coreState (G.driver ⟨t,t.property.1⟩)=coreState (Q.driver ⟨t,t.property.1⟩))
    (hu : ∀ t ∈ Icc (0:ℝ) H,‖Q.input t‖ ≤ U ∧ 0 ≤ Q.input t)
    (ha : ∀ t ∈ Icc (0:ℝ) H,∀ i,Q.input t i ≤ G.input t i ∧
      G.input t i ≤ Q.input t i+ε)
    (hp : ∀ t ∈ Icc (0:ℝ) H,Q.pulse t=0)
    (hb : ∀ t ∈ Icc (0:ℝ) H,‖coreState (Q.state t)‖ ≤ R)
    (he : 2*(transferF (N := N) P U (R+1)*ε*H)*Real.exp (2*transferL (N := N) P U (R+1)*H) < 1) :
    ∀ t ∈ Icc (0:ℝ) H,
      ‖coreState (G.state t)-coreState (Q.state t)‖ ≤
        2*(transferF (N := N) P U (R+1)*ε*H)*Real.exp (2*transferL (N := N) P U (R+1)*H) ∧
      ‖coreState (G.state t)-coreState (Q.state t)‖ < 1 := by
  apply core_comparison G Q H hs hw (transferL_nonneg (N := N) _ _ _)
    (transferF_nonneg (N := N) _ hU (by linarith : (0:ℝ) ≤ R+1)) hε.le
    (by norm_num : (0:ℝ) < 1) ?_ he
  intro t ht hlocal
  have hQbox : ‖coreState (Q.state t)‖ ≤ R+1 := (hb t ht).trans (by linarith)
  have hGbox : ‖coreState (G.state t)‖ ≤ R+1 := by
    have hn := norm_le_norm_sub_add (coreState (G.state t)) (coreState (Q.state t))
    linarith [hb t ht]
  rw [hG,hQ,hp t ht]
  have hf := live_field_comparison P ε α hε hε1 hα hU (by linarith : (0:ℝ) ≤ R+1)
    (Q.input t) (G.input t) (G.pulse t) (G.state t) (Q.state t)
    (hu t ht).1 (hu t ht).2 (ha t ht) (G.pulse_mem t) hGbox hQbox
    (fun i _ ↦ (G.realPath t).property.2 i ())
    (fun i _ ↦ (Q.realPath t).property.2 i ())
  simpa only [mul_comm ε] using hf

end
end MindFormal.A695LogicPaper.Live
