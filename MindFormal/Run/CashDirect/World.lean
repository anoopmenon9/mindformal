import MindFormal.Run.ConditionalRoutes.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- Every completed answer is visible to the ongoing strict-past world.
There is no artificial delay of the feedback until the experiment ends. -/
def feedbackInput (presentation : ℝ → Fin N → ℝ) (H scale : ℝ)
    (yes no port : Fin N) (p : ℝ × FiniteActionHistory (Fin N)) (i : Fin N) : ℝ :=
  presentation p.1 i + if i=port then
    scale*ConditionalRoutes.answerObservation 0 H yes no p.2 else 0

theorem feedback_measurable {presentation : ℝ → Fin N → ℝ}
    (hp : Measurable presentation) (H scale : ℝ) (yes no port : Fin N) :
    Measurable (feedbackInput presentation H scale yes no port) := by
  classical
  apply Measurable.of_eval
  intro i
  have hleft : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ presentation p.1 i) :=
    ((measurable_pi_apply i).comp hp).comp
    (measurable_fst : Measurable (Prod.fst : ℝ × FiniteActionHistory (Fin N) → ℝ))
  by_cases hi : i=port
  · have hr : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
        scale*ConditionalRoutes.answerObservation 0 H yes no p.2) :=
      ((ConditionalRoutes.answerObservation_measurable 0 H yes no).comp
        measurable_snd).const_mul scale
    convert hleft.add hr using 1
    ext p
    simp only [feedbackInput,ite_eq_left hi,Pi.add_apply]
  · convert hleft using 1
    ext p
    simp only [feedbackInput,ite_eq_right hi,add_zero]

theorem feedback_bounds {presentation : ℝ → Fin N → ℝ} {scale cap : ℝ}
    (hp : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ cap) (hs : 0 ≤ scale)
    (H : ℝ) (yes no port : Fin N) (p : ℝ × FiniteActionHistory (Fin N)) (i : Fin N) :
    0 ≤ feedbackInput presentation H scale yes no port p i ∧
      feedbackInput presentation H scale yes no port p i ≤ cap+3*scale := by
  have ho := ConditionalRoutes.answerObservation_bounds 0 H yes no p.2
  have hpi := hp p.1 i
  unfold feedbackInput
  split_ifs <;> constructor <;> nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def feedbackWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (sensed : I.sensed = Finset.univ)
    (presentation : ℝ → Fin N → ℝ) (hp : Measurable presentation)
    (H scale cap : ℝ) (yes no port : Fin N) (hs : 0 ≤ scale) (hcap : 0 ≤ cap)
    (hpres : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ cap) :
    ConstructedWorld I G where
  world := fun t h _ ↦ feedbackInput presentation H scale yes no port (t,h)
  causal := {
    joint := (feedback_measurable hp H scale yes no port).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (feedback_measurable hp H scale yes no port).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨cap+3*scale,by positivity,fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ cap+3*scale)).mpr fun i ↦ by
          change ‖feedbackInput presentation H scale yes no port (t,actionPast t h) i‖ ≤ _
          rw [Real.norm_eq_abs,abs_of_nonneg (feedback_bounds hpres hs H yes no port _ i).1]
          exact (feedback_bounds hpres hs H yes no port _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦
    (feedback_bounds hpres hs H yes no port (t,actionPast t h) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (sensed.symm ▸ Finset.mem_univ i))

end
end MindFormal.CashDirect
