import MindFormal.Chapters.Ch13.Choice
import MindFormal.Chapters.Ch03.ClauseProofs
import MindFormal.Equations.NativeComparison
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RT1.1's current-vector requirement. An empty qualifying set has value
infinity, never the real infimum of the empty set. -/
def requirement (E : StateExperiment Ω N n T Λ J) (v : Fin n → T → ℝ) : WithTop ℝ :=
  requirementTop (fun x ↦ physicalReadReal E.mind.reads.output x v) E.mind.reads.actionBar

/-- Admission supplies monotonicity and continuity; the threshold equivalence
is proved for every current vector value and every nonnegative activity. -/
theorem requirement_iff (E : StateExperiment Ω N n T Λ J)
    (v : Fin n → T → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    requirement E v ≤ (x : WithTop ℝ) ↔
      E.mind.reads.actionBar ≤ physicalReadReal E.mind.reads.output x v := by
  let f := fun x ↦ physicalReadReal E.mind.reads.output x v
  have hc : Continuous f := by unfold f physicalReadReal; fun_prop
  have hm : MonotoneOn f (Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    have h := E.admission.output_activity_monotone v
      (show (⟨a,ha⟩ : ℝ≥0) ≤ ⟨b,hb⟩ from hab)
    change E.mind.reads.output ⟨(a,v),ha⟩ ≤ E.mind.reads.output ⟨(b,v),hb⟩ at h
    dsimp only [f,physicalReadReal]
    simpa only [max_eq_left ha,max_eq_left hb] using h
  unfold requirement requirementTop
  by_cases hn : {z | 0 ≤ z ∧ E.mind.reads.actionBar ≤ f z}.Nonempty
  · rw [ite_eq_left hn,WithTop.coe_le_coe]
    exact ((score_threshold hc hm hn).2 x hx).symm
  · rw [ite_eq_right hn]
    exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top x))
      (not_le_of_gt (score_empty hn x hx))

/-- The actual masked guard qualifies exactly when the actual activity
crosses the requirement of the current full vector value. -/
theorem qualification_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i : Fin N) :
    0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ↔
      E.mind.reads.outputs i = true ∧
        requirement E ((E.supportHistory ω).v t i) ≤ ((E.supportHistory ω).x t i : WithTop ℝ) := by
  let G := E.supportHistory ω
  have hr := requirement_iff E (G.v t i) (G.x t i) ((G.realPath t).property.1 i)
  have he : physicalReadReal E.mind.reads.output (G.x t i) (G.v t i) =
      E.mind.reads.output (physicalReadState i (G.realPath t)) :=
    physicalReadReal_eq E.mind.reads.output (G.realPath t) i
  rw [he] at hr
  change (0 ≤ if E.mind.reads.outputs i then
    E.mind.reads.output (physicalReadState i (G.realPath t)) - E.mind.reads.actionBar else -1) ↔ _
  rw [hr]
  cases E.mind.reads.outputs i <;> simp

/-- RT1.1 on every native search of the own-noise run. The time is the
first eligible requirement crossing; current scores and fixed priority
resolve its label, including an already-qualified release. -/
theorem first_requirement_own (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (H : ℝ≥0) (k : ℕ) (t : ℝ) (i : Fin N) :
    let G := E.supportHistory ω
    let S := (G.native H false).search k
    S.event = some (t,i) ↔
      (G.native H false).release k ≤ t ∧ t ≤ H ∧
      (E.mind.reads.outputs i = true ∧ requirement E (G.v t i) ≤ (G.x t i : WithTop ℝ)) ∧
      (∀ s, (G.native H false).release k ≤ s → s < t → ∀ j,
        E.mind.reads.outputs j = true → (G.x s j : WithTop ℝ) < requirement E (G.v s j)) ∧
      (∀ j, E.mind.reads.outputs j = true → requirement E (G.v t j) ≤ (G.x t j : WithTop ℝ) →
        G.reads.scores false (G.realPath t) j ≤ G.reads.scores false (G.realPath t) i) ∧
      (∀ j, E.mind.reads.outputs j = true → requirement E (G.v t j) ≤ (G.x t j : WithTop ℝ) →
        G.reads.scores false (G.realPath t) j = G.reads.scores false (G.realPath t) i → i ≤ j) := by
  dsimp only
  rw [native_event_iff]
  simp only [← not_le, qualification_own, not_and, and_imp]

/-- An empty masked qualification set throughout the actual eligible
interval is exactly deferral, also when no content is an output. -/
theorem no_requirement_own (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (H : ℝ≥0) (k : ℕ) :
    (((E.supportHistory ω).native H false).search k).event = none ↔
      ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H, ∀ i,
        E.mind.reads.outputs i = true → ((E.supportHistory ω).x t i : WithTop ℝ) <
          requirement E ((E.supportHistory ω).v t i) := by
  rw [native_none_iff]
  simp only [← not_le, qualification_own, not_and]

end
end MindFormal.Choice
