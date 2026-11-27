import MindFormal.Run.GroupReplay
import MindFormal.Run.GroupRetainedState
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- Replay records are measurable jointly with their censoring time. The
proof uses countably many integer horizons and the actual censoring theorem. -/
theorem admittedGroup_replay_history_joint (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable (fun p : E.ReplayInput × ℝ≥0 ↦
      ((E.replayData p.1).toFinite p.2).history) := by
  let hist (p : E.ReplayInput × ℝ≥0) (k : ℕ) := fun c : A × Bool ↦
    (⟨censorHistory (p.2 : WithTop ℝ≥0)
      ((((E.replayData p.1).toFinite k).history c).val),
      censorHistory_chronological _ (((E.replayData p.1).toFinite k).history c).property⟩ :
        {h : FiniteActionHistory (Fin (N c.1)) // ChronologicalHistory h})
  have hk (k : ℕ) : Measurable (fun p : E.ReplayInput × ℝ≥0 ↦ hist p k) := by
    apply Measurable.of_eval
    intro c
    exact (measurable_censorHistory.comp
      (measurable_snd.withTop_coe.prodMk
        (measurable_subtype_coe.comp (((measurable_pi_apply c).comp
          (admittedGroup_replay_finite_measurable E k).1).comp measurable_fst)))).subtype_mk
  have hh : Measurable (fun p : (E.ReplayInput × ℝ≥0) × ℕ ↦ hist p.1 p.2) :=
    measurable_from_prod_countable_left hk
  have hn : Measurable (fun p : E.ReplayInput × ℝ≥0 ↦ ⌈(p.2 : ℝ)⌉₊) :=
    (measurable_subtype_coe.comp measurable_snd).nat_ceil
  convert hh.comp (measurable_id.prodMk hn) using 1
  funext p c
  apply Subtype.ext
  exact physicalGroup_history_censor (E.replayData p.1)
    (show p.2 ≤ (⌈(p.2 : ℝ)⌉₊ : ℝ≥0) by exact_mod_cast Nat.le_ceil (p.2 : ℝ)) c

/-- Every member's replayed physical state is jointly measurable in the
primitive inputs and observation time. -/
theorem admittedGroup_replay_state_joint (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable (fun p : E.ReplayInput × ℝ≥0 ↦ fun a ↦ (E.replayData p.1).path a p.2) := by
  apply Measurable.of_eval
  intro a
  exact (continuous_eval.measurable).comp
    (((admittedGroup_replay_path_measurable E a).comp measurable_fst).prodMk measurable_snd)

/-- The replayed world input is jointly measurable after substituting the
constructed native histories into the primitive world program. -/
theorem admittedGroup_replay_input_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : E.ReplayInput × ℝ≥0 ↦ (E.replayData p.1).input p.2 a) := by
  exact (E.world.program_joint a).comp
    ((measurable_fst.snd.prodMk (Measurable.of_eval fun b ↦
      (measurable_pi_apply (b, false)).comp (admittedGroup_replay_history_joint E))).prodMk
        measurable_snd)

end
end MindFormal
