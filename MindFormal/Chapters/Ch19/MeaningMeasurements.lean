import MindFormal.Chapters.Ch19.MeaningProbability
import MindFormal.Tools.ContinuousReadEvents
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The first fixed-carrier read is attained whenever finite. -/
theorem firstRole_attained (E : StateExperiment Ω N n T Λ J) (role : Role)
    (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) {t : ℝ≥0}
    (ht : firstRole E role cue carriers bar ω = t) :
    (0 : WithBot ℝ) ≤ roleMargin role cue carriers (margin E ω bar t) := by
  obtain ⟨i,hi⟩ := nativeTime_attained
    (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar) ht
  rw [roleMargin, carrierMargin_nonneg]
  refine ⟨i,i.property,?_⟩
  have he : margin E ω bar t = (fun j ↦ (E.supportHistory ω).x t j - bar) :=
    funext (margin_eq_activity E ω bar t.coe_nonneg)
  rw [he]
  exact hi

/-- AS2.4's actual single-mind event is measurable on every closed
interval, including a single observation time. Carriers are fixed. -/
theorem unrecognized_interval_measurable_own (E : StateExperiment Ω N n T Λ J)
    (bar : ℝ) (cue : Fin N) (carriers : Finset (Fin N)) (a b : ℝ≥0) :
    MeasurableSet {ω | ∀ t ∈ Icc a b, unrecognized cue carriers (margin E ω bar t)} := by
  have he (ω : Ω) (t : ℝ≥0) : margin E ω bar t =
      (fun i ↦ (E.supportHistory ω).x t i - bar) :=
    funext (margin_eq_activity E ω bar t.coe_nonneg)
  simp only [he, unrecognized]
  exact measurableSet_unrecognized_interval
    (fun t ω i ↦ (E.supportHistory ω).x t i - bar)
    (fun i t ↦ (Readiness.activity_adapted E i t).sub stronglyMeasurable_const)
    (fun ω i ↦ (Readiness.activity_continuous E ω i).sub continuous_const) cue carriers a b

variable {A : Type*} [Fintype A] [Nonempty A] {Ns ns : A → ℕ} {Ts Λs : A → Type*}
  [∀ a, Fintype (Ts a)] [∀ a, Fintype (Λs a)]

theorem groupActivityMargin_adapted (E : AdmittedGroup Ω A Ns ns Ts Λs J)
    (bar : A → ℝ) (a : A) (i : Fin (Ns a)) :
    StronglyAdapted E.ground.filtration (fun t ω ↦ groupActivityMargin E bar t ω a i) := by
  intro t
  have hm := (physicalGroup_adapted_stopping E.data).1 a t
  have hx := (measurable_pi_apply (.inr (.inl i))).comp
    (measurable_subtype_coe.comp hm)
  exact (hx.sub measurable_const).stronglyMeasurable

/-- AS2.4's actual group event is measurable on every closed interval,
for any selected recipients with their own fixed carrier sets. -/
theorem unrecognized_interval_measurable_group (E : AdmittedGroup Ω A Ns ns Ts Λs J)
    (bar : A → ℝ) (cue : (a : A) → Fin (Ns a))
    (carriers : (a : A) → Finset (Fin (Ns a))) (recipients : Finset A) (a b : ℝ≥0) :
    MeasurableSet {ω | ∀ k ∈ recipients, ∀ t ∈ Icc a b,
      unrecognized (cue k) (carriers k) (groupActivityMargin E bar t ω k)} := by
  have hm k := measurableSet_unrecognized_interval (fun t ω ↦ groupActivityMargin E bar t ω k)
    (groupActivityMargin_adapted E bar k) (fun ω ↦ groupActivityMargin_continuous E bar ω k)
    (cue k) (carriers k) a b
  convert (MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ : k ∈ recipients ↦ hm k) using 1
  ext ω
  simp only [mem_iInter, mem_ofPred_eq, unrecognized]

end
end MindFormal.Awareness
