import MindFormal.Run.SupportRecords
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! Finite stopping cuts of the original action schedule. Censoring at a
deadline supplies a finite cut even when an output is absent; a successful
act before the deadline retains exactly its actual time. -/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def actCut (E : StateExperiment Ω N n T Λ J) (k : ℕ) (D : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (((E.supportHistory ω).hitTime false k).untopD D) D

theorem actCut_coe (E : StateExperiment Ω N n T Λ J) (k : ℕ) (D : ℝ≥0) (ω : Ω) :
    (actCut E k D ω : WithTop ℝ≥0) = min ((E.supportHistory ω).hitTime false k) D := by
  unfold actCut
  cases (E.supportHistory ω).hitTime false k with
  | top =>
    change (min D D : ℝ≥0) = min (⊤ : WithTop ℝ≥0) D
    rw [min_self]
    exact (min_eq_right le_top).symm
  | coe s => exact WithTop.coe_min _ _

theorem actCut_stopping (E : StateExperiment Ω N n T Λ J) (k : ℕ) (D : ℝ≥0) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (actCut E k D ω : WithTop ℝ≥0)) := by
  simp_rw [actCut_coe]
  exact ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.2.2
    false k).min_const D

theorem actCut_le (E : StateExperiment Ω N n T Λ J) (k : ℕ) (D : ℝ≥0) (ω : Ω) :
    actCut E k D ω ≤ D := min_le_right _ _

theorem actCut_event (E : StateExperiment Ω N n T Λ J) (k : ℕ) (D H : ℝ≥0)
    (ω : Ω) (t : ℝ) (i : Fin N)
    (he : (((E.supportHistory ω).native H false).search k).event = some (t, i))
    (ht : t ≤ D) : (actCut E k D ω : ℝ) = t := by
  have he' := he
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he'
  have hg : (E.supportHistory ω).event false k = some (t, i) := by
    cases hh : (E.supportHistory ω).event false k with
    | none => simp [hh, censorNativeEvent] at he'
    | some p =>
      simp only [hh, censorNativeEvent] at he'
      split_ifs at he' with hp
      · exact he'
  have ht0 : 0 ≤ t :=
    (mul_nonneg (Nat.cast_nonneg k) ((E.supportHistory ω).pause_pos false).le).trans
      (native_event_time_lower ((E.supportHistory ω).native H false) k t i he)
  have htd : t.toNNReal ≤ D := Real.toNNReal_le_iff_le_coe.mpr ht
  simp only [actCut, PhysicalGlobalData.hitTime, hg, Option.elim, WithTop.untopD_coe,
    min_eq_left htd, Real.coe_toNNReal _ ht0]

end
end MindFormal.A595Paper
