import MindFormal.Example.A595Carried.OmissionInstance
import MindFormal.Run.ScoreCorridor
import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.A595Carried.Trace

set_option linter.style.header false
set_option linter.style.longLine false

/-! Every neutral comparison is the complete native physical solution.
The activity ceiling excludes both races independently of the weights,
values and awareness level. No desired quiet record is supplied. -/
namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

structure Display (N : ℕ) where
  input : ℝ → Fin N → ℝ
  measurable : Measurable input
  bounds : ∀ t i, 0 ≤ input t i ∧ input t i ≤ 1

def Display.program {N : ℕ} (D : Display N) : InputProgram N where
  read := fun p ↦ D.input p.1
  measurable := D.measurable.comp measurable_fst
  bound := 1
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (D.bounds p.1 i).1]
    exact (D.bounds p.1 i).2
  nonnegative := fun p i ↦ (D.bounds p.1 i).1

def reference {N : ℕ} (P : Parameters) (D : Display N) : PhysicalGlobalData N 1 Unit Unit :=
  D.program.nativeReference (mind N P 1) (admission N P (by norm_num)) (start N)

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_initial : (reference P D).state 0=0 := by
  exact D.program.reference_initial _ _ _

theorem reference_input {t : ℝ} (ht : 0 ≤ t) : (reference P D).input t=D.input t := by
  unfold PhysicalGlobalData.input
  change D.input (max t 0)=D.input t
  rw [max_eq_left ht]

theorem reference_activity (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    mindActivity ((reference P D).state t) i=(reference P D).targetConv i t := by
  have h := (reference P D).activity_near_targetConv i (ϖ := 0)
    (fun _ _ ↦ by simp [reference,InputProgram.nativeReference]) t ⟨ht,le_rfl⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero] using h))

theorem reference_caps (t : ℝ) (ht : 0 ≤ t) :
    (∀ i, 0 ≤ mindActivity ((reference P D).state t) i ∧
      mindActivity ((reference P D).state t) i ≤ 1-P.m^2) ∧
    (∀ i, 0 ≤ mindTrace ((reference P D).state t) i () ∧
      mindTrace ((reference P D).state t) i () ≤ 1) := by
  have hx (s : ℝ) (hs : 0 ≤ s) (i : Fin N) :
      mindActivity ((reference P D).state s) i ≤ 1-P.m^2 := by
    rw [reference_activity P D s hs]
    have h := (reference P D).targetConv_le i hs
    rw [reference_initial] at h
    change (reference P D).targetConv i s ≤ max 0 (1-P.m^2) at h
    rw [max_eq_right (by nlinarith [P.m_pos,P.m_lt_one] : 0 ≤ 1-P.m^2)] at h
    exact h
  refine ⟨fun i ↦ ⟨((reference P D).realPath t).property.1 i,hx t ht i⟩,?_⟩
  intro i
  refine ⟨((reference P D).realPath t).property.2 i (),?_⟩
  apply (reference P D).trace_le ht (X := 1) (Xr := 1) le_rfl
    (fun j l ↦ by rw [reference_initial]; norm_num [mindTrace])
  intro s hs j
  exact (hx s hs.1 j).trans (by nlinarith [sq_nonneg P.m])

theorem reference_clocks (H : ℝ) (c : Bool) (k : ℕ) :
    (((reference P D).native H c).search k).event=none := by
  apply native_schedule_quiet ((reference P D).native H c)
  intro t ht _ i
  have hx := (reference_caps P D t ht.1).1 i
  change (mind N P 1).reads.guards c ((reference P D).realPath t) i < 0
  cases c
  · rw [action_guard]
    change mindActivity ((reference P D).state t) i-3 < 0
    nlinarith [sq_nonneg P.m]
  · rw [focus_guard]
    apply lt_of_le_of_lt (min_le_right _ _)
    change mindActivity ((reference P D).state t) i-2 < 0
    nlinarith [sq_nonneg P.m]

theorem reference_pulse (t : ℝ) (_ht : 0 ≤ t) : (reference P D).pulse t=0 := by
  have hh := native_schedule_quiet_pulse ((reference P D).native t true)
    (reference_clocks P D t true) t
  exact hh

theorem reference_relation_field (t : ℝ) (ht : 0 ≤ t) (i j : Fin N) :
    assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inl (i,j))=
    P.m*((1-P.β)*mindTrace ((reference P D).state t) j ()*
      (D.input t i-∑ l,mindRelation ((reference P D).state t) i l*
        mindActivity ((reference P D).state t) l)+
      P.β*mindActivity ((reference P D).state t) i*
        (mindTrace ((reference P D).state t) j ()-
          mindRelation ((reference P D).state t) i j)) := by
  rw [reference_input P D ht,reference_pulse P D t ht]
  simp [assembledDrift,reference,InputProgram.nativeReference,canonicalPresenceData,
    EquationInstance.drift,mind,CoholdingExample.mind,RationalMind.toInstance,
    CoholdingExample.rationalData]
  ring

theorem reference_relation_integral (t : ℝ) (ht : 0 ≤ t) (i j : Fin N) :
    mindRelation ((reference P D).state t) i j=
      ∫ s in (0:ℝ)..t,P.m*((1-P.β)*mindTrace ((reference P D).state s) j ()*
        (D.input s i-∑ l,mindRelation ((reference P D).state s) i l*
          mindActivity ((reference P D).state s) l)+
        P.β*mindActivity ((reference P D).state s) i*
          (mindTrace ((reference P D).state s) j ()-
            mindRelation ((reference P D).state s) i j)) := by
  have h := D.program.reference_equation (mind N P 1)
    (admission N P (by norm_num)) (start N) t ht (.inl (i,j))
  change mindRelation ((reference P D).state t) i j=0+_+0 at h
  simp only [zero_add,add_zero] at h
  rw [h]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro s hs
  exact reference_relation_field P D s hs.1.le i j

end
end MindFormal.A595Carried.Omission
