import MindFormal.Example.A695LogicPaper.TC7NativeFields
import Mathlib.Topology.MetricSpace.Thickening

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

def cueDeficit (i : Fin 6) : ℝ :=
  fullDeficit i*Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2))

def cuePrediction (y : MindState (Fin 6) 1 Unit Unit) (i : Fin 6) : ℝ :=
  examinationDrives i-∑ j,mindRelation y i j*mindActivity y j

def cueWriteCore (y : MindState (Fin 6) 1 Unit Unit) (i : Fin 6) : ℝ :=
  (1/2)*mindTrace y 2 ()*(examinationDrives i-
    ∑ j,mindRelation y i j*mindActivity y j)+
    (1/2)*mindActivity y i*(mindTrace y 2 ()-mindRelation y i 2)

theorem retained_cue_deficit (i : Fin 6) : retainedPerturbation i 2= -cueDeficit i := by
  rw [retainedPerturbation,twoColumnDeficit_cue tc7Levels (by decide)]
  unfold cueDeficit
  ring

theorem response_cue_deficit (i : Fin 6) (hi : i.val<2) :
    cueDeficit i∈Ioc (0 : ℝ) (1/1000) := by
  have he0 : 0<Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) := Real.exp_pos _
  have he1 : Real.exp (-(1/2 : ℝ)*tc7Levels i*(1/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [tc7Levels_properties.1 i])
  have hD : fullDeficit i∈Ioc (0 : ℝ) (1/1000) := by
    have hi01 : i=0 ∨ i=1 := by omega
    rcases hi01 with rfl | rfl <;> norm_num [fullDeficit]
  exact ⟨mul_pos hD.1 he0,(mul_le_of_le_one_right hD.1.le he1).trans hD.2⟩

/-- Both response cue links are strictly positive and below presence on
the whole full-writer examination reference. -/
theorem reference_cue_bounds {t : ℝ} (ht : 0 ≤ t) (i : Fin 6) (hi : i.val<2) :
    0< mindRelation (smallState t) i 2 ∧
      mindRelation (smallState t) i 2< tc7Levels 2 := by
  have hD := response_cue_deficit i hi
  have he0 := (Real.exp_pos (-(writeGain : ℝ)*(1/2)*tc7Levels i*t)).le
  have he1 : Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hm : 0 ≤ (writeGain : ℝ) := by norm_num [writeGain]
      nlinarith [mul_nonneg (mul_nonneg hm (tc7Levels_properties.1 i).le) ht])
  have heq : equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 2∈
      Icc (1/20 : ℝ) (79/1000) := by
    have hi01 : i=0 ∨ i=1 := by omega
    rcases hi01 with rfl | rfl <;>
      norm_num [equilibriumRow,squareMass,tc7Levels,examinationDrives,focusDrive,
        Fin.sum_univ_succ]
  have hp := mul_le_mul_of_nonneg_left he1 hD.1.le
  change 0<equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 2+
      retainedPerturbation i 2*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t) ∧
    equilibriumRow (1/2) tc7Levels (examinationDrives i) (tc7Levels i) 2+
      retainedPerturbation i 2*Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t)<tc7Levels 2
  rw [retained_cue_deficit]
  rw [show tc7Levels 2=(2/25 : ℝ) by norm_num [tc7Levels]]
  constructor <;> nlinarith [mul_nonneg hD.1.le he0,hD.2,heq.1,heq.2]

/-- The complete two-term writer has a strict positive B2 margin even
though its full prediction residual is negative. -/
theorem reference_cue_writer (t : ℝ) (i : Fin 6) (hi : i.val<2) :
    examinationDrives i-∑ j,mindRelation (smallState t) i j*tc7Levels j<0 ∧
      0<cueWriteCore (smallState t) i := by
  have hm : 0<(writeGain : ℝ) := by norm_num [writeGain]
  have hres := compensatedRow_residual (writeGain : ℝ) (1/2) tc7Levels
    (examinationDrives i) (tc7Levels i) (retainedPerturbation i)
    (retainedPerturbation_cancels i) (by
      have h := tc7_denominator i
      norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
      simpa only [show (1-(1/2 : ℝ))=1/2 by norm_num] using h.ne') t
  have hfull := compensatedRow_full_writer (writeGain : ℝ) (1/2) tc7Levels
    (examinationDrives i) (tc7Levels i) (retainedPerturbation i)
    (retainedPerturbation_cancels i) (by
      have h := tc7_denominator i
      norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
      simpa only [show (1-(1/2 : ℝ))=1/2 by norm_num] using h.ne') t 2
  norm_num only [show (1-(1/2 : ℝ))=1/2 by norm_num] at hfull
  change cueWriteCore (smallState t) i*(writeGain : ℝ)=_ at hfull
  rw [retained_cue_deficit] at hfull
  have hp : 0< -(writeGain : ℝ)*(1/2)*tc7Levels i*(-cueDeficit i)*
      Real.exp (-(writeGain : ℝ)*(1/2)*tc7Levels i*t) := by
    have hD := (response_cue_deficit i hi).1
    have hprod := mul_pos (mul_pos (mul_pos (mul_pos hm (by norm_num : (0 : ℝ)<1/2))
      (tc7Levels_properties.1 i)) hD) (Real.exp_pos (-(writeGain : ℝ)*(1/2)*tc7Levels i*t))
    nlinarith
  refine ⟨?_,by nlinarith⟩
  change examinationDrives i-
    ∑ j,compensatedRow (writeGain : ℝ) (1/2) tc7Levels (examinationDrives i)
      (tc7Levels i) (retainedPerturbation i) t j*tc7Levels j<0
  rw [hres]
  have hi01 : i=0 ∨ i=1 := by omega
  rcases hi01 with rfl | rfl <;>
    norm_num [squareMass,tc7Levels,examinationDrives,focusDrive,Fin.sum_univ_succ]

/-- The complete native II drift at the held examination mode is this
same core multiplied by the positive write gain. -/
theorem small_cue_writer {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) (y : MindState (Fin 6) 1 Unit Unit) (i : Fin 6) :
    assembledDrift (smallInstance hν hlam ε hε noise).drift 0
      (heldMode (some 0)) y (.inl (i,2))=cueWriteCore y i*(writeGain : ℝ) := by
  simp [assembledDrift,smallInstance,smallData,omissionData,RationalMind.toInstance,
    EquationInstance.drift,cueWriteCore,examinationDrives,heldMode,eq_comm]
  norm_num

/-- A single positive state corridor preserves the strict full-writer
margin and cue bounds at every examination time. -/
theorem reference_writer_corridor :
    ∃ δ>0,∀ t∈Icc (0 : ℝ) 1,∀ y : MindState (Fin 6) 1 Unit Unit,
      ‖y-smallState t‖ ≤ δ → ∀ i : Fin 6,i.val<2 →
        0< mindRelation y i 2 ∧ mindRelation y i 2< mindTrace y 2 () ∧
          0<cueWriteCore y i ∧ cuePrediction y i<0 := by
  let U : Set (MindState (Fin 6) 1 Unit Unit) := {y | ∀ i : Fin 6,i.val<2 →
    0< mindRelation y i 2 ∧ mindRelation y i 2< mindTrace y 2 () ∧
      0<cueWriteCore y i ∧ cuePrediction y i<0}
  have hU : IsOpen U := by
    simp only [U,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro _
    have hw : Continuous (fun y : MindState (Fin 6) 1 Unit Unit ↦ mindRelation y i 2) := by
      unfold mindRelation
      fun_prop
    have hr : Continuous (fun y : MindState (Fin 6) 1 Unit Unit ↦ mindTrace y 2 ()) := by
      unfold mindTrace
      fun_prop
    have hc : Continuous (fun y : MindState (Fin 6) 1 Unit Unit ↦ cueWriteCore y i) := by
      unfold cueWriteCore mindTrace mindRelation mindActivity
      fun_prop
    have hp : Continuous (fun y : MindState (Fin 6) 1 Unit Unit ↦ cuePrediction y i) := by
      unfold cuePrediction mindRelation mindActivity
      fun_prop
    exact (isOpen_lt continuous_const hw).inter
      ((isOpen_lt hw hr).inter
        ((isOpen_lt continuous_const hc).inter (isOpen_lt hp continuous_const)))
  have hs : Continuous smallState := by
    exact continuous_iff_continuousAt.mpr (fun t ↦
      (tc7State_derivative (writeGain : ℝ) (1/2) tc7Levels examinationDrives
        retainedPerturbation t).continuousAt)
  have hsub : smallState '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩ i hi
    exact ⟨(reference_cue_bounds ht.1 i hi).1,(reference_cue_bounds ht.1 i hi).2,
      (reference_cue_writer t i hi).2,(reference_cue_writer t i hi).1⟩
  obtain ⟨δ,hδ,hinside⟩ := (isCompact_Icc.image hs).exists_cthickening_subset_open
    hU hsub
  refine ⟨δ,hδ,?_⟩
  intro t ht y hy
  exact hinside (Metric.mem_cthickening_of_dist_le y (smallState t) δ
    (smallState '' Icc (0 : ℝ) 1) ⟨t,ht,rfl⟩ (by simpa only [dist_eq_norm] using hy))

end
end MindFormal.A695LogicPaper.TC7
