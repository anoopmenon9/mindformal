import MindFormal.Example.ResponsiveSearch.Entry
import Mathlib.Analysis.Calculus.Deriv.Abs

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Smoothness is used only on the source's chosen pre-action branch. In
particular the clipped targets and absolute surprise are not globally smooth. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set Filter Topology

private theorem smooth_clip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : E} (hf : ContDiffAt ℝ 2 f s) (hn : f s ≠ 0) :
    ContDiffAt ℝ 2 (fun z ↦ max (f z) 0) s := by
  rcases lt_or_gt_of_ne hn with h | h
  · apply (show ContDiffAt ℝ 2 (fun _ : E ↦ (0:ℝ)) s from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact max_eq_right hz.le
  · apply hf.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact max_eq_left hz.le

private theorem smooth_magnitude {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : E} (hf : ContDiffAt ℝ 2 f s) (hn : f s ≠ 0) :
    ContDiffAt ℝ 2 (fun z ↦ Saturation.magnitude (f z)) s := by
  have ha := (contDiffAt_abs hn).comp s hf
  exact ha.div (contDiffAt_const.add ha) (by positivity)

/-- The full residual on the cue-only branch, including D4's presence rate. -/
def preResidual (s : Coord → ℝ) (b : Fin 2) : ℝ :=
  1/100+∑ j : Fin 3, (mindActivity s j-2*mindTrace s j ())*mindValue s j b ()

/-- All raw inputs on the initial native focus, with both values and every row. -/
def preRaw (s : Coord → ℝ) (i : Fin 3) : ℝ :=
  drive (presentation 0 i) (![0,1,0] i) (mindValue s i)+
    mindTrace s i ()/100+∑ j : Fin 3, mindRelation s i j*mindActivity s j

def preInputs (s : Coord → ℝ) (i : Fin 3) : ℝ := max (preRaw s i) 0
def preShare (s : Coord → ℝ) (i : Fin 3) : ℝ :=
  preInputs s i/(1+∑ j : Fin 3, preInputs s j)-1/20

/-- The smooth residual formula is the actual complete assembled residual
on physical states, independently of noise scale or action threshold. -/
theorem preResidual_eq (χ : ℝ) (a : ℚ) (s : Coord → ℝ)
    (hs : PhysicalMindState s) (b : Fin 2) :
    assembledResidual (mind χ a).drift (presentation 0) s () b = preResidual s b := by
  rw [residual_eq χ a s hs]
  fin_cases b <;> norm_num [presentation,preResidual]

/-- The smooth-branch inputs retain the exact full competing pool. -/
theorem preInputs_eq (χ : ℝ) (a : ℚ) (s : Coord → ℝ) (i : Fin 3) :
    assembledInputs (mind χ a).drift (presentation 0) ![0,1,0] s i = preInputs s i :=
  input_eq χ a s (presentation 0) ![0,1,0] i

theorem preResidual_smooth (b : Fin 2) : ContDiff ℝ 2 (fun s ↦ preResidual s b) := by
  unfold preResidual mindActivity mindTrace mindValue
  fun_prop

theorem preRaw_smooth (i : Fin 3) :
    ContDiffAt ℝ 2 (fun s ↦ preRaw s i) (start (3/10)).val := by
  have hv (b : Fin 2) : ContDiffAt ℝ 2
      (fun s : Coord → ℝ ↦ Saturation.magnitude (mindValue s i b ())) (start (3/10)).val := by
    apply smooth_magnitude (by unfold mindValue; fun_prop)
    fin_cases b <;> norm_num [start,mindValue]
  have ht : ContDiffAt ℝ 2 (fun s : Coord → ℝ ↦ mindTrace s i ()/100)
      (start (3/10)).val := by unfold mindTrace; fun_prop
  have hr : ContDiffAt ℝ 2
      (fun s : Coord → ℝ ↦ ∑ j : Fin 3, mindRelation s i j*mindActivity s j)
      (start (3/10)).val := by unfold mindRelation mindActivity; fun_prop
  unfold preRaw drive
  exact ((((contDiffAt_const.mul (contDiffAt_const.add
    (((hv 0).add (hv 1)).div_const 100))).add contDiffAt_const).add ht).add hr)

/-- Every raw input is strictly positive at entry, including both unpresented contents. -/
theorem preRaw_entry (i : Fin 3) :
    preRaw (start (3/10)).val i = (![121/50000,1691243/1650000,121/50000] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num [preRaw,drive,Saturation.magnitude,Saturation.ratio,
    start,mindActivity,mindTrace,mindValue,mindRelation,presentation,Fin.sum_univ_succ]

theorem preInputs_smooth (i : Fin 3) :
    ContDiffAt ℝ 2 (fun s ↦ preInputs s i) (start (3/10)).val := by
  apply smooth_clip (preRaw_smooth i)
  rw [preRaw_entry]
  fin_cases i <;> norm_num

/-- The j target is on its positive smooth branch; i and l are strictly clipped. -/
theorem preShare_nonzero (i : Fin 3) : preShare (start (3/10)).val i ≠ 0 := by
  fin_cases i <;> norm_num [preShare,preInputs,preRaw_entry,Fin.sum_univ_succ]

theorem preShare_smooth (i : Fin 3) :
    ContDiffAt ℝ 2 (fun s ↦ preShare s i) (start (3/10)).val := by
  have hsum : ContDiffAt ℝ 2 (fun s ↦ ∑ j : Fin 3, preInputs s j) (start (3/10)).val :=
    ContDiffAt.sum (fun j _ ↦ preInputs_smooth j)
  exact ((preInputs_smooth i).div (contDiffAt_const.add hsum)
    (by have h : 0 ≤ ∑ j : Fin 3, preInputs (start (3/10)).val j :=
          Finset.sum_nonneg (fun j _ ↦ le_max_right _ _)
        linarith)).sub contDiffAt_const

/-- All state-coordinate functions in the pre-action drift are smooth here;
neither a global smoothness premise nor a frozen value/gain is introduced. -/
theorem pre_coefficient_smooth :
    (∀ i : Fin 3, ContDiffAt ℝ 2 (fun s ↦ max (preShare s i) 0) (start (3/10)).val) ∧
    ContDiffAt ℝ 2 (fun s ↦
      (1+Saturation.magnitude (preResidual s 0)+Saturation.magnitude (preResidual s 1))/10000)
      (start (3/10)).val := by
  refine ⟨fun i ↦ smooth_clip (preShare_smooth i) (preShare_nonzero i),?_⟩
  have hr (b : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ Saturation.magnitude (preResidual s b)) (start (3/10)).val := by
    apply smooth_magnitude (preResidual_smooth b).contDiffAt
    fin_cases b <;> norm_num [preResidual,start,mindActivity,mindTrace,mindValue,Fin.sum_univ_succ]
  exact ((contDiffAt_const.add (hr 0)).add (hr 1)).div_const 10000

/-- The ordinary real-coordinate formula for the complete initial branch.
This is an algebraic expression, not another run or a new experiment interface. -/
def preDrift (s : Coord → ℝ) : Coord → ℝ :=
  Sum.elim
    (fun ij ↦ ((1/2)*mindTrace s ij.2 ()*
      (drive (presentation 0 ij.1) (![0,1,0] ij.1) (mindValue s ij.1)-
        ∑ j : Fin 3, mindRelation s ij.1 j*mindActivity s j)+
      (1/2)*mindActivity s ij.1*(mindTrace s ij.2 ()-mindRelation s ij.1 ij.2))*
      ((1+Saturation.magnitude (preResidual s 0)+
        Saturation.magnitude (preResidual s 1))/10000))
    (Sum.elim
      (fun i ↦ max (preShare s i) 0-mindActivity s i)
      (Sum.elim
        (fun iba ↦ mindTrace s iba.1 ()*(![1/1000,2/1000] iba.2.1)*
          preResidual s iba.2.1)
        (fun il ↦ mindActivity s il.1-mindTrace s il.1 ())))

/-- The branch formula equals all I--III and D4 coordinates on physical states. -/
theorem preDrift_eq (χ : ℝ) (a : ℚ) (s : Coord → ℝ) (hs : PhysicalMindState s) :
    assembledDrift (mind χ a).drift (presentation 0) ![0,1,0] s = preDrift s := by
  have hr (t : Unit) (b : Fin 2) :
      assembledResidual (mind χ a).drift (presentation 0) s t b = preResidual s b := by
    cases t
    exact preResidual_eq χ a s hs b
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
  · simp only [assembledDrift,Sum.elim_inl,preDrift]
    rw [show (mind χ a).drift.gain = gain from rfl]
    simp only [gain,Saturation.magnitude,hr,abs_abs]
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,preDrift]
    have hν : (mind χ a).drift.activity.ν = 1 := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    have hσ : (mind χ a).drift.activity.σ = 1 := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    have hg : (mind χ a).drift.activity.g = 1/20 := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hν,hσ,hg,one_mul]
    simp [normalizedTarget,pool,preShare,preInputs_eq]
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,preDrift]
    have hid (z : Fin 2 → ℝ) : (mind χ a).drift.response z b = z b := by
      fin_cases b <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hid,hr]
    fin_cases b <;> norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  · simp [assembledDrift,preDrift,mind,EquationInstance.drift,RationalMind.toInstance,data]

/-- The full frozen-input/focus coefficient has the C² regularity required
by Taylor's theorem near the entry state; every learned coordinate is an argument. -/
theorem preDrift_smooth : ContDiffAt ℝ 2 preDrift (start (3/10)).val := by
  have hd (i : Fin 3) : ContDiffAt ℝ 2
      (fun s : Coord → ℝ ↦ drive (presentation 0 i) (![0,1,0] i) (mindValue s i))
      (start (3/10)).val := by
    have hv (b : Fin 2) : ContDiffAt ℝ 2
        (fun s : Coord → ℝ ↦ Saturation.magnitude (mindValue s i b ()))
        (start (3/10)).val := by
      apply smooth_magnitude (by unfold mindValue; fun_prop)
      fin_cases b <;> norm_num [start,mindValue]
    exact (contDiffAt_const.mul (contDiffAt_const.add
      (((hv 0).add (hv 1)).div_const 100))).add contDiffAt_const
  apply contDiffAt_pi.mpr
  intro c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
  · change ContDiffAt ℝ 2 (fun s ↦ _*_) _
    apply ContDiffAt.mul _ pre_coefficient_smooth.2
    have hi := hd i
    unfold mindTrace mindActivity mindRelation
    fun_prop
  · exact (pre_coefficient_smooth.1 i).sub (by unfold mindActivity; fun_prop)
  · exact ((by unfold mindTrace; fun_prop : ContDiffAt ℝ 2
      (fun s : Coord → ℝ ↦ mindTrace s i ()) (start (3/10)).val).mul
        contDiffAt_const).mul (preResidual_smooth b).contDiffAt
  · unfold preDrift mindActivity mindTrace
    simp only [Sum.elim_inr]
    fun_prop

end
end MindFormal.ResponsiveSearch
