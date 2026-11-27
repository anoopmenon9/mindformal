import MindFormal.Example.A595Carried.CycleValues
import MindFormal.Tools.A595Carried.ConvolutionDifference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_input_second (t : ℝ) : reference.input t 1=100 := by
  change returned _ 1=100
  unfold returned
  split_ifs <;> norm_num

theorem reference_focused_drive {t : ℝ} (ht : 0≤ t)
    (hq : reference.pulse t=heldMode (some 0)) :
    (mind 1).drive (reference.input t 0) (reference.pulse t 0)
      (mindValue (reference.state t) 0)-
      (mind 1).drive (reference.input t 1) (reference.pulse t 1)
        (mindValue (reference.state t) 1)≥ 100 := by
  have hc0 : min ((1/100:ℝ)*reference.input t 0+1*1) 1=1 :=
    min_eq_right (by linarith [(reference_input_bounds t 0).1])
  have hc1 : min ((1/100:ℝ)*reference.input t 1+1*0) 1=1 := by
    rw [reference_input_second]
    norm_num
  have hv (b : Fin 2) : mindValue (reference.state t) 1 b ()=
      mindValue (reference.state t) 0 b () := reference_values_equal ht 1 b
  change Source.drive 100 (1/2) (1/100) 1 (reference.input t 0) (reference.pulse t 0)
    (mindValue (reference.state t) 0)-
    Source.drive 100 (1/2) (1/100) 1 (reference.input t 1) (reference.pulse t 1)
    (mindValue (reference.state t) 1)≥ 100
  rw [hq]
  norm_num only [heldMode,Option.some.injEq,ite_true,show (0:Fin 2)≠1 by decide,ite_false]
  unfold Source.drive
  rw [hc0,hc1,hv 0,hv 1,reference_input_second]
  linarith [(reference_input_bounds t 0).1]

theorem reference_target_lead {t : ℝ} (ht : 0≤ t)
    (hq : reference.pulse t=heldMode (some 0)) :
    (1/10:ℝ)≤ reference.target 0 t-reference.target 1 t := by
  let R := fun i ↦ assembledInputs reference.data (reference.input t)
    (reference.pulse t) (reference.state t) i
  have hx (i : Fin 2) : 0≤ mindActivity (reference.state t) i ∧
      mindActivity (reference.state t) i≤ 9/10 :=
    ⟨(reference.realPath t).property.1 i,((reference_box t ht).2.1 i).2⟩
  have hW (i j : Fin 2) : |mindRelation (reference.state t) i j|≤ 2 := by
    rw [abs_of_nonneg ((reference_box t ht).1 i j).1]
    linarith [((reference_box t ht).1 i j).2]
  have hB := enclosure_inputs 1 (reference.state t) (reference.input t) (reference.pulse t)
    (reference_input_bounds t) (reference.pulse_mem t) hx hW
  have hR (i : Fin 2) : R i=rawInput
      (fun j ↦ (mind 1).drive (reference.input t j) (reference.pulse t j)
        (mindValue (reference.state t) j)) (fun _ ↦ 0)
        (mindRelation (reference.state t)) (mindActivity (reference.state t)) i := by
    dsimp only [R,assembledInputs]
    rw [show reference.data.transform=(mind 1).drift.transform from rfl]
    simp only [transform_eq,show reference.data.residue=(mind 1).drift.residue from rfl,residue_eq]
    rw [show reference.data.drive=(mind 1).drive from rfl]
    exact max_eq_left (by linarith [(hB.2.2 i).1])
  have hRb (i : Fin 2) : 482/5≤ R i ∧ R i≤ 1028/5 := by
    rw [hR]
    exact hB.2.2 i
  have hd : 91≤ R 0-R 1 := by
    rw [hR,hR]
    unfold rawInput
    have hp0 := abs_le.mp (hB.2.1 0)
    have hp1 := abs_le.mp (hB.2.1 1)
    have hf := reference_focused_drive ht hq
    linarith
  have hp : 0<pool 100 R := by
    simp only [pool,Fin.sum_univ_two]
    change 0<100+(R 0+R 1)
    linarith [(hRb 0).1,(hRb 1).1]
  have hpU : pool 100 R≤ 512 := by
    simp only [pool,Fin.sum_univ_two]
    change 100+(R 0+R 1)≤ 512
    linarith [(hRb 0).2,(hRb 1).2]
  have hpos (i : Fin 2) : 0≤ R i/pool 100 R-1/10 := by
    have h := (le_div_iff₀ hp).mpr (show (1/10)*pool 100 R≤ R i by
      nlinarith [(hRb i).1])
    linarith
  change (1/10:ℝ)≤ normalizedTarget reference.data.activity.σ reference.data.activity.g R 0-
    normalizedTarget reference.data.activity.σ reference.data.activity.g R 1
  rw [show reference.data.activity.σ=100 from (activity_eq 1).2.1,
    show reference.data.activity.g=1/10 from (activity_eq 1).2.2.1]
  unfold normalizedTarget
  rw [max_eq_left (hpos 0),max_eq_left (hpos 1)]
  rw [show R 0/pool 100 R-1/10-(R 1/pool 100 R-1/10)=
    (R 0-R 1)/pool 100 R by ring]
  exact (le_div_iff₀ hp).mpr (by nlinarith)

end
end MindFormal.A595Carried.Cycle
