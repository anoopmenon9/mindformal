import MindFormal.Example.A595Carried.CycleSafeAlgebra
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem safe_target_lead (s : MindState (Fin 2) 2 Unit Unit) (u q : Fin 2 → ℝ)
    (hu : ∀ i,100≤ u i ∧ u i≤ 101) (hu1 : u 1=100)
    (hq : q=heldMode (some 0))
    (hx : ∀ i,0≤ mindActivity s i ∧ mindActivity s i≤ 1)
    (hW : ∀ i j,|mindRelation s i j|≤ 3) :
    (1/10:ℝ)≤ normalizedTarget (mind 1).activity.σ (mind 1).activity.g
      (assembledInputs (mind 1).drift u q s) 0-
      normalizedTarget (mind 1).activity.σ (mind 1).activity.g
        (assembledInputs (mind 1).drift u q s) 1 := by
  have hqm (i : Fin 2) : q i∈({0,1}:Set ℝ) := by
    rw [hq]
    fin_cases i <;> norm_num [heldMode]
  let R := fun i ↦ rawInput (fun j ↦ (mind 1).drive (u j) (q j) (mindValue s j))
    (fun _ ↦ 0) (mindRelation s) (mindActivity s) i
  have hB := safe_inputs s u q hu hqm hx hW
  have hJ : assembledInputs (mind 1).drift u q s=R := by
    funext i
    simp only [assembledInputs,rawInput,transform_eq,residue_eq]
    change max (R i) 0=R i
    exact max_eq_left (by linarith [(hB.2 i).1])
  have hD : 99≤ (mind 1).drive (u 0) (q 0) (mindValue s 0)-
      (mind 1).drive (u 1) (q 1) (mindValue s 1) := by
    have hc0 : min ((1/100:ℝ)*u 0+1*1) 1=1 :=
      min_eq_right (by linarith [(hu 0).1])
    have hc1 : min ((1/100:ℝ)*u 1+1*0) 1=1 := by rw [hu1]; norm_num
    have hv0 := PageFamily.value_bounds (mindValue s 0)
    have hv1 := PageFamily.value_bounds (mindValue s 1)
    change 99≤ Source.drive 100 (1/2) (1/100) 1 (u 0) (q 0) (mindValue s 0)-
      Source.drive 100 (1/2) (1/100) 1 (u 1) (q 1) (mindValue s 1)
    rw [hq]
    norm_num only [heldMode,Option.some.injEq,ite_true,show (0:Fin 2)≠1 by decide,ite_false]
    unfold Source.drive
    rw [hc0,hc1,hu1]
    linarith [(hu 0).1]
  have hd : 87≤ R 0-R 1 := by
    have hp0 := abs_le.mp (hB.1 0)
    have hp1 := abs_le.mp (hB.1 1)
    dsimp only [R,rawInput]
    linarith
  have hR (i : Fin 2) : 94≤ R i ∧ R i≤ 208 := hB.2 i
  have hp : 0<pool 100 R := by
    simp only [pool,Fin.sum_univ_two]
    change 0<100+(R 0+R 1)
    linarith [(hR 0).1,(hR 1).1]
  have hpU : pool 100 R≤ 516 := by
    simp only [pool,Fin.sum_univ_two]
    change 100+(R 0+R 1)≤ 516
    linarith [(hR 0).2,(hR 1).2]
  have hpos (i : Fin 2) : 0≤ R i/pool 100 R-1/10 := by
    have h := (le_div_iff₀ hp).mpr (show (1/10)*pool 100 R≤ R i by nlinarith [(hR i).1])
    linarith
  rw [hJ,(activity_eq 1).2.1,(activity_eq 1).2.2.1]
  unfold normalizedTarget
  rw [max_eq_left (hpos 0),max_eq_left (hpos 1)]
  rw [show R 0/pool 100 R-1/10-(R 1/pool 100 R-1/10)=(R 0-R 1)/pool 100 R by ring]
  exact (le_div_iff₀ hp).mpr (by nlinarith)

end
end MindFormal.A595Carried.Cycle
