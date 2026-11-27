import MindFormal.Example.A595Carried.CycleInstance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The estimates are on a reference enclosure, not restrictions on the
physical domain or on its original innovations. Values remain arbitrary. -/
theorem enclosure_inputs (ε : ℝ) (s : MindState (Fin 2) 2 Unit Unit)
    (u q : Fin 2 → ℝ)
    (hu : ∀ i,100≤ u i ∧ u i≤ 101) (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (hx : ∀ i,0≤ mindActivity s i ∧ mindActivity s i≤ 9/10)
    (hW : ∀ i j,|mindRelation s i j|≤ 2) :
    (∀ i,100≤ (mind ε).drive (u i) (q i) (mindValue s i) ∧
      (mind ε).drive (u i) (q i) (mindValue s i)≤ 202) ∧
    (∀ i,|∑ j,mindRelation s i j*mindActivity s j|≤ 18/5) ∧
    (∀ i,482/5≤ rawInput (fun j ↦ (mind ε).drive (u j) (q j) (mindValue s j))
        (fun _ ↦ 0) (mindRelation s) (mindActivity s) i ∧
      rawInput (fun j ↦ (mind ε).drive (u j) (q j) (mindValue s j))
        (fun _ ↦ 0) (mindRelation s) (mindActivity s) i≤ 1028/5) := by
  have hd (i : Fin 2) : 100≤ (mind ε).drive (u i) (q i) (mindValue s i) ∧
      (mind ε).drive (u i) (q i) (mindValue s i)≤ 202 := by
    have h := Source.drive_bounds (by norm_num : (0:ℝ)≤ 100)
      (by norm_num : (0:ℝ)≤ 1/2) (by norm_num : (0:ℝ)≤ 1/100)
      (by norm_num : (0:ℝ)≤ 1) (by linarith [(hu i).1] : 0≤ u i) (hq i) (mindValue s i)
    change 100≤ Source.drive 100 (1/2) (1/100) 1 (u i) (q i) (mindValue s i) ∧
      Source.drive 100 (1/2) (1/100) 1 (u i) (q i) (mindValue s i)≤ 202
    constructor <;> linarith [(hu i).1,(hu i).2]
  have hp (i : Fin 2) : |∑ j,mindRelation s i j*mindActivity s j|≤ 18/5 := by
    have h (j : Fin 2) : |mindRelation s i j*mindActivity s j|≤ 9/5 := by
      rw [abs_mul,abs_of_nonneg (hx j).1]
      have hmul := mul_le_mul (hW i j) (hx j).2 (hx j).1 (by norm_num : (0:ℝ)≤ 2)
      norm_num at hmul
      exact hmul
    simpa [Fin.sum_univ_succ] using
      (abs_add_le (mindRelation s i 0*mindActivity s 0)
        (mindRelation s i 1*mindActivity s 1)).trans (by linarith [h 0,h 1])
  refine ⟨hd,hp,fun i ↦ ?_⟩
  have hs := abs_le.mp (hp i)
  dsimp only [rawInput]
  constructor <;> linarith [(hd i).1,(hd i).2]

/-- The strict improvement over 7/80 follows from the unconditional .9
activity ceiling. It closes the reference enclosure without a new face. -/
theorem enclosure_target (ε : ℝ) (s : MindState (Fin 2) 2 Unit Unit)
    (u q : Fin 2 → ℝ)
    (hu : ∀ i,100≤ u i ∧ u i≤ 101) (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (hx : ∀ i,0≤ mindActivity s i ∧ mindActivity s i≤ 9/10)
    (hW : ∀ i j,|mindRelation s i j|≤ 2) (i : Fin 2) :
    11/125≤ normalizedTarget (mind ε).activity.σ (mind ε).activity.g
      (assembledInputs (mind ε).drift u q s) i := by
  let R := fun i ↦ rawInput (fun j ↦ (mind ε).drive (u j) (q j) (mindValue s j))
    (fun _ ↦ 0) (mindRelation s) (mindActivity s) i
  have hb := (enclosure_inputs ε s u q hu hq hx hW).2.2
  have hJ : assembledInputs (mind ε).drift u q s=R := by
    funext j
    simp only [assembledInputs,rawInput,transform_eq,residue_eq]
    change max (R j) 0=R j
    exact max_eq_left (by linarith [(hb j).1])
  rw [hJ]
  rw [(activity_eq ε).2.1,(activity_eq ε).2.2.1]
  change 11/125≤ max (R i/pool 100 R-1/10) 0
  have hR (j : Fin 2) : 482/5≤ R j ∧ R j≤ 1028/5 := hb j
  have hp : 0<pool 100 R := by
    simp only [pool,Fin.sum_univ_two]
    change 0<100+(R 0+R 1)
    linarith [(hR 0).1,(hR 1).1]
  have hpU : pool 100 R≤ 512 := by
    simp only [pool,Fin.sum_univ_two]
    change 100+(R 0+R 1)≤ 512
    linarith [(hR 0).2,(hR 1).2]
  apply le_trans _ (le_max_left _ _)
  have hr : (11/125+1/10)≤ R i/pool 100 R :=
    (le_div_iff₀ hp).mpr (by nlinarith [(hR i).1])
  linarith

end
end MindFormal.A595Carried.Cycle
