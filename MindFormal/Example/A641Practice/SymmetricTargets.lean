import MindFormal.Example.A641Practice.SymmetricEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (relationBank valueBank)

def raw (noise : ℝ) (s : State) (u q : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  rawInput (fun j ↦ (mind noise).drift.drive (u j) (q j) (mindValue s j))
    (fun j ↦ (mind noise).drift.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i

theorem raw_eq (noise : ℝ) (s : State) (u q : Fin 6 → ℝ) (i : Fin 6) :
    raw noise s u q i=drive (u i) (q i) (mindValue s i)+small*mindTrace s i ()+
      ∑ j,mindRelation s i j*mindActivity s j := by
  unfold raw rawInput
  dsimp only
  rw [residue_eq]
  rfl

theorem sigma_eq (noise : ℝ) : (mind noise).drift.activity.σ=1 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,
    RationalMind.toInstance,data,Preparation.data]
theorem g_eq (noise : ℝ) : (mind noise).drift.activity.g=1/10 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem raw_bounds (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ < 1/1000) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i : Fin 6) :
    u i-7/1000 ≤ raw noise s u q i ∧ raw noise s u q i ≤ (1+small)*u i+8/1000 := by
  have hp := Preparation.prediction_bound s hx i
  have hpred : |∑ j,mindRelation s i j*mindActivity s j| ≤ 7/1000 := by linarith
  have he := drive_bounds (hu i) (hq i) (mindValue s i)
  rw [raw_eq]
  have hr0 := (hr i).1
  have hr1 := (hr i).2
  norm_num [small] at he ⊢
  constructor <;> linarith [(abs_le.mp hpred).1,(abs_le.mp hpred).2]

/-- Complete-pool cue margins, uniformly over every actual native focus
and every retained primary return in the stated box. -/
theorem cue_targets (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ < 1/1000) (hu : 0 ≤ u)
    (hother : ∀ i : Fin 6,i≠0 → u i ≤ 1/5) (hq : ∀ i,q i∈({0,1}:Set ℝ)) :
    (u 0=0 → normalizedTarget (mind noise).drift.activity.σ (mind noise).drift.activity.g
      (assembledInputs (mind noise).drift u q s) 0=0) ∧
    (u 0=10 → (1/2:ℝ) < normalizedTarget (mind noise).drift.activity.σ (mind noise).drift.activity.g
      (assembledInputs (mind noise).drift u q s) 0) := by
  let J := assembledInputs (mind noise).drift u q s
  have hJ (i : Fin 6) : J i=max (raw noise s u q i) 0 := rfl
  have hn : ∀ i,0 ≤ J i := fun i ↦ (mind noise).drift.transform.nonneg _
  have hpool : pool 1 J=1+J 0+J 1+J 2+J 3+J 4+J 5 := by
    norm_num [pool,Fin.sum_univ_succ]
    ring
  have hfloor : 1 ≤ pool 1 J := by rw [hpool];linarith [hn 0,hn 1,hn 2,hn 3,hn 4,hn 5]
  have hp : 0 < pool 1 J := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hfloor
  have hrb := raw_bounds noise s u q hx hr hW hu hq
  have hj (i : Fin 6) (hi : i≠0) : J i ≤ 21/100 := by
    rw [hJ,max_le_iff]
    have h := (hrb i).2
    norm_num [small] at h
    exact ⟨by linarith [hother i hi],by norm_num⟩
  rw [sigma_eq,g_eq]
  constructor
  · intro hzero
    have h0 : J 0 ≤ 1/125 := by
      rw [hJ,max_le_iff]
      have h := (hrb 0).2
      rw [hzero,mul_zero,zero_add] at h
      exact ⟨by linarith,by norm_num⟩
    change max (J 0/pool 1 J-1/10) 0=0
    apply max_eq_right
    have hd : J 0/pool 1 J ≤ 1/125 := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith
  · intro hten
    have h0 : (9:ℝ) ≤ J 0 := by
      have h := (hrb 0).1
      rw [hten] at h
      exact (by linarith : (9:ℝ) ≤ raw noise s u q 0).trans (by rw [hJ];exact le_max_left _ _)
    change (1/2:ℝ) < max (J 0/pool 1 J-1/10) 0
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hp,hpool]
    linarith [hj 1 (by decide),hj 2 (by decide),hj 3 (by decide),hj 4 (by decide),hj 5 (by decide)]

end
end MindFormal.A641Practice.Symmetric
