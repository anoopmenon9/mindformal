import MindFormal.Example.A678PracticeCounters.Moments

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

def momentTime (late : Bool) : ℚ := if late then 3 / 2 else 1 / 2

def momentBox (late : Bool) : RationalMind.Var 2 1 Unit Unit → ℚ × ℚ
  | .inl (.inl (i,j)) =>
      (writerLow 1 i j * momentTime late - 1 / 100000000000000,
        writerHigh 1 i j * momentTime late + 1 / 100000000000000)
  | .inl (.inr (.inl i)) =>
      if i = 0 then (if late then 21 / 100 else 19 / 100,251 / 1000)
      else (if late then 1 / 5 else 99 / 1000,if late then 3 / 10 else 141 / 1000)
  | c => localBox 1 c

def PoolChecked (late : Bool) : Prop :=
  let e := RExpr.bound (momentBox late) ((data 1).transformedE 1)
  e.ok = true ∧ (if late then 10 + 4 / 10000000 ≤ e.lo else e.hi ≤ 10 + 3 / 10000000)

instance (late : Bool) : Decidable (PoolChecked late) := by
  unfold PoolChecked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction includes the complete transformed rival row and focus drive.
theorem pool_checked (late : Bool) : PoolChecked late := by
  cases late <;> decide +kernel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

namespace Certified
variable (Q : Certified L ω)

theorem useful_support :
    mindRelation (Q.realization.path.state (1 / 2)) 0 1 *
        mindActivity (Q.realization.path.state (1 / 2)) 1 <
      mindRelation (Q.realization.path.state (3 / 2)) 0 1 *
        mindActivity (Q.realization.path.state (3 / 2)) 1 := by
  have hw0 := Q.relation_interval (t := 1 / 2) (by norm_num) 0 1
  have hw1 := Q.relation_interval (t := 3 / 2) (by norm_num) 0 1
  have hx0 := Q.activity (t := 1 / 2) (by norm_num) 1
  have hx1 := Q.activity (t := 3 / 2) (by norm_num) 1
  by_cases hk : k = 1
  · have hm := Q.race_moments hk
    subst k
    norm_num [writerLow,writerHigh,gainSize,allowance,activityBox] at hw0 hw1 hx0 hx1
    have hu := mul_le_mul hw0.2 hm.2.2.1 (by linarith [hx0.1]) (by norm_num :
      (0 : ℝ) ≤ 2650001 / 100000000000000)
    have hl := mul_le_mul hw1.1 hm.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by linarith [hw1.1])
    norm_num at hu hl
    linarith
  · have hw : (writerLow k 0 1 : ℝ) = 1 / 20000000 ∧
        (writerHigh k 0 1 : ℝ) = 3 / 50000000 := by
      norm_num [writerLow,writerHigh,gainSize,hk]
    rw [hw.1,hw.2] at hw0 hw1
    norm_num [activityBox,hk,allowance] at hx0 hx1 hw0 hw1
    have hu := mul_le_mul hw0.2 hx0.2 (by linarith [hx0.1]) (by norm_num :
      (0 : ℝ) ≤ 3000001 / 100000000000000)
    have hl := mul_le_mul hw1.1 hx1.1 (by norm_num : (0 : ℝ) ≤ 99 / 1000)
      (by linarith [hw1.1])
    norm_num at hu hl
    linarith

theorem moment_mem (hk : k = 1) (late : Bool) :
    RExpr.InBox (momentBox late)
      (Sum.elim (Q.realization.path.state (momentTime late))
        (Sum.elim (Q.realization.path.input (momentTime late))
          (Q.realization.path.pulse (momentTime late)))) := by
  subst k
  have ht : (momentTime late : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := by
    cases late <;> norm_num [momentTime]
  have hm := Q.race_moments rfl
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    simpa [momentBox,allowance,mindRelation] using Q.relation_interval ht i j
  · have hx := Q.activity ht i
    cases late <;> fin_cases i <;>
      norm_num [momentBox,momentTime,activityBox,mindActivity] at hx ⊢
    · exact hx
    · exact ⟨hx.1,hm.2.2.1⟩
    · exact ⟨hm.2.2.2.2,hx.2⟩
    · exact ⟨hm.2.2.2.1,hx.2⟩
  · exact Q.local_mem ht (.inl (.inr (.inr (.inl iba))))
  · exact Q.local_mem ht (.inl (.inr (.inr (.inr il))))
  · exact Q.local_mem ht (.inr (.inl i))
  · exact Q.local_mem ht (.inr (.inr i))

theorem competing_pool (hk : k = 1) :
    assembledInputs Q.realization.path.data (Q.realization.path.input (1 / 2))
        (Q.realization.path.pulse (1 / 2)) (Q.realization.path.state (1 / 2)) 1 <
      assembledInputs Q.realization.path.data (Q.realization.path.input (3 / 2))
        (Q.realization.path.pulse (3 / 2)) (Q.realization.path.state (3 / 2)) 1 := by
  subst k
  have hb (late : Bool) := (RExpr.bound_sound (momentBox late) ((data 1).transformedE 1)
    (pool_checked late).1).1 _ (Q.moment_mem rfl late)
  have h0 := hb false
  have h1 := hb true
  rw [(data 1).eval_transformedE (admissible 1)] at h0 h1
  have hu : ((RExpr.bound (momentBox false) ((data 1).transformedE 1)).hi : ℝ) ≤
      ((10 + 3 / 10000000 : ℚ) : ℝ) := Rat.cast_le.mpr (pool_checked false).2
  have hl : ((10 + 4 / 10000000 : ℚ) : ℝ) ≤
      ((RExpr.bound (momentBox true) ((data 1).transformedE 1)).lo : ℝ) :=
    Rat.cast_le.mpr (pool_checked true).2
  rw [Q.data_eq]
  change assembledInputs ((data 1).drift (admissible 1)) _ _ _ _ <
    assembledInputs ((data 1).drift (admissible 1)) _ _ _ _
  norm_num [momentTime] at h0 h1 hu hl
  linarith [h0.2,h1.1]

end Certified
end
end MindFormal.A678PracticeCounters
