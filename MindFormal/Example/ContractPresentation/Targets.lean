import MindFormal.Example.ContractPresentation.Coefficients
import MindFormal.Example.ContractPresentation.Worlds
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Whole-pool perturbation and the exact zero-perturbation comparison.
The latter is a deterministic reference, not the actual mean. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set
open scoped BigOperators

theorem input_eq (ε : ℝ) (s : MindState (Fin 12) 2 Unit Unit)
    (u q : Fin 12 → ℝ) (i : Fin 12) :
    assembledInputs (mind ε).drift u q s i =
      max (PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
        ∑ j, mindRelation s i j*mindActivity s j) 0 := by
  simp [assembledInputs,rawInput,mind,EquationInstance.drift,RationalMind.toInstance,
    positivePartTransform,oneContentDriftData,data,sub_eq_add_neg]

theorem input_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 12) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 20*ε)
    (u q : Fin 12 → ℝ) (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i : Fin 12) :
    |assembledInputs (mind ε).drift u q s i-u i| ≤ 244*ε := by
  rw [input_eq]
  have hd := PageFamily.drive_bounds hε.le (hu i) (hq i) (mindValue s i)
  have hp := prediction_bound hε.le s hx hW i
  have hraw : |(PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
      ∑ j, mindRelation s i j*mindActivity s j)-u i| ≤ 244*ε := by
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hp).1,(abs_le.mp hp).2,(hr i).1,(hr i).2]
  have hh := abs_max_sub_max_le_abs
    (PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
      ∑ j, mindRelation s i j*mindActivity s j) (u i) 0
  rw [max_eq_left (show (0:ℝ) ≤ u i from hu i)] at hh
  exact hh.trans hraw

theorem pool_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 12) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 20*ε)
    (u q : Fin 12 → ℝ) (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) :
    |pool (1/2) (assembledInputs (mind ε).drift u q s)-pool (1/2) u| ≤ 2928*ε := by
  have hh := TaskPreparations.sum_bound
    (fun i ↦ assembledInputs (mind ε).drift u q s i-u i)
    (input_error hε s hx hr hW u q hu hq)
  simp only [Finset.sum_sub_distrib,Nat.cast_ofNat] at hh
  dsimp [pool]
  rw [add_sub_add_left_eq_sub]
  linarith

theorem target_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 12) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 20*ε)
    (u q : Fin 12 → ℝ) (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i : Fin 12) :
    |normalizedTarget (1/2) (1/20) (assembledInputs (mind ε).drift u q s) i-
      normalizedTarget (1/2) (1/20) u i| ≤ 6344*ε := by
  have hh := normalizedTarget_lipschitz (g := (1/20:ℝ)) (by norm_num : (0:ℝ)<1/2)
    (assembledInputs (mind ε).drift u q s) u
    (fun j ↦ by rw [input_eq]; exact le_max_right _ _) hu i
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ input_error hε s hx hr hW u q hu hq j)
  norm_num at hh hs
  linarith

def referenceTarget (reverse expanded : Bool) (i : Fin 12) : ℝ :=
  normalizedTarget (1/2) (1/20) (presentation reverse expanded none) i

theorem reference_pool (reverse expanded : Bool) :
    pool (1/2) (presentation reverse expanded none) = if expanded then 6 else 4 := by
  cases reverse <;> cases expanded <;>
    norm_num [pool,presentation,favored,opposed,Fin.sum_univ_succ]

theorem reference_favored (reverse expanded : Bool) :
    referenceTarget reverse expanded (favored reverse) = if expanded then 7/60 else 1/5 := by
  unfold referenceTarget normalizedTarget
  rw [reference_pool]
  cases reverse <;> cases expanded <;> norm_num [presentation,favored,opposed]

theorem reference_opposed (reverse expanded : Bool) :
    referenceTarget reverse expanded (opposed reverse) = if expanded then 17/60 else 9/20 := by
  unfold referenceTarget normalizedTarget
  rw [reference_pool]
  cases reverse <;> cases expanded <;> norm_num [presentation,favored,opposed]

theorem reference_term (reverse expanded : Bool) (i : Fin 12) (hi : 2 ≤ i.val ∧ i.val < 10) :
    referenceTarget reverse expanded i = 0 := by
  unfold referenceTarget normalizedTarget
  rw [reference_pool]
  have h0 : i ≠ 0 := by intro h; subst i; norm_num at hi
  have h1 : i ≠ 1 := by intro h; subst i; norm_num at hi
  have h10 : i ≠ 10 := by intro h; subst i; norm_num at hi
  have h11 : i ≠ 11 := by intro h; subst i; norm_num at hi
  cases reverse <;> cases expanded <;> norm_num [presentation,favored,opposed,h0,h1,h10,h11]

/-- Constant-target solution, with the preparation's actual entering activity. -/
def referenceActivity (reverse expanded : Bool) (t : ℝ) (i : Fin 12) : ℝ :=
  mindActivity (start reverse).val i*Real.exp (-t)+
    referenceTarget reverse expanded i*(1-Real.exp (-t))

def referenceScore (reverse expanded : Bool) (t : ℝ) (i : Fin 12) : ℝ :=
  referenceActivity reverse expanded t i+
    mindValue (start reverse).val i 0 ()-mindValue (start reverse).val i 1 ()

theorem reference_scores (reverse expanded : Bool) :
    referenceScore reverse expanded horizon (favored reverse) =
      (if expanded then 103/320 else 128/320) ∧
    referenceScore reverse expanded horizon (opposed reverse) =
      (if expanded then 89/320 else 139/320) := by
  simp only [referenceScore,referenceActivity,exp_neg_horizon,
    reference_favored,reference_opposed]
  cases reverse <;> cases expanded <;> norm_num [start,mindActivity,mindValue,favored,opposed]

end
end MindFormal.ContractPresentation
