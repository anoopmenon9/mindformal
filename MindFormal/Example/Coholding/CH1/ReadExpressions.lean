import MindFormal.Example.Coholding.CH1.Reference
import MindFormal.Example.Coholding.CH1.CurrentPool
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Full current target and cutoff reads for CH1. The same expression is
used at the quadratic reference and at the actual two full states. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set RExpr
open scoped BigOperators
variable {V : Type}

def inputOfE (joint : Bool) (eps : RExpr V) : Fin 3 → RExpr V :=
  ![eps,if joint then eps else .const 0,.const 0]

def focusOfE : Fin 3 → RExpr V := ![.const 1,.const 0,.const 0]

def cutoffE (eps : RExpr V) (zj zs : Coord → RExpr V) : RExpr V :=
  let js := inputE eps zs (inputOfE false eps) focusOfE
  let jj := inputE eps zj (inputOfE true eps) focusOfE
  let J := js 0
  let R := .add (.add (.const 1) (js 1)) (js 2)
  let Y := zj (.inr (.inl 1))
  let ell := zj (.inl (0,1))
  let U := .sub (.sub (jj 0) J) (.mul Y ell)
  let L := .sub (.sub (.add (jj 1) (jj 2)) (js 1)) (js 2)
  .mul (.sub (.mul (.mul J L) (.inv R)) U) (.inv Y)

def currentInputs (joint : Bool) (ε : ℝ) (z : State) : Fin 3 → ℝ :=
  explicitInput ε (rightInput joint ε) holdingFocus z

def currentTarget (joint : Bool) (ε : ℝ) (z : State) : ℝ :=
  explicitTarget ε (rightInput joint ε) holdingFocus z 0

def fullCutoff (ε : ℝ) (zj zs : State) : ℝ :=
  cutoff 1 (currentInputs false ε zs) (currentInputs true ε zj) 0
    (mindActivity zj 1) (mindRelation zj 0 1)

theorem restPool_three (j : Fin 3 → ℝ) : restPool 1 j 0 = 1+j 1+j 2 := by
  norm_num [restPool,Fin.sum_univ_succ,Finset.sum_fin_eq_sum_range]
  ring

theorem eval_inputOfE (joint : Bool) (eps : RExpr V) (ρ : V → ℝ) :
    (fun i ↦ (inputOfE joint eps i).eval ρ) = rightInput joint (eps.eval ρ) := by
  funext i
  fin_cases i <;> cases joint <;> norm_num [inputOfE,rightInput,RExpr.eval]

theorem eval_focusOfE (ρ : V → ℝ) : (fun i ↦ (focusOfE i).eval ρ) = holdingFocus := by
  funext i
  fin_cases i <;> norm_num [focusOfE,holdingFocus,RExpr.eval]

theorem eval_inputE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (ρ : V → ℝ) (i : Fin 3) :
    (inputE eps z u q i).eval ρ =
      explicitInput (eps.eval ρ) (fun i ↦ (u i).eval ρ) (fun i ↦ (q i).eval ρ)
        (fun c ↦ (z c).eval ρ) i := by
  simp [inputE,driveE,ratioE,predictionE,RExpr.eval,explicitInput,
    RationalMind.listSum_finRange,mindRelation,mindActivity,mindTrace,mindValue,
    Saturation.ratio,Saturation.magnitude,div_eq_mul_inv,pow_two]

theorem eval_targetE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (ρ : V → ℝ) (i : Fin 3) :
    (targetE eps z u q i).eval ρ =
      explicitTarget (eps.eval ρ) (fun i ↦ (u i).eval ρ) (fun i ↦ (q i).eval ρ)
        (fun c ↦ (z c).eval ρ) i := by
  simp [targetE,RExpr.eval,RExpr.smul,eval_inputE,explicitTarget,
    RationalMind.listSum_finRange,div_eq_mul_inv]
  ring_nf

theorem eval_cutoffE (eps : RExpr V) (zj zs : Coord → RExpr V) (ρ : V → ℝ) :
    (cutoffE eps zj zs).eval ρ =
      fullCutoff (eps.eval ρ) (fun c ↦ (zj c).eval ρ) (fun c ↦ (zs c).eval ρ) := by
  simp only [cutoffE,RExpr.eval_sub,RExpr.eval,eval_inputE,eval_inputOfE,eval_focusOfE,
    fullCutoff,cutoff,restPool_three,currentInputs,mindActivity,mindRelation,Rat.cast_one]
  ring

/-- The five entries are single target, joint target, difference, cutoff and link. -/
abbrev Read := Fin 5

def referenceTargetE (joint : Bool) : RExpr (Fin 2) :=
  targetE (.var 0) (approximateE joint) (inputOfE joint (.var 0)) focusOfE 0

def readE (k : Read) : RExpr (Fin 2) :=
  if k = 0 then referenceTargetE false else if k = 1 then referenceTargetE true else
  if k = 2 then .sub (referenceTargetE true) (referenceTargetE false) else
  if k = 3 then cutoffE (.var 0) (approximateE true) (approximateE false) else
    approximateE true (.inl (0,1))

def leading0 : Read → ℚ := ![5/6,499/606,-1/101,1/10,0]
def leading1 : Read → ℚ := ![1/2000,3/2020,199/202000,-99/20000,1/200]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
-- The complete target, cutoff and link are checked before inferring any strict sign.
theorem read_enclosure_check : ∀ k,
    (QuadraticJet.compute (readE k)).ok = true ∧ (QuadraticJet.compute (readE k)).k ≤ 10^25 ∧
    (Affine.compute (QuadraticJet.compute (readE k)).a).ok = true ∧
    (Affine.compute (QuadraticJet.compute (readE k)).a).a = 0 ∧
    (Affine.compute (QuadraticJet.compute (readE k)).a).b = 0 ∧
    (Affine.compute (QuadraticJet.compute (readE k)).b).ok = true ∧
    (Affine.compute (QuadraticJet.compute (readE k)).b).a = leading0 k ∧
    (Affine.compute (QuadraticJet.compute (readE k)).b).b = leading1 k := by
  decide +kernel

theorem read_bound (k : Read) {ε s : ℝ} (hε : ε ∈ Icc (0:ℝ) (1/1000000))
    (hs : s ∈ Icc (0:ℝ) 40) :
    |(readE k).eval ![ε,s]-ε*((leading0 k:ℝ)+(leading1 k:ℝ)*s)| ≤ (10:ℝ)^25*ε^2 := by
  have hc := read_enclosure_check k
  have ha := Affine.sound (QuadraticJet.compute (readE k)).a hc.2.2.1 ![ε,s]
  have hb := Affine.sound (QuadraticJet.compute (readE k)).b hc.2.2.2.2.2.1 ![ε,s]
  rw [hc.2.2.2.1,hc.2.2.2.2.1] at ha
  rw [hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2] at hb
  norm_num at ha
  have hh := (QuadraticJet.sound (readE k) hc.1 ![ε,s] (scaled_in_box hε hs)).2
  rw [ha,hb] at hh
  simp only [sub_zero,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hk : ((QuadraticJet.compute (readE k)).k:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast hc.2.1
  exact hh.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg ε))

end
end MindFormal.CoholdingCH1
