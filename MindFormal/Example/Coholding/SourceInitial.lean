import MindFormal.Example.Coholding.SourceTargets
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: the initial complete drift and the chain-rule target-rate
coefficient. The rate is a deterministic drift calculation; no derivative
of a Brownian sample path is asserted. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def initialPool (joint : Bool) (ε : ℝ) : ℝ :=
  if joint then 101/100+(11/5)*ε else 1+(11/10)*ε

def initialInput (joint : Bool) (ε : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then ε else if i = 1 then (if joint then ε else 0)
    else if joint then 1/100+ε/5 else ε/10

def initialActivityRate (joint : Bool) (ε : ℝ) (i : Fin 3) : ℝ :=
  if joint = true ∨ i = 0 then initialInput joint ε i/initialPool joint ε-ε/6-1/10 else 0

def initialRelationRate (joint : Bool) (ε : ℝ) (i j : Fin 3) : ℝ :=
  if joint then
    if i = 2 then if j = 2 then -1/2000-ε/100 else 9/2000-(3/50)*ε
    else 1/200+ε/20
  else if i = 0 ∧ j = 0 then 1/200+ε/20
    else if i = 2 ∧ j = 0 then -ε/200 else 0

theorem initial_pool_formula (joint : Bool) (ε : ℝ) :
    referencePool joint ε 0 sourceFocus = initialPool joint ε := by
  cases joint <;>
    norm_num [referencePool,rawReferenceInput,sourceDrive,sourceInput,sourceFocus,
      mindActivity,mindRelation,approximate,coefficient0,coefficient1,coefficient2,reval,
      Fin.sum_univ_succ,initialPool] <;> ring

theorem initial_input_formula (joint : Bool) (ε : ℝ) (i : Fin 3) :
    rawReferenceInput joint ε 0 sourceFocus i = initialInput joint ε i := by
  cases joint <;> fin_cases i <;>
    norm_num [rawReferenceInput,sourceDrive,sourceInput,sourceFocus,mindActivity,mindRelation,
      approximate,coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ,initialInput] <;> ring

theorem initial_activity_field (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (i : Fin 3) :
    explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inr (.inl i)) =
      initialActivityRate joint ε i := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1/25000) := by norm_num
  have hr (j : Fin 3) : max (explicitInput joint ε sourceFocus (approximate joint ε 0) j) 0 =
      rawReferenceInput joint ε 0 sourceFocus j :=
    max_eq_left (raw_input_nonnegative joint hε h0 sourceFocus source_focus_bounds j)
  simp only [explicitDrift,hr]
  change max (rawReferenceInput joint ε 0 sourceFocus i/referencePool joint ε 0 sourceFocus-ε/6) 0-
    mindActivity (approximate joint ε 0) i = _
  by_cases hi : joint = true ∨ i = 0
  · rw [max_eq_left (active_branch joint hε h0 sourceFocus source_focus_bounds i hi),
      initial_input_formula,initial_pool_formula]
    simp [initialActivityRate,hi,mindActivity,approximate,coefficient0,reval]
  · have hj : joint = false := by cases joint <;> simp_all
    subst joint
    have hi0 : i ≠ 0 := fun hh ↦ hi (Or.inr hh)
    rw [max_eq_right (inactive_branch hε h0 sourceFocus source_focus_bounds i hi0)]
    simp [initialActivityRate,mindActivity,approximate,coefficient0,reval,hi0]

theorem initial_relation_field (joint : Bool) (ε : ℝ) (i j : Fin 3) :
    explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inl (i,j)) =
      initialRelationRate joint ε i j := by
  cases joint <;> fin_cases i <;> fin_cases j <;>
    norm_num [explicitDrift,sourceDrive,sourceInput,sourceFocus,mindTrace,mindActivity,mindRelation,
      approximate,coefficient0,coefficient1,coefficient2,reval,initialRelationRate,Fin.sum_univ_succ] <;> ring

/-- The complete derivative of D+Wx along the deterministic assembled
field. D is constant on this native focus interval. Every relation and
activity derivative, including h's recurrent row, is retained. -/
def initialRawRate (joint : Bool) (ε : ℝ) (i : Fin 3) : ℝ :=
  ∑ j, (explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inl (i,j))*
      mindActivity (approximate joint ε 0) j+
    mindRelation (approximate joint ε 0) i j*
      explicitDrift joint ε sourceFocus (approximate joint ε 0) (.inr (.inl j)))

def initialPoolRateNumerator (joint : Bool) (ε : ℝ) : ℝ :=
  if joint then
    (2*(3/2000+(3/200)*ε)+17/20000-(13/1000)*ε-
      2*ε*(ε/6+1/10)-(1/10)*(ε/6+1/10))*initialPool true ε+
      2*ε^2+(1/10)*(1/100+ε/5)
  else (1/2000+ε/200-ε/2000-ε*(ε/6+1/10))*initialPool false ε+ε^2

theorem initial_raw_receiver (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    initialRawRate joint ε 0 = if joint then 3/2000+(3/200)*ε else 1/2000+ε/200 := by
  simp only [initialRawRate,initial_relation_field,initial_activity_field joint hε]
  cases joint <;>
    norm_num [initialRelationRate,mindRelation,mindActivity,approximate,coefficient0,
      coefficient1,coefficient2,reval,Fin.sum_univ_succ] <;> ring

theorem initial_pool_rate (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    ∑ i, initialRawRate joint ε i = initialPoolRateNumerator joint ε/initialPool joint ε := by
  have hp : initialPool joint ε ≠ 0 := by
    cases joint <;> norm_num [initialPool] <;> linarith [hε.1]
  simp only [initialRawRate,initial_relation_field,initial_activity_field joint hε]
  cases joint <;>
    norm_num [initialRelationRate,initialActivityRate,initialInput,mindRelation,mindActivity,
      approximate,coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ,
      initialPoolRateNumerator]
  all_goals field_simp [hp]
  all_goals norm_num [initialPool]
  all_goals ring

/-- Quotient-rule value for the positive normalized target, computed
from the complete assembled field, rather than from a frozen writer. -/
def initialTargetRate (joint : Bool) (ε : ℝ) : ℝ :=
  (initialRawRate joint ε 0*initialPool joint ε-ε*∑ i, initialRawRate joint ε i)/
    initialPool joint ε^2

theorem initial_rate_polynomial (ε : ℝ) :
    ((3/2000+(3/200)*ε)*initialPool true ε^2-ε*initialPoolRateNumerator true ε)*
        initialPool false ε^3-
      ((1/2000+ε/200)*initialPool false ε^2-ε*initialPoolRateNumerator false ε)*
        initialPool true ε^3-
      (199/202000)*initialPool true ε^3*initialPool false ε^3 =
      ε*reval initialRateRemainder ε := by
  norm_num [initialPool,initialPoolRateNumerator,initialRateRemainder,reval]
  ring

theorem initial_target_rate_bound {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) :
    |initialTargetRate true ε-initialTargetRate false ε-199/202000| ≤ 1000000*ε := by
  have hpj : 1 ≤ initialPool true ε := by norm_num [initialPool]; linarith [hε.1]
  have hps : 1 ≤ initialPool false ε := by norm_num [initialPool]; linarith [hε.1]
  have hp : 1 ≤ initialPool true ε^3*initialPool false ε^3 := by
    calc
      (1 : ℝ) = 1^3*1^3 := by norm_num
      _ ≤ _ := by gcongr
  have hid : initialTargetRate true ε-initialTargetRate false ε-199/202000 =
      ε*reval initialRateRemainder ε/(initialPool true ε^3*initialPool false ε^3) := by
    rw [←initial_rate_polynomial]
    unfold initialTargetRate
    rw [initial_raw_receiver true hε,initial_raw_receiver false hε,
      initial_pool_rate true hε,initial_pool_rate false hε]
    norm_num
    field_simp [show initialPool true ε ≠ 0 by linarith,show initialPool false ε ≠ 0 by linarith]
  rw [hid,abs_div,abs_of_nonneg (by linarith : 0 ≤ initialPool true ε^3*initialPool false ε^3)]
  apply (div_le_self (abs_nonneg _) hp).trans
  rw [abs_mul,abs_of_nonneg hε.1]
  nlinarith [mul_le_mul_of_nonneg_left
    (printed_poly_bound _ printed_remainder_check.2.2.2 hε) hε.1]

end
end MindFormal.CoholdingSource
