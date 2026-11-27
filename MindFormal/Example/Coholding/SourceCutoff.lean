import MindFormal.Example.Coholding.SourceTargets
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: the complete, changing cutoff is a locally Lipschitz read of
both full states. Positive parts retain the inactive single-arm pool. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def positiveInput (joint : Bool) (ε : ℝ) (z : State) (i : Fin 3) : ℝ :=
  max (explicitInput joint ε sourceFocus z i) 0

def fullCutoff (ε : ℝ) (zj zs : State) : ℝ :=
  let J := positiveInput false ε zs 0
  let R := 1+positiveInput false ε zs 1+positiveInput false ε zs 2
  let Y := mindActivity zj 1
  let ell := mindRelation zj 0 1
  let U := positiveInput true ε zj 0-J-Y*ell
  let L := positiveInput true ε zj 1+positiveInput true ε zj 2-
    positiveInput false ε zs 1-positiveInput false ε zs 2
  (J*L/R-U)/Y

def pairedState (zj zs : State) : Bool × Coord → ℝ := fun p ↦ if p.1 then zj p.2 else zs p.2

def pairInputE (joint : Bool) (i : Fin 3) : RExpr (Bool × Coord) :=
  .add (.const (if i = 0 ∨ joint = true ∧ i = 1 then epsilon else 0))
    (RExpr.sumL (List.finRange 3) fun j ↦
      .mul (.var (joint,.inl (i,j))) (.var (joint,.inr (.inl j))))

def pairPositiveE (joint : Bool) (i : Fin 3) : RExpr (Bool × Coord) := .pos (pairInputE joint i)

def cutoffE : RExpr (Bool × Coord) :=
  let J := pairPositiveE false 0
  let R := .add (.add (.const 1) (pairPositiveE false 1)) (pairPositiveE false 2)
  let Y := .var (true,.inr (.inl 1))
  let ell := .var (true,.inl (0,1))
  let U := RExpr.sub (RExpr.sub (pairPositiveE true 0) J) (.mul Y ell)
  let L := RExpr.sub (RExpr.sub (.add (pairPositiveE true 1) (pairPositiveE true 2))
    (pairPositiveE false 1)) (pairPositiveE false 2)
  .mul (RExpr.sub (.mul (.mul J L) (.inv R)) U) (.inv Y)

def cutoffBox (p : Bool × Coord) : ℚ × ℚ :=
  match p.2 with
  | .inr (.inl i) => if p.1 = true ∧ i = 1 then (1/20,1) else (0,1)
  | .inr (.inr (.inr _)) => (0,1)
  | _ => (-1,1)

set_option maxRecDepth 4000 in
theorem cutoff_enclosure_check : (cutoffE.bound cutoffBox).ok = true ∧
    (cutoffE.bound cutoffBox).lip ≤ 1000000 := by decide +kernel

theorem eval_pair_input (joint : Bool) (i : Fin 3) (zj zs : State) :
    (pairInputE joint i).eval (pairedState zj zs) =
      explicitInput joint epsilon sourceFocus (if joint then zj else zs) i := by
  simp only [pairInputE,RExpr.eval,RExpr.eval_sumL,RationalMind.listSum_finRange]
  cases joint <;> fin_cases i <;>
    norm_num [pairedState,explicitInput,sourceDrive,sourceInput,sourceFocus,
      mindActivity,mindRelation,Fin.sum_univ_succ]

theorem eval_cutoff (zj zs : State) : cutoffE.eval (pairedState zj zs) = fullCutoff epsilon zj zs := by
  simp only [cutoffE,pairPositiveE,RExpr.eval,eval_pair_input,RExpr.sub,fullCutoff,
    positiveInput,pairedState,mindActivity,mindRelation,div_eq_mul_inv,Bool.false_eq_true,↓reduceIte]
  ring

theorem cutoff_in_box (zj zs : State)
    (hzj : PhysicalMindState zj) (hzs : PhysicalMindState zs)
    (hnj : ‖zj‖ ≤ 1) (hns : ‖zs‖ ≤ 1) (hy : 1/20 ≤ mindActivity zj 1) :
    RExpr.InBox cutoffBox (pairedState zj zs) := by
  have hcj (c : Coord) := abs_le.mp ((norm_le_pi_norm zj c).trans hnj)
  have hcs (c : Coord) := abs_le.mp ((norm_le_pi_norm zs c).trans hns)
  intro p
  rcases p with ⟨joint,c⟩
  rcases c with ij | (i | (iba | il))
  · cases joint
    · simpa [cutoffBox,pairedState] using hcs (.inl ij)
    · simpa [cutoffBox,pairedState] using hcj (.inl ij)
  · cases joint
    · simpa [cutoffBox,pairedState,mindActivity] using And.intro (hzs.1 i) (hcs (.inr (.inl i))).2
    · by_cases hi : i = 1
      · subst i
        simpa [cutoffBox,pairedState,mindActivity] using And.intro hy (hcj (.inr (.inl 1))).2
      · simpa [cutoffBox,pairedState,mindActivity,hi] using And.intro (hzj.1 i) (hcj (.inr (.inl i))).2
  · cases joint
    · simpa [cutoffBox,pairedState] using hcs (.inr (.inr (.inl iba)))
    · simpa [cutoffBox,pairedState] using hcj (.inr (.inr (.inl iba)))
  · cases joint
    · simpa [cutoffBox,pairedState,mindTrace] using And.intro (hzs.2 il.1 il.2) (hcs (.inr (.inr (.inr il)))).2
    · simpa [cutoffBox,pairedState,mindTrace] using And.intro (hzj.2 il.1 il.2) (hcj (.inr (.inr (.inr il)))).2

theorem cutoff_lipschitz (zj zs yj ys : State) {b : ℝ}
    (hz : RExpr.InBox cutoffBox (pairedState zj zs))
    (hy : RExpr.InBox cutoffBox (pairedState yj ys))
    (hj : ‖zj-yj‖ ≤ b) (hs : ‖zs-ys‖ ≤ b) :
    |fullCutoff epsilon zj zs-fullCutoff epsilon yj ys| ≤ 1000000*b := by
  rw [←eval_cutoff,←eval_cutoff]
  have hb : 0 ≤ b := (norm_nonneg _).trans hj
  have hh := (RExpr.bound_sound cutoffBox cutoffE cutoff_enclosure_check.1).2 _ _ b hz hy (by
    intro p
    cases p with
    | mk joint c =>
      cases joint
      · simpa only [pairedState,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Real.norm_eq_abs] using
          (norm_le_pi_norm _ c).trans hs
      · simpa only [pairedState,↓reduceIte,Pi.sub_apply,Real.norm_eq_abs] using
          (norm_le_pi_norm _ c).trans hj)
  have hl : ((cutoffE.bound cutoffBox).lip : ℝ) ≤ 1000000 := by
    exact_mod_cast cutoff_enclosure_check.2
  exact hh.trans (mul_le_mul_of_nonneg_right hl hb)

theorem reference_full_cutoff {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    fullCutoff ε (approximate true ε t) (approximate false ε t) = referenceCutoff ε t := by
  have hr (joint : Bool) (i : Fin 3) : positiveInput joint ε (approximate joint ε t) i =
      rawReferenceInput joint ε t sourceFocus i :=
    max_eq_left (raw_input_nonnegative joint hε ht sourceFocus source_focus_bounds i)
  simp only [fullCutoff,hr,referenceCutoff,referenceJ,referenceR,referenceU,referenceL,
    referenceY,referenceLink]

end
end MindFormal.CoholdingSource
