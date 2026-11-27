import MindFormal.Example.Coholding.CH1.ReadExpressions
import MindFormal.Example.Coholding.CH1.Event
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Transfer of the full current reads to the original CH1 states. Both
pools, every learned coordinate and the positive sender margin are paid. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal

def pairedState (zj zs : State) : Bool × Coord → ℝ := fun p ↦ if p.1 then zj p.2 else zs p.2

def stateRead (k : Read) (ε : ℝ) (zj zs : State) : ℝ :=
  if k = 0 then currentTarget false ε zs else if k = 1 then currentTarget true ε zj else
  if k = 2 then currentTarget true ε zj-currentTarget false ε zs else
  if k = 3 then fullCutoff ε zj zs else mindRelation zj 0 1

def pairBox (p : Bool × Coord) : ℚ × ℚ :=
  match p.2 with
  | .inr (.inl i) => if p.1 = true ∧ i = 1 then (1/20,1) else (0,1)
  | .inr (.inr (.inr _)) => (0,1)
  | _ => (-1,1)

def pairedReadE (k : Read) : RExpr (Bool × Coord) :=
  let zj := fun c ↦ .var (true,c)
  let zs := fun c ↦ .var (false,c)
  let tj := targetE (.const epsilon) zj (inputOfE true (.const epsilon)) focusOfE 0
  let ts := targetE (.const epsilon) zs (inputOfE false (.const epsilon)) focusOfE 0
  if k = 0 then ts else if k = 1 then tj else if k = 2 then .sub tj ts else
    if k = 3 then cutoffE (.const epsilon) zj zs else .var (true,.inl (0,1))

set_option maxRecDepth 16000 in
theorem paired_read_check : ∀ k, ((pairedReadE k).bound pairBox).ok = true ∧
    ((pairedReadE k).bound pairBox).lip ≤ 10^25 := by decide +kernel

theorem eval_pairedReadE (k : Read) (zj zs : State) :
    (pairedReadE k).eval (pairedState zj zs) = stateRead k epsilon zj zs := by
  fin_cases k <;> simp [pairedReadE,stateRead,eval_targetE,eval_cutoffE,eval_inputOfE,
    eval_focusOfE,pairedState,RExpr.eval,currentTarget,mindRelation]

theorem eval_readE (k : Read) (ε s : ℝ) :
    (readE k).eval ![ε,s] =
      stateRead k ε (approximate true ε (ε*s)) (approximate false ε (ε*s)) := by
  fin_cases k <;> simp [readE,referenceTargetE,stateRead,eval_targetE,eval_cutoffE,
    eval_approximateE,eval_inputOfE,eval_focusOfE,RExpr.eval,currentTarget,mindRelation]

theorem pair_in_box (zj zs : State) (hzj : PhysicalMindState zj) (hzs : PhysicalMindState zs)
    (hnj : ‖zj‖ ≤ 1) (hns : ‖zs‖ ≤ 1) (hy : 1/20 ≤ mindActivity zj 1) :
    RExpr.InBox pairBox (pairedState zj zs) := by
  have hcj (c : Coord) := abs_le.mp ((norm_le_pi_norm zj c).trans hnj)
  have hcs (c : Coord) := abs_le.mp ((norm_le_pi_norm zs c).trans hns)
  intro p
  rcases p with ⟨joint,c⟩
  rcases c with ij | (i | (iba | il))
  · cases joint
    · simpa [pairBox,pairedState] using hcs (.inl ij)
    · simpa [pairBox,pairedState] using hcj (.inl ij)
  · cases joint
    · simpa [pairBox,pairedState,mindActivity] using And.intro (hzs.1 i) (hcs (.inr (.inl i))).2
    · by_cases hi : i = 1
      · subst i
        simpa [pairBox,pairedState,mindActivity] using And.intro hy (hcj (.inr (.inl 1))).2
      · simpa [pairBox,pairedState,mindActivity,hi] using And.intro (hzj.1 i) (hcj (.inr (.inl i))).2
  · cases joint
    · simpa [pairBox,pairedState] using hcs (.inr (.inr (.inl iba)))
    · simpa [pairBox,pairedState] using hcj (.inr (.inr (.inl iba)))
  · cases joint
    · simpa [pairBox,pairedState,mindTrace] using And.intro (hzs.2 il.1 il.2) (hcs (.inr (.inr (.inr il)))).2
    · simpa [pairBox,pairedState,mindTrace] using And.intro (hzj.2 il.1 il.2) (hcj (.inr (.inr (.inr il)))).2

theorem paired_read_lipschitz (k : Read) (zj zs yj ys : State) {b : ℝ}
    (hz : RExpr.InBox pairBox (pairedState zj zs)) (hy : RExpr.InBox pairBox (pairedState yj ys))
    (hj : ‖zj-yj‖ ≤ b) (hs : ‖zs-ys‖ ≤ b) :
    |stateRead k epsilon zj zs-stateRead k epsilon yj ys| ≤ (10:ℝ)^25*b := by
  rw [←eval_pairedReadE,←eval_pairedReadE]
  have hb : 0 ≤ b := (norm_nonneg _).trans hj
  have hc := paired_read_check k
  have hh := (RExpr.bound_sound pairBox (pairedReadE k) hc.1).2 _ _ b hz hy (by
    intro p
    rcases p with ⟨joint,c⟩
    cases joint
    · simpa only [pairedState,Bool.false_eq_true,ite_false,Pi.sub_apply,Real.norm_eq_abs] using
        (norm_le_pi_norm (zs-ys) c).trans hs
    · simpa only [pairedState,ite_true,Pi.sub_apply,Real.norm_eq_abs] using
        (norm_le_pi_norm (zj-yj) c).trans hj)
  have hl : (((pairedReadE k).bound pairBox).lip:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast hc.2
  exact hh.trans (mul_le_mul_of_nonneg_right hl hb)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem tube_state_norm (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((run joint e he G hG).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap)
    (t : HorizonTime (finiteHorizon:ℝ)) : ‖((run joint e he G hG).supportHistory ω).state t‖ ≤ 1 := by
  have hn := norm_add_le
    (((run joint e he G hG).supportHistory ω).state t-(reference joint).path t) ((reference joint).path t)
  rw [sub_add_cancel] at hn
  have hc : errorCap < 1/5 := by norm_num [errorCap,epsilon]
  linarith [hclose t,reference_norm_bound joint t]

theorem actual_held (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((run joint e he G hG).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap)
    (t : HorizonTime (finiteHorizon:ℝ)) (i : Fin 3) (hi : joint = true ∨ i = 0) :
    1/20 < mindActivity (((run joint e he G hG).supportHistory ω).state t) i := by
  have hh := window_box t
  have hb := (CoholdingSource.held_activity_bounds joint hh.1 hh.2 i hi).1
  rw [←approximate_activity] at hb
  have hd : |mindActivity (((run joint e he G hG).supportHistory ω).state t) i-
      mindActivity (approximate joint epsilon t) i| ≤ errorCap :=
    by simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,
      ContinuousMap.coe_mk] using (norm_le_pi_norm _ (.inr (.inl i))).trans (hclose t)
  have hc : errorCap < 1/100 := by norm_num [errorCap,epsilon]
  linarith [(abs_le.mp hd).1]

theorem actual_read_bound (k : Read) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((run joint e he G hG).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap)
    (t : HorizonTime (finiteHorizon:ℝ)) :
    |stateRead k epsilon (((run true e he G hG).supportHistory ω).state t)
        (((run false e he G hG).supportHistory ω).state t)-
      (epsilon:ℝ)*((leading0 k:ℝ)+(leading1 k:ℝ)*((t:ℝ)/(epsilon:ℝ)))| ≤
        (10:ℝ)^26*(epsilon:ℝ)^2 := by
  have hh := window_box t
  have hnorm (joint) := tube_state_norm joint e he G hG ω (hclose joint) t
  have hphy (joint) := (((run joint e he G hG).supportHistory ω).realPath t).property
  have hj := actual_held true e he G hG ω (hclose true) t 1 (Or.inl rfl)
  have hy := (CoholdingSource.held_activity_bounds true hh.1 hh.2 1 (Or.inl rfl)).1
  rw [←approximate_activity] at hy
  have hl := paired_read_lipschitz k _ _ _ _
    (pair_in_box _ _ (hphy true) (hphy false) (hnorm true) (hnorm false) hj.le)
    (pair_in_box _ _ (reference_physical true hh.1 hh.2) (reference_physical false hh.1 hh.2)
      ((reference_norm_bound true t).trans (by norm_num))
      ((reference_norm_bound false t).trans (by norm_num)) (by linarith))
    (hclose true t) (hclose false t)
  have hr := read_bound k hh.1 (scaled_time t)
  rw [eval_readE,mul_div_cancel₀ _ (show (epsilon:ℝ) ≠ 0 by norm_num [epsilon])] at hr
  have hsmall : (10:ℝ)^25*errorCap+(10:ℝ)^25*(epsilon:ℝ)^2 ≤ (10:ℝ)^26*(epsilon:ℝ)^2 := by
    norm_num [errorCap,epsilon]
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans hsmall)

end
end MindFormal.CoholdingCH1
