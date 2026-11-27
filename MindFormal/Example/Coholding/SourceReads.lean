import MindFormal.Example.Coholding.SourceCutoff
import MindFormal.Example.Coholding.SourceInitial
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: transfer complete target and cutoff reads to the original
own-noise paths. The reference writers keep moving and every read error
is paid before a strict sign is inferred. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def sourceTarget (joint : Bool) (ε : ℝ) (z : State) : ℝ :=
  max (positiveInput joint ε z 0/(1+∑ i, positiveInput joint ε z i)-ε/6) 0

theorem source_target_as_drift (joint : Bool) (ε : ℝ) (z : State) :
    sourceTarget joint ε z = explicitDrift joint ε sourceFocus z (.inr (.inl 0))+
      mindActivity z 0 := by
  unfold sourceTarget positiveInput explicitDrift
  ring

theorem reference_target_read (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    sourceTarget joint ε (approximate joint ε t) =
      rawReferenceInput joint ε t sourceFocus 0/referencePool joint ε t sourceFocus-ε/6 := by
  have hr (i : Fin 3) : positiveInput joint ε (approximate joint ε t) i =
      rawReferenceInput joint ε t sourceFocus i :=
    max_eq_left (raw_input_nonnegative joint hε ht sourceFocus source_focus_bounds i)
  simp only [sourceTarget,hr]
  exact max_eq_left (active_branch joint hε ht sourceFocus source_focus_bounds 0 (Or.inr rfl))

theorem source_target_lipschitz (joint : Bool) (z y : State)
    (hz : PhysicalMindState z) (hy : PhysicalMindState y) (hnz : ‖z‖ ≤ 1) (hny : ‖y‖ ≤ 1) :
    |sourceTarget joint epsilon z-sourceTarget joint epsilon y| ≤ 1000001*‖z-y‖ := by
  have hd := (norm_le_pi_norm _ (.inr (.inl 0))).trans
    (local_drift_lipschitz joint 0 sourceFocus source_focus_bounds z y hz hy hnz hny)
  have heq (s : State) (hs : PhysicalMindState s) :=
    explicit_drift joint epsilon epsilon_positive epsilon_admissible 0 sourceFocus s hs (.inr (.inl 0))
  have hh : |explicitDrift joint epsilon sourceFocus z (.inr (.inl 0))-
      explicitDrift joint epsilon sourceFocus y (.inr (.inl 0))| ≤ 1000000*‖z-y‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,heq z hz,heq y hy] using hd
  have hx : |mindActivity z 0-mindActivity y 0| ≤ ‖z-y‖ := norm_le_pi_norm (z-y) (.inr (.inl 0))
  rw [source_target_as_drift,source_target_as_drift]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem tube_state_norm (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    ‖((experiment joint e he G hG).supportHistory ω).state t‖ ≤ 1 := by
  have hn := norm_add_le
    (((experiment joint e he G hG).supportHistory ω).state t-
      (reference joint epsilon epsilon_positive.le epsilon_small).path t)
    ((reference joint epsilon epsilon_positive.le epsilon_small).path t)
  rw [sub_add_cancel] at hn
  have hc : errorCap < 1/5 := by norm_num [errorCap,epsilon]
  linarith [hclose t,reference_norm_bound joint t]

theorem target_tube_error (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    |sourceTarget joint epsilon (((experiment joint e he G hG).supportHistory ω).state t)-
      sourceTarget joint epsilon (approximate joint epsilon t)| ≤ 1000001*errorCap := by
  have hb := window_box epsilon_positive.le epsilon_small t
  exact (source_target_lipschitz joint _ _
    (((experiment joint e he G hG).supportHistory ω).realPath t).property
    (reference_physical joint hb.1 hb.2) (tube_state_norm joint e he G hG ω hclose t)
    ((reference_norm_bound joint t).trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (hclose t) (by norm_num))

theorem cutoff_tube_error (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) :
    |fullCutoff epsilon (((experiment true e he G hG).supportHistory ω).state t)
        (((experiment false e he G hG).supportHistory ω).state t)-referenceCutoff epsilon t| ≤
      1000000*errorCap := by
  have hb := window_box epsilon_positive.le epsilon_small t
  have hj := (actual_awareness_and_Y true e he G hG ω (hclose true) t 1 (Or.inl rfl)).1.le
  have hy := (held_activity_bounds true hb.1 hb.2 1 (Or.inl rfl)).1
  have hrefj := reference_norm_bound true t
  have hrefs := reference_norm_bound false t
  have hc := cutoff_lipschitz
    (((experiment true e he G hG).supportHistory ω).state t)
    (((experiment false e he G hG).supportHistory ω).state t)
    (approximate true epsilon t) (approximate false epsilon t)
    (cutoff_in_box _ _
      (((experiment true e he G hG).supportHistory ω).realPath t).property
      (((experiment false e he G hG).supportHistory ω).realPath t).property
      (tube_state_norm true e he G hG ω (hclose true) t)
      (tube_state_norm false e he G hG ω (hclose false) t) hj)
    (cutoff_in_box _ _ (reference_physical true hb.1 hb.2) (reference_physical false hb.1 hb.2)
      (hrefj.trans (by norm_num)) (hrefs.trans (by norm_num)) (by linarith))
    (hclose true t) (hclose false t)
  rw [reference_full_cutoff hb.1 hb.2] at hc
  exact hc

def crossTime : HorizonTime (shortHorizon : ℝ) :=
  ⟨15*(epsilon : ℝ),by rw [short_horizon_value]; norm_num [epsilon]⟩

theorem cross_time_value : (crossTime : ℝ) = 15*(epsilon : ℝ) := rfl

theorem actual_cutoff_crossing (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ joint, ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) :
    let ell := mindRelation (((experiment true e he G hG).supportHistory ω).state crossTime) 0 1
    let chi := fullCutoff epsilon (((experiment true e he G hG).supportHistory ω).state crossTime)
      (((experiment false e he G hG).supportHistory ω).state crossTime)
    |ell-(3/40)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2 ∧
      |chi-(103/4000)*(epsilon : ℝ)| ≤ 100000001*(epsilon : ℝ)^2 ∧ 0 < chi ∧ chi < ell := by
  dsimp only
  have hc := cutoff_tube_error e he G hG ω hclose crossTime
  have hl : |mindRelation (((experiment true e he G hG).supportHistory ω).state crossTime) 0 1-
      referenceLink epsilon crossTime| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,ContinuousMap.coe_mk,
      referenceLink,mindRelation] using
      (norm_le_pi_norm _ (.inl (0,1))).trans (hclose true crossTime)
  have heps : (epsilon : ℝ) ∈ Icc (0 : ℝ) (1/1000000) := by norm_num [epsilon]
  have hcr := printed_cutoff_bound heps
  have hlr := printed_link_bound heps
  rw [cross_time_value] at hc hl
  have hsmall : 1000000*errorCap ≤ (epsilon : ℝ)^2 := by norm_num [errorCap,epsilon]
  have hsmall' : errorCap ≤ (epsilon : ℝ)^2 := by norm_num [errorCap,epsilon]
  have hbL : |mindRelation (((experiment true e he G hG).supportHistory ω).state crossTime) 0 1-
      (3/40)*(epsilon : ℝ)| ≤ 1000001*(epsilon : ℝ)^2 := by
    rw [cross_time_value]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hlr).1,(abs_le.mp hlr).2]
  have hbC : |fullCutoff epsilon (((experiment true e he G hG).supportHistory ω).state crossTime)
      (((experiment false e he G hG).supportHistory ω).state crossTime)-
        (103/4000)*(epsilon : ℝ)| ≤ 100000001*(epsilon : ℝ)^2 := by
    rw [cross_time_value]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hcr).1,(abs_le.mp hcr).2]
  have hpos : 100000001*(epsilon : ℝ)^2 < (103/4000)*(epsilon : ℝ) := by norm_num [epsilon]
  have hgap : (103/4000)*(epsilon : ℝ)+100000001*(epsilon : ℝ)^2 <
      (3/40)*(epsilon : ℝ)-1000001*(epsilon : ℝ)^2 := by norm_num [epsilon]
  exact ⟨hbL,hbC,by linarith [(abs_le.mp hbC).1],
    by linarith [(abs_le.mp hbC).2,(abs_le.mp hbL).1]⟩

end
end MindFormal.CoholdingSource
