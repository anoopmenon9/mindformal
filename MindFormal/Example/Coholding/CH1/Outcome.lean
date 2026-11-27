import MindFormal.Example.Coholding.CH1.ReadBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Strict CH1 margins after paying the full equation defect and both
own-noise errors. The cost, indispensable link and activity recovery all
belong to the same two native experiments. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def earlyTime : HorizonTime (finiteHorizon:ℝ) := ⟨epsilon,by rw [horizon_value]; norm_num [epsilon]⟩
def crossTime : HorizonTime (finiteHorizon:ℝ) := ⟨15*(epsilon:ℝ),by rw [horizon_value]; norm_num [epsilon]⟩
def lateTime : HorizonTime (finiteHorizon:ℝ) := ⟨finiteHorizon,finiteHorizon.coe_nonneg,le_rfl⟩

abbrev actualState (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) := ((run joint e he G hG).supportHistory ω).state t

def Close (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) : Prop := ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖actualState joint e he G hG ω t-(reference joint).path t‖ ≤ errorCap

theorem receiver_targets_positive (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (joint : Bool) :
    0 < currentTarget joint epsilon (actualState joint e he G hG ω t) := by
  have hs := (scaled_time t).1
  have heps : (0:ℝ) < epsilon := by exact_mod_cast epsilon_positive
  have hm : (10:ℝ)^26*(epsilon:ℝ)^2 < (epsilon:ℝ)/100 := by norm_num [epsilon]
  cases joint
  · have hh := actual_read_bound 0 e he G hG ω hc t
    norm_num [stateRead,leading0,leading1] at hh
    have hp := mul_nonneg heps.le hs
    linarith [(abs_le.mp hh).1]
  · have hh := actual_read_bound 1 e he G hG ω hc t
    norm_num [stateRead,leading0,leading1] at hh
    have hp := mul_nonneg heps.le hs
    linarith [(abs_le.mp hh).1]

theorem early_target_cost (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    currentTarget true epsilon (actualState true e he G hG ω earlyTime) <
      currentTarget false epsilon (actualState false e he G hG ω earlyTime) := by
  have hh := actual_read_bound 2 e he G hG ω hc earlyTime
  have hr : (earlyTime:ℝ)/(epsilon:ℝ) = 1 := by norm_num [earlyTime,epsilon]
  rw [hr] at hh
  norm_num [stateRead,leading0,leading1] at hh
  have hm : (epsilon:ℝ)*(-1/101+199/202000)+(10:ℝ)^26*(epsilon:ℝ)^2 < 0 := by norm_num [epsilon]
  linarith [(abs_le.mp hh).2]

theorem sustained_target_help (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (ht : (crossTime:ℝ) ≤ t) :
    currentTarget false epsilon (actualState false e he G hG ω t) <
      currentTarget true epsilon (actualState true e he G hG ω t) := by
  have hh := actual_read_bound 2 e he G hG ω hc t
  norm_num [stateRead,leading0,leading1] at hh
  have heps : (0:ℝ) < epsilon := by exact_mod_cast epsilon_positive
  have hs : 15 ≤ (t:ℝ)/(epsilon:ℝ) := (le_div_iff₀ heps).mpr (by simpa only [crossTime] using ht)
  have hp := mul_le_mul_of_nonneg_left hs heps.le
  have hm : (10:ℝ)^26*(epsilon:ℝ)^2 < (epsilon:ℝ)*(-1/101+(199/202000)*15) := by norm_num [epsilon]
  linarith [(abs_le.mp hh).1]

theorem cutoff_crossing (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    let zj := actualState true e he G hG ω crossTime
    let zs := actualState false e he G hG ω crossTime
    |mindRelation zj 0 1-(3/40)*(epsilon:ℝ)| ≤ (10:ℝ)^26*(epsilon:ℝ)^2 ∧
    |fullCutoff epsilon zj zs-(103/4000)*(epsilon:ℝ)| ≤ (10:ℝ)^26*(epsilon:ℝ)^2 ∧
    0 < fullCutoff epsilon zj zs ∧ fullCutoff epsilon zj zs < mindRelation zj 0 1 := by
  dsimp only
  have hl := actual_read_bound 4 e he G hG ω hc crossTime
  have hh := actual_read_bound 3 e he G hG ω hc crossTime
  have hr : (crossTime:ℝ)/(epsilon:ℝ) = 15 := by norm_num [crossTime,epsilon]
  rw [hr] at hl hh
  norm_num [stateRead,leading0,leading1] at hl hh
  have hm : (10:ℝ)^26*(epsilon:ℝ)^2 < (103/4000)*(epsilon:ℝ) := by norm_num [epsilon]
  have hg : (103/4000)*(epsilon:ℝ)+(10:ℝ)^26*(epsilon:ℝ)^2 <
      (3/40)*(epsilon:ℝ)-(10:ℝ)^26*(epsilon:ℝ)^2 := by norm_num [epsilon]
  refine ⟨?_,?_,?_,?_⟩
  · convert hl using 1 <;> congr 1 <;> ring
  · convert hh using 1 <;> congr 1 <;> ring
  · linarith [(abs_le.mp hh).1]
  · linarith [(abs_le.mp hh).2,(abs_le.mp hl).1]

theorem indispensable_cross_link (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    let zj := actualState true e he G hG ω crossTime
    let zs := actualState false e he G hG ω crossTime
    currentTarget false epsilon zs < currentTarget true epsilon zj ∧
      normalizedTarget 1 ((epsilon:ℝ)/6)
        (deleteInput (currentInputs true epsilon zj) 0 (mindActivity zj 1) (mindRelation zj 0 1)) 0 <
        currentTarget false epsilon zs := by
  dsimp only
  let zj := actualState true e he G hG ω crossTime
  let zs := actualState false e he G hG ω crossTime
  have hp (joint) := receiver_targets_positive e he G hG ω hc crossTime joint
  have hshare (joint) : 0 < currentInputs joint epsilon (actualState joint e he G hG ω crossTime) 0/
      pool 1 (currentInputs joint epsilon (actualState joint e he G hG ω crossTime))-(epsilon:ℝ)/6 := by
    exact (lt_max_iff.mp (hp joint)).resolve_right (lt_irrefl 0)
  have hy := actual_held true e he G hG ω (hc true) crossTime 1 (Or.inl rfl)
  have hh := (cutoff_crossing e he G hG ω hc).2.2
  exact indispensable (by norm_num) (by norm_num [epsilon]) (currentInputs false epsilon zs)
    (currentInputs true epsilon zj) (fun i ↦ le_max_right _ _) (fun i ↦ le_max_right _ _) 0
    (by linarith) (hshare false) (hshare true) hh.1 hh.2

theorem paired_activity_error (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω)
    (t : HorizonTime (finiteHorizon:ℝ)) :
    |(mindActivity (actualState true e he G hG ω t) 0-mindActivity (actualState false e he G hG ω t) 0)-
      (-((epsilon:ℝ)*t)/101+199*(t:ℝ)^2/404000)| ≤ 2*errorCap := by
  have hd (joint) : |mindActivity (actualState joint e he G hG ω t) 0-
      mindActivity (approximate joint epsilon t) 0| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,
      ContinuousMap.coe_mk] using (norm_le_pi_norm _ (.inr (.inl 0))).trans (hc joint t)
  have hh := item_difference (epsilon:ℝ) (t:ℝ)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp (hd true)).1,(abs_le.mp (hd true)).2,
    (abs_le.mp (hd false)).1,(abs_le.mp (hd false)).2]

theorem activity_recovery (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : Close e he G hG ω) :
    mindActivity (actualState true e he G hG ω earlyTime) 0 <
      mindActivity (actualState false e he G hG ω earlyTime) 0 ∧
    mindActivity (actualState false e he G hG ω lateTime) 0 <
      mindActivity (actualState true e he G hG ω lateTime) 0 ∧
    |(mindActivity (actualState true e he G hG ω lateTime) 0-
      mindActivity (actualState false e he G hG ω lateTime) 0)-198*(epsilon:ℝ)^2/505| ≤ 2*errorCap := by
  have hearly := paired_activity_error e he G hG ω hc earlyTime
  have hlate := paired_activity_error e he G hG ω hc lateTime
  have heq : (earlyTime:ℝ) = (epsilon:ℝ) := rfl
  have hlq : (lateTime:ℝ) = 40*(epsilon:ℝ) := rfl
  rw [heq] at hearly
  rw [hlq] at hlate
  have hid : -((epsilon:ℝ)*(40*(epsilon:ℝ)))/101+199*(40*(epsilon:ℝ))^2/404000 =
      198*(epsilon:ℝ)^2/505 := by ring
  rw [hid] at hlate
  have hem : -((epsilon:ℝ)*(epsilon:ℝ))/101+199*(epsilon:ℝ)^2/404000+2*errorCap < 0 := by
    norm_num [errorCap,epsilon]
  have hlm : 2*errorCap < 198*(epsilon:ℝ)^2/505 := by norm_num [errorCap,epsilon]
  rw [heq,hlq]
  exact ⟨by linarith [(abs_le.mp hearly).2],by linarith [(abs_le.mp hlate).1],hlate⟩

end
end MindFormal.CoholdingCH1
