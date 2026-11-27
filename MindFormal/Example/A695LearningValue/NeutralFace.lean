import MindFormal.Example.A695LearningValue.NeutralBox
import MindFormal.Tools.ReflectedExit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Both relation writers remain in the estimate. The negative diagonal
term is retained for the later invariant faces. -/
theorem signed_writer (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t e : ℝ} (ht : 0 ≤ t) (he : |e| ≤ 1)
    (hW : ∀ i j, |w eps winner a i j t| ≤ 2) (i j : Fin 2) :
    e*wd eps winner a i j t ≤
      2551/25000-(9999/10000)*x eps winner a i t*(e*w eps winner a i j t) := by
  have hc := presence_bounds eps winner a j t
  have hx := x_bounds eps winner a ha i ht
  have herr : e*actualError (R eps winner a) i t ≤ 205 := by
    calc
      _ ≤ |e*actualError (R eps winner a) i t| := le_abs_self _
      _ = |e| * |actualError (R eps winner a) i t| := abs_mul _ _
      _ ≤ 1*205 := mul_le_mul he (error_bound eps winner a ha ht hW i)
        (abs_nonneg _) (by norm_num)
      _ = 205 := by norm_num
  have hfirst := mul_le_mul_of_nonneg_left herr hc.1
  have hsecond : e*x eps winner a i t*cap (r eps winner a j t) ≤ 1/10 := by
    have he1 : e ≤ 1 := (le_abs_self e).trans he
    have hxp := mul_nonneg hx.1 hc.1
    have hh := mul_le_mul_of_nonneg_right he1 hxp
    have hxcap := mul_le_mul_of_nonneg_right hx.2 hc.1
    nlinarith
  dsimp [wd]
  nlinarith

theorem early_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i j : Fin 2) :
    |w eps winner a i j t| ≤ (2551/25000)*t := by
  have hs (e : ℝ) (he : |e| ≤ 1) :
      e*w eps winner a i j t ≤ (2551/25000)*t := by
    have hc : Continuous (fun s ↦ e*w eps winner a i j s) := by
      unfold w mindRelation
      exact continuous_const.mul (by
        simpa only [Function.comp_def] using
          (continuous_apply (.inl (i,j))).comp (R eps winner a).state.continuous)
    have hb := barrier_upper (b := 0) ht
      (fun s ↦ e*w eps winner a i j s) (fun s ↦ e*wd eps winner a i j s)
      (fun _ ↦ 2551/25000) (fun _ ↦ 0) hc.continuousOn
      ((wd_integrable eps winner a i j le_rfl ht).const_mul e)
      intervalIntegrable_const (by intros; norm_num) (by intros; norm_num)
      (by
        intro s hs
        have hh := congrArg (e* ·) (w_increment eps winner a i j hs.1 hs.2)
        rw [intervalIntegral.integral_const_mul]
        simpa only [sub_zero,add_zero,mul_sub] using hh)
      (by
        intro s hs hp
        have hh := signed_writer eps winner a ha hs.1 he
          (hW s ⟨hs.1,hs.2.trans htT⟩) i j
        have hx := (x_bounds eps winner a ha i hs.1).1
        have hprod := mul_nonneg hx hp.le
        nlinarith)
      (by rw [initial_w,mul_zero])
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      mul_zero,add_zero,mul_comm t] using hb
  rw [abs_le]
  constructor
  · have hh := hs (-1) (by norm_num)
    linarith
  · simpa only [one_mul] using hs 1 (by norm_num)

/-- The explicit exponential numerical margin used at time two. -/
theorem exp_neg_two_lt : Real.exp (-2) < (1/7 : ℝ) := by
  have he : 7 < Real.exp (2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg]
  simpa only [one_div] using
    one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 7) he

theorem mature_activity (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T t : ℝ} (ht : 2 ≤ t) (htT : t ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i : Fin 2) :
    3/50 < x eps winner a i t ∧ 1/25 < r eps winner a i t := by
  have h0 : 0 ≤ t := by linarith
  have hx := x_lower_on eps winner a ha h0 htT hW i
  have hr := r_lower_on eps winner a ha h0 htT hW i
  have he : Real.exp (-t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have hfun : AntitoneOn (fun s : ℝ ↦ (1+s)*Real.exp (-s)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by fun_prop)
      (f' := fun s ↦ -s*Real.exp (-s))
    · intro s _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_id s).const_add 1).mul (hasDerivAt_neg s).exp) using 1
      · ext z
        simp only [Pi.mul_apply,id_eq]
      · simp only [id_eq]
        ring
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hmon := hfun (show (2:ℝ) ∈ Ici 0 by norm_num) h0 ht
  norm_num only [show (1:ℝ)+2=3 by norm_num] at hmon
  constructor <;> nlinarith [exp_neg_two_lt]

end
end MindFormal.A695LearningValue.Neutral
