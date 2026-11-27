import MindFormal.Example.CashDirect.Retention
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def referenceDerivative (i : Content) (b : Fin 2) (t : ℝ) : ℝ :=
  if i=1 then -referenceRate b*referenceValue i b t else 0

theorem reference_deriv (i : Content) (b : Fin 2) (t : ℝ) :
    HasDerivAt (referenceValue i b) (referenceDerivative i b t) t := by
  change HasDerivAt (fun s ↦ referenceValue i b s) (referenceDerivative i b t) t
  by_cases hb : b=0
  · subst b
    by_cases hi : i=1
    · subst i
      have h := (((hasDerivAt_id t).neg).exp).const_mul (localRead (queryAmount 1))
      convert h using 1 <;>
        simp [referenceValue,referenceDerivative,referenceRate]
    · by_cases hi0 : i=0
      · subst i
        simpa [referenceValue,referenceDerivative] using (hasDerivAt_const t (1/5:ℝ))
      · simpa [referenceValue,referenceDerivative,hi,hi0] using (hasDerivAt_const t (0:ℝ))
  · simpa [referenceValue,referenceDerivative,hb] using (hasDerivAt_const t (0:ℝ))

theorem reference_continuous (i : Content) (b : Fin 2) : Continuous (referenceValue i b) :=
  continuous_iff_continuousAt.mpr fun t ↦ (reference_deriv i b t).continuousAt

theorem reference_derivative_continuous (i : Content) (b : Fin 2) :
    Continuous (referenceDerivative i b) := by
  unfold referenceDerivative
  split_ifs
  · exact (reference_continuous i b).const_mul _
  · exact continuous_const

theorem reference_integral (i : Content) (b : Fin 2) (t : ℝ) :
    (∫ s in (0:ℝ)..t, referenceDerivative i b s) = referenceValue i b t-referenceValue i b 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ reference_deriv i b s)
    ((reference_derivative_continuous i b).intervalIntegrable _ _)

theorem reference_zero (i : Content) (b : Fin 2) :
    referenceValue i b 0 = mindValue start.val i b () := by
  rw [start_arrays.2.2.2]
  by_cases hb : b=0 <;> by_cases hi : i=0 <;> by_cases hi1 : i=1 <;>
    simp [referenceValue,hb,hi,hi1]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem value_residual_bound (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) (b : Fin 2) :
    |assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t)
        (.inr (.inr (.inl (i,b,()))))-referenceDerivative i b t| ≤
      2*|mindValue ((R).state t) i b ()-referenceValue i b t|+20*small := by
  by_cases hi : i=1
  · subst i
    have hd := own_value_linear G hG changed ω hω ht b
    have hk : |referenceRate b| ≤ 2 := by fin_cases b <;> norm_num [referenceRate]
    unfold referenceDerivative
    simp only [↓reduceIte,neg_mul,sub_neg_eq_add]
    have heq : assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t)
        (.inr (.inr (.inl (1,b,()))))+referenceRate b*referenceValue 1 b t =
        (assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t)
          (.inr (.inr (.inl (1,b,()))))+referenceRate b*mindValue ((R).state t) 1 b ())+
        referenceRate b*(referenceValue 1 b t-mindValue ((R).state t) 1 b ()) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_sub_comm (referenceValue 1 b t)]
    exact (add_le_add hd (mul_le_mul_of_nonneg_right hk (abs_nonneg _))).trans_eq (by ring)
  · rw [referenceDerivative,ite_eq_right hi,sub_zero]
    exact (other_value_drift G hG changed ω hω ht i hi b).trans
      (by nlinarith [abs_nonneg (mindValue ((R).state t) i b ()-referenceValue i b t),
        show 0 ≤ small by norm_num [small]])

/-- One retained code on the carried physical path. Separate III rates are
kept; the trace error, all other values and original innovation are paid. -/
theorem value_retention (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) (b : Fin 2) :
    |mindValue ((R).state t) i b ()-referenceValue i b t| ≤ 1/1000000000000 := by
  let c : Coord := .inr (.inr (.inl (i,b,())))
  let z := fun s ↦ mindValue ((R).state s) i b ()
  let f := fun s ↦ assembledDrift (R).data ((R).input s) ((R).pulse s) ((R).state s) c-
    referenceDerivative i b s
  have hz : Continuous z := (continuous_apply c).comp (R).state.continuous
  have hc := scalar_comparison z (referenceValue i b) f
    (fun s ↦ (R).driver s.toNNReal c) (H := (horizon:ℝ)) (K := 2) (δ := 20*small)
    (b := allowance) (by norm_num) (by norm_num [small]) hz (reference_continuous i b)
    (by
      intro s hs
      exact (physicalGlobal_drift_coordinate_integrable R c le_rfl hs.1).sub
        ((reference_derivative_continuous i b).intervalIntegrable _ _))
    (by
      intro s hs
      have he := physicalGlobal_increment R c rfl (t0 := 0) le_rfl hs.1
      rw [Real.toNNReal_zero,(R).driver_zero] at he
      simp only [Pi.zero_apply,sub_zero] at he
      change z s-z 0 = _ at he
      dsimp only [f]
      rw [intervalIntegral.integral_sub
        (physicalGlobal_drift_coordinate_integrable R c le_rfl hs.1)
        ((reference_derivative_continuous i b).intervalIntegrable _ _),reference_integral]
      linarith)
    (fun s hs ↦ (hω.2 s hs).2 c |>.le)
    (fun s hs ↦ value_residual_bound G hG changed ω hω hs i b) t ht
  have h0 : z 0-referenceValue i b 0 = 0 := by
    dsimp only [z]
    rw [run_start,reference_zero,sub_self]
  rw [h0,abs_zero,zero_add] at hc
  have he : Real.exp (2*t) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num [horizon] at ht; linarith)).trans Real.exp_one_lt_three.le
  exact hc.trans ((mul_le_mul_of_nonneg_left he
    (by norm_num [allowance,small,horizon])).trans (by norm_num [allowance,small,horizon]))

end
end MindFormal.CashDirect
