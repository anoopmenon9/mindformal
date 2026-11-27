import MindFormal.Example.CompanionExchange.Primitives
import MindFormal.Example.A617Market.Acquired.ComparisonReference
import MindFormal.Example.A617Market.Prepared.ValueCoefficients
import MindFormal.Example.A617Market.Prepared.Box

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ReceiptTiming A617Market.Prepared
attribute [local instance] Classical.decEq Classical.propDecidable

def referenceValues (K t : ℝ) (d : Fin 2) : ℝ :=
  if d=0 then (5/2)*K+(2-(5/2)*K)*Real.exp (-(4/25)*t)
  else (1/40)*(1-Real.exp (-(8/25)*t))

def reference (K t : ℝ) : MindState Content 2 Unit Unit :=
  ReceiptTiming.heldState (referenceValues K) t

theorem referenceValues_continuous (K : ℝ) : Continuous (referenceValues K) := by
  apply continuous_pi
  intro d
  unfold referenceValues
  split_ifs <;> fun_prop

theorem reference_continuous (K : ℝ) : Continuous (reference K) :=
  heldState_continuous _ (referenceValues_continuous K)

theorem reference_zero (K : ℝ) : reference K 0=entering.val := by
  ext c
  rcases c with ij | (i | (⟨i,d,s⟩ | il)) <;>
    simp only [reference,entering,ReceiptTiming.heldState,referenceState,
      Sum.elim_inl,Sum.elim_inr]
  fin_cases i <;> fin_cases d <;> simp [referenceValues,enteringValue,a,b]

theorem reference_coordinate_values (K t : ℝ) (i : Content) (d : Fin 2) :
    mindValue (reference K t) i d ()=
      if i=a then referenceValues K t d else if i=b ∧ d=0 then 1 else 0 := rfl

theorem reference_presence (K t : ℝ) (i : Content) :
    mindActivity (reference K t) i=referencePresence i ∧
      mindTrace (reference K t) i ()=referencePresence i := ⟨rfl,rfl⟩

theorem reference_relations (K t : ℝ) (i j : Content) :
    mindRelation (reference K t) i j=0 := rfl

theorem reference_values_bound {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 4/5)
    {t : ℝ} (ht : 0 ≤ t) (i : Content) (d : Fin 2) :
    |mindValue (reference K t) i d ()| ≤ 2 := by
  have hp : 0 ≤ Real.exp (-(4/25:ℝ)*t) := (Real.exp_pos _).le
  have hp1 : Real.exp (-(4/25:ℝ)*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hn : 0 ≤ Real.exp (-(8/25:ℝ)*t) := (Real.exp_pos _).le
  have hn1 : Real.exp (-(8/25:ℝ)*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [reference_coordinate_values]
  split_ifs
  · unfold referenceValues
    split_ifs
    · have hmul := mul_nonneg (by linarith : 0 ≤ (5/2:ℝ)*K) (sub_nonneg.mpr hp1)
      have hmul' := mul_le_mul_of_nonneg_right (show (5/2:ℝ)*K ≤ 2 by linarith)
        (sub_nonneg.mpr hp1)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · norm_num
  · norm_num

theorem reference_value_derivative (K t : ℝ) (i : Content) (d : Fin 2) :
    HasDerivAt (fun s ↦ mindValue (reference K s) i d ())
      (rate d*referencePresence i*(A617Market.Acquired.comparisonDelivery K t d-
        (2/5)*mindValue (reference K t) a d ())) t := by
  have hp := ((hasDerivAt_id t).const_mul (-(4/25:ℝ))).exp
  have hn := ((hasDerivAt_id t).const_mul (-(8/25:ℝ))).exp
  by_cases hi : i=a
  · subst i
    fin_cases d
    · convert ((hp.const_mul (2-(5/2)*K)).const_add ((5/2)*K)) using 1 <;>
        norm_num [reference,ReceiptTiming.heldState,mindValue,referenceState,
          referenceValues,rate,A617Market.Acquired.comparisonDelivery,referencePresence]
      all_goals ring
    · convert ((hn.const_sub 1).const_mul (1/40:ℝ)) using 1 <;>
        norm_num [reference,ReceiptTiming.heldState,mindValue,referenceState,
          referenceValues,rate,A617Market.Acquired.comparisonDelivery,referencePresence]
      all_goals ring
  · have hfun : (fun s ↦ mindValue (reference K s) i d ())=
        (fun _ : ℝ ↦ if i=b ∧ d=0 then (1:ℝ) else 0) := by
      funext s
      simp only [reference_coordinate_values,hi,ite_false]
    rw [hfun]
    simpa only [referencePresence,hi,ite_false,mul_zero,zero_mul] using
      hasDerivAt_const t (if i=b ∧ d=0 then (1:ℝ) else 0)

theorem reference_value_equation (K : ℝ) (i : Content) (d : Fin 2) (t : ℝ) :
    mindValue (reference K t) i d ()=mindValue entering.val i d ()+
      ∫ s in (0:ℝ)..t,rate d*referencePresence i*(A617Market.Acquired.comparisonDelivery K s d-
        (2/5)*mindValue (reference K s) a d ()) := by
  have hc : Continuous (fun s ↦ mindValue (reference K s) a d ()) :=
    (continuous_apply (.inr (.inr (.inl (a,d,()))) : Coord)).comp (reference_continuous K)
  have hf : Continuous (fun s ↦ rate d*referencePresence i*
      (A617Market.Acquired.comparisonDelivery K s d-(2/5)*mindValue (reference K s) a d ())) :=
    (continuous_const.sub (hc.const_mul (2/5))).const_mul (rate d*referencePresence i)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ reference_value_derivative K s i d)
    (hf.intervalIntegrable 0 t)
  rw [reference_zero] at he
  linarith

end
end MindFormal.CompanionExchange
