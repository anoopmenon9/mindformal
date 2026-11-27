import MindFormal.Example.ContractPresentation.Certificate
import MindFormal.Example.ContractPresentation.Targets
import MindFormal.Run.ReferenceConvolution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Actual moving-bank and reflected-activity estimates. The temporary path
premises in this module are discharged by the common own-noise event. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem reference_convolution (reverse expanded : Bool) (t : ℝ) (i : Fin 12) :
    expConv 1 (mindActivity (start reverse).val i)
      (fun _ ↦ referenceTarget reverse expanded i) t = referenceActivity reverse expanded t i := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  norm_num
  dsimp [referenceActivity]
  ring

variable {ε : ℝ} (hε : 0 < ε) (reverse expanded : Bool)
  (R : PhysicalGlobalData 12 2 Unit Unit)
  (hdata : R.data = (mind ε).drift) (hstart : R.state 0 = (start reverse).val)
  (hb : ∀ t ∈ Icc (0:ℝ) horizon,
    InCorridorBox (start reverse).val 1 1 (20*ε) (4/5) (R.state t))
  (hn : ∀ t ∈ Icc (0:ℝ) horizon, ∀ c, |R.driver t.toNNReal c| ≤ ε)
  (hu : ∀ t ∈ Icc (0:ℝ) horizon, R.input t = presentation reverse expanded none)

include hε

include hdata hstart hb hn hu in
/-- III continues throughout the test; neither value kind is frozen. -/
theorem values_refined (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 12) (b : Fin 2) :
    |mindValue (R.state t) i b ()-mindValue (start reverse).val i b ()| ≤ 147*ε := by
  have hc := R.coord_bound (.inr (.inr (.inl (i,b,())))) rfl ht.1
    (K := (97/2)*ε) (by
      intro s hs
      have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      obtain ⟨hx,hr,_,hv⟩ := box_coefficients ε reverse _ (hb s hsH)
      rw [hdata]
      have hp (c : Fin 2) : |R.input s (if c=0 then 10 else 11)| ≤ 1/4 := by
        rw [hu s hsH]
        cases reverse <;> fin_cases c <;> norm_num [presentation,favored,opposed]
      have hh := value_bound hε _ hx hr hv (R.input s) (R.pulse s) (1/4) hp i b
      linarith)
  rw [hstart] at hc
  change |mindValue (R.state t) i b ()-mindValue (start reverse).val i b ()| ≤ _ at hc
  have hh := hn t ht (.inr (.inr (.inl (i,b,()))))
  have ht3 : t < 3 := ht.2.trans_lt horizon_lt_three
  nlinarith

include hdata hb hu in
theorem actual_target_error (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 12) :
    |R.target i t-referenceTarget reverse expanded i| ≤ 6344*ε := by
  obtain ⟨hx,hr,hW,_⟩ := box_coefficients ε reverse _ (hb t ht)
  have he := target_error hε _ hx hr hW (R.input t) (R.pulse t)
    (R.input_nonneg t) (R.pulse_mem t) i
  change |normalizedTarget _ _ (assembledInputs _ _ _ _) _ - _| ≤ _
  rw [hdata]
  rw [show (mind ε).drift.activity.σ = (1/2:ℝ) by
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data],
    show (mind ε).drift.activity.g = (1/20:ℝ) by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]]
  simpa only [hu t ht,referenceTarget] using he

include hdata hstart hb hn hu in
/-- The source's 6348ε allowance includes the sharper existing 2ε reflection estimate. -/
theorem activity_error (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 12) :
    |mindActivity (R.state t) i-referenceActivity reverse expanded t i| ≤ 6348*ε := by
  have hc := R.activity_near_targetConv i (fun s hs ↦ hn s hs _) t ht
  have hν : R.data.activity.ν = 1 := by
    rw [hdata]; norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hi := (R.target_integrable i ht.1).sub
    (intervalIntegrable_const (c := referenceTarget reverse expanded i))
  have hbound := (expConv_bounds (ν := 1) (x₀ := 0) (M := 6344*ε)
    (by norm_num) ht.1 (by norm_num) hi.abs (fun _ _ ↦ abs_nonneg _)
    (fun s hs ↦ actual_target_error hε reverse expanded R hdata hb hu s
      ⟨hs.1,hs.2.trans ht.2⟩ i)).2
  rw [expConv_eq] at hbound
  norm_num [max_eq_right (by positivity : (0:ℝ)≤6344*ε)] at hbound
  have he := expConv_sub_le (ν := 1) (x₀ := mindActivity (R.state 0) i)
    (xb₀ := mindActivity (R.state 0) i) (T := R.target i)
    (Tb := fun _ ↦ referenceTarget reverse expanded i) (d₀ := 0)
    (by norm_num) ht.1 (R.target_integrable i ht.1) intervalIntegrable_const (by simp)
  norm_num at he
  have he' : |R.targetConv i t-referenceActivity reverse expanded t i| ≤ 6344*ε := by
    dsimp [PhysicalGlobalData.targetConv]
    rw [hν,hstart]
    rw [hstart,reference_convolution] at he
    exact he.trans hbound
  have hh := (abs_sub_le (mindActivity (R.state t) i) (R.targetConv i t)
    (referenceActivity reverse expanded t i)).trans (add_le_add hc he')
  linarith

include hdata hstart hb hn hu in
theorem score_error (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 12) :
    |(mindActivity (R.state t) i+mindValue (R.state t) i 0 ()-
      mindValue (R.state t) i 1 ())-referenceScore reverse expanded t i| ≤ 6642*ε := by
  have hx := activity_error hε reverse expanded R hdata hstart hb hn hu t ht i
  have hv0 := values_refined hε reverse expanded R hdata hstart hb hn hu t ht i 0
  have hv1 := values_refined hε reverse expanded R hdata hstart hb hn hu t ht i 1
  dsimp [referenceScore]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hv0).1,(abs_le.mp hv0).2,(abs_le.mp hv1).1,(abs_le.mp hv1).2]

include hdata hstart hb hn hu in
theorem terms_unaware (hsmall : ε ≤ 1/10000000) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 12) (hi : 2 ≤ i.val ∧ i.val < 10) :
    mindActivity (R.state t) i < (mind ε).reads.awarenessBar := by
  have hx := activity_error hε reverse expanded R hdata hstart hb hn hu t ht i
  have hr : referenceActivity reverse expanded t i = 0 := by
    rw [referenceActivity,reference_term reverse expanded i hi]
    have hi0 : i ≠ 0 := by intro hh; subst i; norm_num at hi
    have hi1 : i ≠ 1 := by intro hh; subst i; norm_num at hi
    simp [start,mindActivity,hi0,hi1]
  rw [hr] at hx
  change mindActivity (R.state t) i < ((1/20:ℚ):ℝ)
  norm_num at hx ⊢
  linarith [(abs_le.mp hx).2]

end
end MindFormal.ContractPresentation
