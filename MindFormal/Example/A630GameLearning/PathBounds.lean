import MindFormal.Example.A630GameLearning.NativeRows
import MindFormal.Tools.A630GameLearning.Coefficients
import MindFormal.Run.CountableContinuationRepair.SharpPath

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : SharpPath 4 2 Unit Unit) {epsilon z : ℝ}
    (he : epsilon ∈ Ioc (0:ℝ) (1/10000000))
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hd : G.data = nativeData epsilon) (hs : G.state 0 = start z)
    (hξ : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |G.driver t.toNNReal c| ≤ epsilon)

include he hz hd hs hξ in
theorem activity_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) :
    mindActivity (G.state t) i ≤ 1 := by
  have ha := G.activity_near_targetConv i (fun s hs ↦ hξ s hs _) t ht
  have hc := G.targetConv_le i ht.1
  rw [hd,(native_parameters epsilon).2.2.1,hs] at hc
  change G.targetConv i t ≤ max (Comparison.presence z i) (1-1/40) at hc
  have hp := presence_bounds hz i
  rw [max_eq_right (by linarith [hp.2])] at hc
  have haa := (abs_le.mp ha).2
  linarith [he.2]

include he hz hd hs hξ in
theorem trace_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) (l : Unit) :
    mindTrace (G.state t) i l ≤ 1 := by
  apply G.trace_le ht.1 (le_rfl : (1:ℝ) ≤ 1)
    (fun j _ ↦ ?_) (fun s hss j ↦ activity_unit G he hz hd hs hξ ⟨hss.1,hss.2.trans ht.2⟩ j) i l
  · rw [hs]
    change Comparison.presence z j ≤ 1
    linarith [(presence_bounds hz j).2]

def relationVector (t : ℝ) : Fin 4×Fin 4→ℝ :=
  fun ij ↦ mindRelation (G.state t) ij.1 ij.2

theorem relationVector_continuous : Continuous (relationVector G) := by
  apply continuous_pi
  intro ij
  change Continuous (fun t : ℝ ↦ G.state t (.inl (ij.1,ij.2)))
  exact (continuous_apply (Sum.inl (ij.1,ij.2) : Coord) : Continuous (fun p : State ↦
    p (.inl (ij.1,ij.2)))).comp G.state.continuous

include he hz hd hs hξ in
theorem relation_enclosure
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, G.input t i ≤ 13/40)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    |mindRelation (G.state t) i j| ≤ 4*epsilon := by
  have he0 := he.1.le
  let w : ℝ→ℝ := fun s ↦ ‖relationVector G s‖
  have hwc : Continuous w := (relationVector_continuous G).norm
  have hwriter (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))| ≤
        2*epsilon+8*epsilon*w s := by
    rw [hd,native_relation]
    apply relation_growth ⟨he.1.le,he.2⟩
      (native_gain_bounds he.1.le _ _) (norm_nonneg _)
    · intro k
      have hb := drive_bounds he.1.le (G.input_nonneg s k) (G.pulse_mem s k)
        (mindValue (G.state s) k)
      change |drive epsilon (G.input s k) (G.pulse s k) _| ≤ _
      rw [abs_of_nonneg ((G.input_nonneg s k).trans hb.1)]
      linarith [hu s hs' k,hb.2]
    · intro k
      rw [abs_of_nonneg ((G.physical s).1 k)]
      exact activity_unit G he hz hd hs hξ hs' k
    · intro k
      rw [abs_of_nonneg ((G.physical s).2 k ())]
      exact trace_unit G he hz hd hs hξ hs' k ()
    · intro k l
      exact (show |relationVector G s (k,l)| ≤ ‖relationVector G s‖ from
        by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (relationVector G s) (k,l))
  have hineq (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      w s ≤ 3*epsilon+8*epsilon*∫ v in (0:ℝ)..s, w v := by
    have hwi := hwc.intervalIntegrable (μ:=volume) 0 s
    have hwi0 : 0 ≤ ∫ v in (0:ℝ)..s, w v :=
      intervalIntegral.integral_nonneg hs'.1 fun v _ ↦ norm_nonneg _
    have hR : 0 ≤ 3*epsilon+8*epsilon*∫ v in (0:ℝ)..s, w v := by positivity
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    rintro ⟨i,j⟩
    rw [Real.norm_eq_abs]
    have hinc := G.increment (.inl (i,j)) rfl (le_rfl : (0:ℝ)≤0) hs'.1
    rw [hs] at hinc
    simp only [start,Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hinc
    change mindRelation (G.state s) i j = _ at hinc
    have hi := G.drift_integrable (.inl (i,j)) (le_rfl : (0:ℝ)≤0) hs'.1
    have him := intervalIntegral.integral_mono_on hs'.1 hi.abs
      ((intervalIntegrable_const.add (hwi.const_mul (8*epsilon))))
      (fun v hv ↦ hwriter v ⟨hv.1,hv.2.trans hs'.2⟩ i j)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hwi.const_mul (8*epsilon)),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at him
    have hia := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun v ↦
      assembledDrift G.data (G.input v) (G.pulse v) (G.state v) (.inl (i,j))) hs'.1
    change |mindRelation (G.state s) i j| ≤ _
    have hh := abs_add_le (∫ v in (0:ℝ)..s,
      assembledDrift G.data (G.input v) (G.pulse v) (G.state v) (.inl (i,j)))
      (G.driver s.toNNReal (.inl (i,j)))
    rw [hinc]
    have hn := hξ s hs' (.inl (i,j))
    simp only [sub_zero,smul_eq_mul] at him
    nlinarith [mul_le_mul_of_nonneg_left hs'.2 he.1.le]
  have hg := pathwise_integral_gronwall (by positivity : 0 ≤ 3*epsilon)
    (by positivity : 0 ≤ 8*epsilon) w hwc (fun _ _ ↦ norm_nonneg _) hineq t ht
  have hexp : Real.exp (8*epsilon*t) ≤ 10/9 := by
    calc
      _ ≤ Real.exp (1/10) := Real.exp_le_exp.mpr (by
        nlinarith [he.2,mul_le_mul_of_nonneg_left ht.2 he.1.le])
      _ ≤ _ := by
        have hh := Real.exp_bound_div_one_sub_of_interval (x:=(1/10:ℝ)) (by norm_num) (by norm_num)
        norm_num at hh ⊢
        exact hh
  have hp : |mindRelation (G.state t) i j| ≤ w t := by
    simpa only [relationVector,Real.norm_eq_abs] using norm_le_pi_norm (relationVector G t) (i,j)
  nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 3*epsilon)]

end
end MindFormal.A630GameLearning.Source
