import MindFormal.Chapters.Ch20.OmissionTests.L84.ContinuedReference
import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppingBounds

set_option linter.style.header false

/-! Full moving III control for the particular omission mind. Its
presence derivative is charged at the original trace rate. A single
positive noise choice pays the finite growth bound; no actual value
coordinate or full III residual is replaced by zero. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem omission_value_rate_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (u q : Fin 6 → ℝ) (hu5 : u 5 = 0) (i : Fin 6) :
    |assembledDrift (exposureInstance hν hlam noise).drift u q s
      (.inr (.inr (.inl (i,0,()))))| ≤
      (24*(lam:ℝ)+24) * ‖fun j : Fin 6 ↦ mindValue s j 0 ()‖ := by
  let V := fun j : Fin 6 ↦ mindValue s j 0 ()
  have hLam : 0 ≤ (lam:ℝ) := by exact_mod_cast hlam.le
  have hphys : PhysicalMindState s := ⟨fun j ↦ (hx j).1,fun j l ↦ (hr j).1⟩
  have hc (j : Fin 6) :
      |(lam:ℝ)*(mindActivity s j-mindTrace s j ())-mindTrace s j ()| ≤
        2*(lam:ℝ)+2 := by
    rw [abs_le]
    constructor <;> nlinarith [(hx j).1,(hx j).2,(hr j).1,(hr j).2]
  have hres : assembledResidual (exposureInstance hν hlam noise).drift u s () 0 =
      ∑ j, ((lam:ℝ)*(mindActivity s j-mindTrace s j ())-mindTrace s j ()) * V j := by
    unfold assembledResidual
    rw [omission_reward hν hlam noise u hu5 0,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [omission_presence_rate hν hlam noise s hphys j,omission_presence]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift,V]
  have hR : |assembledResidual (exposureInstance hν hlam noise).drift u s () 0| ≤
      (12*(lam:ℝ)+12) * ‖V‖ := by
    rw [hres]
    calc
      _ ≤ ∑ j, |((lam:ℝ)*(mindActivity s j-mindTrace s j ())-mindTrace s j ()) * V j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 6, (2*(lam:ℝ)+2)*‖V‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hc j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V j)
          (abs_nonneg _) (by positivity : 0 ≤ 2*(lam:ℝ)+2)
      _ = _ := by norm_num; ring
  have hη : (exposureInstance hν hlam noise).drift.η 0 = 1 := by
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,omission_presence,
    omission_response,hη,mul_one,abs_mul,abs_of_nonneg (hr i).1]
  have hm := mul_le_mul (hr i).2 hR (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  dsimp only [V] at hm
  nlinarith

def omissionValues (G : PhysicalGlobalData 6 1 Unit Unit) (t : ℝ) : Fin 6 → ℝ :=
  fun i ↦ mindValue (G.state t) i 0 ()

theorem omission_values_continuous (G : PhysicalGlobalData 6 1 Unit Unit) :
    Continuous (omissionValues G) := by
  have hc := G.state.continuous
  unfold omissionValues mindValue
  fun_prop

/-- Actual full III, from the original signed-coordinate increment
equation, obeys a finite Grönwall bound with its own innovation allowance. -/
theorem omission_values_bound (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {H b : ℝ} (hb : 0 ≤ b)
    (hphys : ∀ t ∈ Icc 0 H,
      (∀ i, 0 ≤ G.x t i ∧ G.x t i ≤ 2) ∧
      (∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 2))
    (hu5 : ∀ t ∈ Icc 0 H, G.input t 5 = 0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i,
      |G.driver t.toNNReal (.inr (.inr (.inl (i, 0, ()))))| ≤ b) :
    ∀ t ∈ Icc 0 H, ‖omissionValues G t‖ ≤ b*Real.exp ((24*(lam:ℝ)+24)*t) := by
  let V := omissionValues G
  let C : ℝ := 24*(lam:ℝ)+24
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVc : Continuous V := omission_values_continuous G
  have hineq (t : ℝ) (ht : t ∈ Icc 0 H) : ‖V t‖ ≤ b+C*(∫ u in (0:ℝ)..t, ‖V u‖) := by
    have hI0 : 0 ≤ ∫ u in (0:ℝ)..t, ‖V u‖ :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b+C*(∫ u in (0:ℝ)..t, ‖V u‖))).mpr
    intro i
    have he := physicalGlobal_increment G (.inr (.inr (.inl (i,0,())))) rfl le_rfl ht.1
    have hz : mindValue (G.state 0) i 0 () = 0 := by rw [hstart]; rfl
    change V t i-mindValue (G.state 0) i 0 () = _ at he
    rw [hz,sub_zero,Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at he
    have hI : |∫ u in (0:ℝ)..t,
        assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
          (.inr (.inr (.inl (i,0,()))))| ≤ C*(∫ u in (0:ℝ)..t, ‖V u‖) := by
      have hInt := intervalIntegral.norm_integral_le_of_norm_le
        (μ := volume)
        (f := fun u ↦ assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
          (.inr (.inr (.inl (i,0,()))))) ht.1
        (Filter.Eventually.of_forall (fun u hu ↦ by
          have huH : u ∈ Icc 0 H := ⟨hu.1.le,hu.2.trans ht.2⟩
          rw [Real.norm_eq_abs,hdata]
          exact omission_value_rate_bound hν hlam noise _ (hphys u huH).1
            (hphys u huH).2 _ _ (hu5 u huH) i))
        ((hVc.norm.const_mul C).intervalIntegrable 0 t)
      simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul] using hInt
    rw [Real.norm_eq_abs,he]
    have hn := hnoise t ht i
    linarith [abs_add_le (∫ u in (0:ℝ)..t,
      assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
        (.inr (.inr (.inl (i,0,())))))
      (G.driver t.toNNReal (.inr (.inr (.inl (i,0,())))))]
  exact pathwise_integral_gronwall hb hC (fun t ↦ ‖V t‖) hVc.norm
    (fun _ _ ↦ norm_nonneg _) hineq

theorem paired_noise_value_allowance :
    20 * pairedNoise hν hlam*Real.exp (1000*(lam:ℝ)) ≤ 1/500 := by
  have hn : pairedNoise hν hlam ≤ 1/(10000*Real.exp (1000*(lam:ℝ))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by norm_num : (0:ℝ) ≤ 20)) (Real.exp_pos (1000*(lam:ℝ))).le
  have he : 20*(1/(10000*Real.exp (1000*(lam:ℝ))))*Real.exp (1000*(lam:ℝ)) = 1/500 := by
    field_simp
    ring
  rwa [he] at hm

/-- The positive common noise pays the complete III evolution through
the finite horizon five, uniformly in either admitted paired input. -/
theorem paired_values_small (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam (pairedNoise hν hlam)).drift)
    (hstart : G.state 0 = omissionStart) {H : ℝ} (hH5 : H ≤ 5)
    (hLam1 : (1 : ℝ) ≤ (lam : ℝ))
    (hu5 : ∀ t ∈ Icc 0 H, G.input t 5 = 0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ j,
      |G.driver t.toNNReal j| ≤ 20 * pairedNoise hν hlam) :
    ∀ t ∈ Icc 0 H, ∀ i : Fin 6, |mindValue (G.state t) i 0 ()| ≤ 1/500 := by
  have hb : 0 ≤ 20 * pairedNoise hν hlam := by positivity [paired_noise_positive hν hlam]
  have hbs := paired_noise_small hν hlam
  have hphys := omission_activity_trace_box hν hlam (pairedNoise hν hlam) G hdata hstart
    (fun t ht i ↦ (hnoise t ht _).trans (hbs.trans (by norm_num)))
  have hv := omission_values_bound hν hlam (pairedNoise hν hlam) G hdata hstart hb hphys
    hu5 (fun t ht i ↦ hnoise t ht _)
  intro t ht i
  have hC : 0 ≤ 24*(lam : ℝ)+24 := by positivity
  have hE : (24*(lam : ℝ)+24)*t ≤ 1000*(lam : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (ht.2.trans hH5) hC
    nlinarith
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hb
  exact (show |mindValue (G.state t) i 0 ()| ≤ ‖omissionValues G t‖ from
    by simpa only [Real.norm_eq_abs,omissionValues] using
      norm_le_pi_norm (omissionValues G t) i).trans
      ((hv t ht).trans (hm.trans (paired_noise_value_allowance hν hlam)))

end
end MindFormal.OmissionTests.L84
