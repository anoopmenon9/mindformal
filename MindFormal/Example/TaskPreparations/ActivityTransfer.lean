import MindFormal.Example.TaskPreparations.Convolution
import MindFormal.Run.OwnCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.1.6's numerical activity comparison. The original reflected
physical run is used throughout; the temporary 10⁻⁴ tube is removed by continuity. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem activity_prefix {N : ℕ} (G : PhysicalGlobalData N 2 Unit Unit)
    (X T : ℝ → Fin N → ℝ) (hcX : Continuous X) (hcT : Continuous T)
    (hODE : ∀ i t, HasDerivAt (fun s ↦ X s i) (T t i - X t i) t)
    (hstart : mindActivity (G.state 0) = X 0) (hν : G.data.activity.ν = 1)
    {a : ℝ} (ha : a ≤ 10)
    (hξ : ∀ s ∈ Icc (0 : ℝ) a, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ tiny)
    (hcmp : ∀ s ∈ Icc (0 : ℝ) a, ∀ i,
      |G.target i s - T s i| ≤ 500000 * tiny + (7 / 2) * ‖mindActivity (G.state s) - X s‖) :
    ∀ t ∈ Icc (0 : ℝ) a,
      ‖mindActivity (G.state t) - X t‖ < 1 / 10 ^ 55 := by
  let g : ℝ → ℝ := fun s ↦ ‖mindActivity (G.state s) - X s‖
  have hx : Continuous (fun s ↦ mindActivity (G.state s)) :=
    continuous_pi fun i ↦ (continuous_apply _).comp G.state.continuous
  have hgc : Continuous g := (hx.sub hcX).norm
  have hgn (t : ℝ) : 0 ≤ g t := norm_nonneg _
  have hA : 0 ≤ (4 + 5000000 : ℝ) * tiny := mul_nonneg (by norm_num) tiny_pos.le
  have hineq : ∀ t ∈ Icc (0 : ℝ) a,
      g t ≤ (4 + 5000000) * tiny + (7 / 2) * ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    have hi0 : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hgn s
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hA (mul_nonneg (by norm_num) hi0))).mpr
    intro i
    have hTi : Continuous (fun s ↦ T s i) := (continuous_apply i).comp hcT
    have hc := expConv_sub_le (by norm_num : (0 : ℝ) < 1) ht.1
      (G.target_integrable i ht.1) (hTi.intervalIntegrable 0 t)
      (show |mindActivity (G.state 0) i - X 0 i| ≤ 0 by rw [hstart]; simp)
    have hr := reference_convolution (fun s ↦ X s i) (fun s ↦ T s i) hTi (hODE i) ht.1
    have hm : |G.targetConv i t - X t i| ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * |G.target i s - T s i| := by
      simpa [PhysicalGlobalData.targetConv, hν, ← hr] using hc
    have hi : (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * |G.target i s - T s i|) ≤
        500000 * tiny * t + (7 / 2) * ∫ s in (0 : ℝ)..t, g s := by
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, (500000 * tiny + (7 / 2) * g s) := by
          apply intervalIntegral.integral_mono_on ht.1
          · exact ((G.target_integrable i ht.1).sub
              (hTi.intervalIntegrable 0 t)).abs.continuousOn_mul (by fun_prop)
          · exact (continuous_const.add (hgc.const_mul _)).intervalIntegrable _ _
          · intro s hs
            have hexp : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
            exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans
              (hcmp s ⟨hs.1, hs.2.trans ht.2⟩ i)
        _ = _ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (hgc.intervalIntegrable _ _ |>.const_mul _), intervalIntegral.integral_const_mul]
          simp
          ring
    have hb := G.activity_near_targetConv i (fun s hs ↦ hξ s hs i) t ht
    have he := (abs_sub_le (mindActivity (G.state t) i) (G.targetConv i t) (X t i)).trans
      (add_le_add hb (hm.trans hi))
    change |mindActivity (G.state t) i - X t i| ≤ _
    have ht10 : t ≤ 10 := ht.2.trans ha
    have heps := tiny_pos
    dsimp only [g] at he ⊢
    nlinarith
  have hg := pathwise_integral_gronwall hA (by norm_num : (0 : ℝ) ≤ 7 / 2)
    g hgc (fun t _ ↦ hgn t) hineq
  intro t ht
  exact (hg t ht).trans_lt (transfer_budget (ht.2.trans ha))

theorem activity_transfer_until {N : ℕ} (G : PhysicalGlobalData N 2 Unit Unit)
    (X T : ℝ → Fin N → ℝ) (hcX : Continuous X) (hcT : Continuous T)
    (hODE : ∀ i t, HasDerivAt (fun s ↦ X s i) (T t i - X t i) t)
    (hstart : mindActivity (G.state 0) = X 0) (hν : G.data.activity.ν = 1)
    {H : ℝ≥0} (hH : (H : ℝ) ≤ 10)
    (hξ : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ tiny)
    (hcmp : ∀ s ∈ Icc (0 : ℝ) H, ‖mindActivity (G.state s) - X s‖ ≤ 1 / 10000 → ∀ i,
      |G.target i s - T s i| ≤ 500000 * tiny + (7 / 2) * ‖mindActivity (G.state s) - X s‖) :
    ∀ t ∈ Icc (0 : ℝ) H, ‖mindActivity (G.state t) - X t‖ < 1 / 10 ^ 55 := by
  have hc : Continuous (fun s ↦ ‖mindActivity (G.state s) - X s‖) := by
    apply Continuous.norm
    refine Continuous.sub ?_ hcX
    exact continuous_pi fun i ↦ (continuous_apply _).comp G.state.continuous
  have htube := continuous_prefix_barrier (T := H)
    (fun s (_ : Unit) ↦ ‖mindActivity (G.state s) - X s‖) (fun _ ↦ 1 / 10000)
    (fun _ ↦ hc.comp continuous_subtype_val)
    (fun _ ↦ by simp [hstart]) ?_
  · apply activity_prefix G X T hcX hcT hODE hstart hν hH hξ
    intro s hs
    apply hcmp s hs
    simpa only [Real.coe_toNNReal s hs.1] using
      (htube s.toNNReal (by simpa using Real.toNNReal_le_toNNReal hs.2) ()).le
  intro t ht hclosed s hs _
  have htr : (t : ℝ) ≤ H := by exact_mod_cast ht
  have hh := activity_prefix G X T hcX hcT hODE hstart hν (htr.trans hH)
    (fun r hr ↦ hξ r ⟨hr.1, hr.2.trans htr⟩) (fun r hr ↦
      hcmp r ⟨hr.1, hr.2.trans htr⟩ (by
        simpa only [Real.coe_toNNReal r hr.1] using
          hclosed r.toNNReal (by simpa using Real.toNNReal_le_toNNReal hr.2) ()))
  exact (hh s ⟨s.coe_nonneg, by exact_mod_cast hs⟩).trans (by norm_num)

theorem activity_transfer {N : ℕ} (G : PhysicalGlobalData N 2 Unit Unit)
    (X T : ℝ → Fin N → ℝ) (hcX : Continuous X) (hcT : Continuous T)
    (hODE : ∀ i t, HasDerivAt (fun s ↦ X s i) (T t i - X t i) t)
    (hstart : mindActivity (G.state 0) = X 0) (hν : G.data.activity.ν = 1)
    (hξ : ∀ s ∈ Icc (0 : ℝ) 10, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ tiny)
    (hcmp : ∀ s ∈ Icc (0 : ℝ) 10, ‖mindActivity (G.state s) - X s‖ ≤ 1 / 10000 → ∀ i,
      |G.target i s - T s i| ≤ 500000 * tiny + (7 / 2) * ‖mindActivity (G.state s) - X s‖) :
    ∀ t ∈ Icc (0 : ℝ) 10, ‖mindActivity (G.state t) - X t‖ < 1 / 10 ^ 55 :=
  activity_transfer_until G X T hcX hcT hODE hstart hν (H := 10) le_rfl hξ hcmp

end
end MindFormal.TaskPreparations
