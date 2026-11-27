import MindFormal.Run.A617Transaction.SourceWindow
import MindFormal.Tools.Corridor
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- A finite activity comparison after a physical preparation. The
entering error, earlier noise and the actual activity floor are retained. -/
theorem activity_window_prefix (G : PhysicalGlobalData N n V Λ)
    (X T : ℝ → Fin N → ℝ) (hcX : Continuous X) (hcT : Continuous T)
    (hX : ∀ i t,0 ≤ t → X t i=expConv 1 (X 0 i) (fun r ↦ T r i) t)
    {a H initial noise forcing L : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hi : 0 ≤ initial) (hn : 0 ≤ noise) (hf : 0 ≤ forcing) (hL : 0 ≤ L)
    (hν : G.data.activity.ν=1)
    (hstart : ∀ i,|mindActivity (G.state a) i-X 0 i| ≤ initial)
    (hnoise : ∀ t∈Icc (0:ℝ) (a+H),∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hcmp : ∀ t∈Ioc (0:ℝ) H,∀ i,
      |G.target i (a+t)-T t i| ≤ forcing+L*‖mindActivity (G.state (a+t))-X t‖) :
    ∀ t∈Icc (0:ℝ) H,‖mindActivity (G.state (a+t))-X t‖ ≤
      (initial+4*noise+forcing*H)*Real.exp (L*t) := by
  let g := fun t ↦ ‖mindActivity (G.state (a+t))-X t‖
  have hgc : Continuous g := by
    apply Continuous.norm
    apply Continuous.sub _ hcX
    exact continuous_pi fun i ↦ (continuous_apply _).comp
      (G.state.continuous.comp (by fun_prop : Continuous (fun t : ℝ ↦ a+t)))
  have hA : 0 ≤ initial+4*noise+forcing*H := by positivity
  have hineq : ∀ t∈Icc (0:ℝ) H,g t ≤ initial+4*noise+forcing*H+L*∫ r in (0:ℝ)..t,g r := by
    intro t ht
    have hInt (i : Fin N) : IntervalIntegrable (fun r ↦ G.target i (a+r)) volume 0 t := by
      have hh := (G.target_integrable i (add_nonneg ha ht.1)).mono_set
        (show uIcc a (a+t) ⊆ uIcc 0 (a+t) by
          rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg ha ht.1)]
          exact Icc_subset_Icc ha le_rfl)
      simpa only [sub_self,add_sub_cancel_left] using hh.comp_add_left a
    have hI0 : 0 ≤ ∫ r in (0:ℝ)..t,g r :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hA (mul_nonneg hL hI0))).mpr
    intro i
    have hTi := (continuous_apply i).comp hcT
    have hh := expConv_sub_le (by norm_num : (0:ℝ)<1) ht.1 (hInt i)
      (hTi.intervalIntegrable 0 t) (hstart i)
    have hc := A617Transaction.source_window_convolution G i ha ht.1 hn
      (fun r hr ↦ hnoise r ⟨hr.1,by linarith [hr.2,ht.2]⟩ i)
    rw [hν] at hc
    simp only [Function.comp_def] at hh
    rw [← hX i t ht.1] at hh
    have hb : (∫ r in (0:ℝ)..t,Real.exp (-(t-r))*|G.target i (a+r)-T r i|) ≤
        forcing*t+L*∫ r in (0:ℝ)..t,g r := by
      calc
        _ ≤ ∫ r in (0:ℝ)..t,(forcing+L*g r) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
            (((hInt i).sub (hTi.intervalIntegrable _ _)).abs.continuousOn_mul (by fun_prop))
            ((continuous_const.add (hgc.const_mul L)).intervalIntegrable _ _)
          intro r hr
          have he := Real.exp_le_one_iff.mpr (show -(t-r) ≤ 0 by linarith [hr.2])
          exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
            (hcmp r ⟨hr.1,hr.2.le.trans ht.2⟩ i)
        _ = _ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hgc.const_mul L).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
          simp
          ring
    norm_num only [neg_mul,one_mul] at hh
    have he := (abs_sub_le (mindActivity (G.state (a+t)) i)
      (expConv 1 (mindActivity (G.state a) i) (fun r ↦ G.target i (a+r)) t) (X t i)).trans
        (add_le_add hc hh)
    have hm := mul_le_mul_of_nonneg_left ht.2 hf
    change |mindActivity (G.state (a+t)) i-X t i| ≤ _
    dsimp only [g] at hb he ⊢
    linarith
  exact pathwise_integral_gronwall hA hL g hgc (fun _ _ ↦ norm_nonneg _) hineq

/-- A numerical open-tube budget closes the preceding comparison on the
actual path. The tube is a proof device and adds no physical boundary. -/
theorem activity_window_closed (G : PhysicalGlobalData N n V Λ)
    (X T : ℝ → Fin N → ℝ) (hcX : Continuous X) (hcT : Continuous T)
    (hX : ∀ i t,0 ≤ t → X t i=expConv 1 (X 0 i) (fun r ↦ T r i) t)
    {a initial noise forcing L clearance : ℝ} (H : ℝ≥0) (ha : 0 ≤ a)
    (hi : 0 ≤ initial) (hn : 0 ≤ noise) (hf : 0 ≤ forcing) (hL : 0 ≤ L)
    (hν : G.data.activity.ν=1) (hentry : initial ≤ clearance)
    (hstart : ∀ i,|mindActivity (G.state a) i-X 0 i| ≤ initial)
    (hnoise : ∀ t∈Icc (0:ℝ) (a+H),∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hcmp : ∀ t∈Ioc (0:ℝ) H,‖mindActivity (G.state (a+t))-X t‖ ≤ clearance → ∀ i,
      |G.target i (a+t)-T t i| ≤ forcing+L*‖mindActivity (G.state (a+t))-X t‖)
    (hclose : (initial+4*noise+forcing*H)*Real.exp (L*H) < clearance) :
    ∀ t∈Icc (0:ℝ) H,‖mindActivity (G.state (a+t))-X t‖ ≤
      (initial+4*noise+forcing*H)*Real.exp (L*t) := by
  have hc : Continuous (fun t : ℝ ↦ ‖mindActivity (G.state (a+t))-X t‖) := by
    apply Continuous.norm
    apply Continuous.sub _ hcX
    exact continuous_pi fun i ↦ (continuous_apply _).comp
      (G.state.continuous.comp (by fun_prop : Continuous (fun t : ℝ ↦ a+t)))
  have htube := continuous_prefix_barrier (T:=H)
    (fun t (_ : Unit) ↦ ‖mindActivity (G.state (a+t))-X t‖) (fun _ ↦ clearance)
    (fun _ ↦ hc.comp continuous_subtype_val)
    (fun _ ↦ by
      simp only [NNReal.coe_zero,add_zero]
      exact ((pi_norm_le_iff_of_nonneg hi).mpr (fun i ↦ by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using hstart i)).trans hentry) ?_
  · apply activity_window_prefix G X T hcX hcT hX ha H.coe_nonneg hi hn hf hL hν hstart hnoise
    intro t ht
    apply hcmp t ht
    simpa only [Real.coe_toNNReal t ht.1.le] using
      (htube t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) ()).le
  intro t ht hclosed s hs _
  have htH : (t:ℝ) ≤ H := by exact_mod_cast ht
  have hsH : (s:ℝ) ≤ H := by exact_mod_cast hs.trans ht
  have hsT : (s:ℝ) ≤ t := by exact_mod_cast hs
  have hb := activity_window_prefix G X T hcX hcT hX ha t.coe_nonneg hi hn hf hL hν hstart
    (fun r hr ↦ hnoise r ⟨hr.1,by linarith [hr.2]⟩) (fun r hr ↦
      hcmp r ⟨hr.1,hr.2.trans htH⟩ (by
        simpa only [Real.coe_toNNReal r hr.1.le] using
          hclosed r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) ())) s ⟨s.coe_nonneg,hsT⟩
  have hA : initial+4*noise+forcing*t ≤ initial+4*noise+forcing*H := by
    nlinarith [mul_le_mul_of_nonneg_left htH hf]
  have hE : Real.exp (L*s) ≤ Real.exp (L*H) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsH hL)
  have hA0 : 0 ≤ initial+4*noise+forcing*H := by positivity
  exact hb.trans_lt ((mul_le_mul hA hE (Real.exp_pos _).le hA0).trans_lt hclose)

end
end MindFormal.A640Arithmetic
