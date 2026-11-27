import MindFormal.Tools.ScalarComparison
import MindFormal.Tools.ReflectedContraction
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- Two ordinary floor paths with equal innovation increments can be compared
against a nonnegative absolutely continuous gap. Only the lower path's increasing
regulator remains where the difference exceeds that gap. -/
theorem scalar_common_noise_barrier {H : ℝ} (hH : 0 ≤ H)
    (x y w v B : C(HorizonTime H, ℝ)) (f g b : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y v g)
    (hb : IntervalIntegrable b volume 0 H) (hB0 : ∀ t, 0 ≤ B t)
    (hBeq : ∀ t, B t = B ⟨0, le_rfl, hH⟩ + ∫ s in (0 : ℝ)..(t : ℝ), b s)
    (hdriver : ∀ t, w t - w ⟨0, le_rfl, hH⟩ = v t - v ⟨0, le_rfl, hH⟩)
    (hstart : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ ≤ B ⟨0, le_rfl, hH⟩)
    (horder : ∀ t, y t + B t ≤ x t → f t ≤ g t + b t) :
    ∀ t, x t - y t ≤ B t := by
  intro t
  have hu : ∃ k : C(HorizonTime H, ℝ), Monotone k ∧ ∀ s,
      (y + B) s = (y + B) ⟨0, le_rfl, hH⟩ +
        (∫ r in (0 : ℝ)..(s : ℝ), g r + b r) +
        (v s - v ⟨0, le_rfl, hH⟩) + k s := by
    obtain ⟨k,_,hm,_,he⟩ := hy.regulator
    refine ⟨k,hm,fun s ↦ ?_⟩
    have hsub : uIcc (0 : ℝ) (s : ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le s.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl s.property.2
    rw [intervalIntegral.integral_add (hy.integrable.mono_set hsub) (hb.mono_set hsub)]
    change y s + B s = y _ + B _ + _ + _ + _
    linarith [he s,hBeq s]
  have hh := scalar_dissipative_upper_comparison hH x (y+B) w v f (g+b) hx
    (hy.integrable.add hb) (fun s ↦ add_nonneg (hy.nonnegative s) (hB0 s)) hu
    t (δ := 0) le_rfl (by change x _ - (y _ + B _) ≤ 0; linarith)
    (by intro s _; rw [hdriver s]; simp)
    (fun s _ hs ↦ horder s hs)
  change x t - (y t + B t) ≤ 2 * 0 at hh
  linarith

/-- A continuous target gives the usual derivative of its exponential convolution. -/
theorem expConv_hasDerivAt_continuous {T : ℝ → ℝ} (hT : Continuous T)
    (ν x₀ t : ℝ) :
    HasDerivAt (expConv ν x₀ T) (ν * (T t - expConv ν x₀ T t)) t := by
  have hc : Continuous (fun s ↦ Real.exp (ν*s) * T s) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : HasDerivAt (fun s ↦ Real.exp (-ν*s)) (Real.exp (-ν*t)*(-ν)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ν)).exp
  have hd := he.mul ((hi.const_mul ν).const_add x₀)
  refine hd.congr_deriv ?_
  have hex : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  dsimp only [expConv]
  linear_combination (ν*T t)*hex

/-- PV20.1.9's sharp two-reflected comparison. Both paths retain their ordinary
floor regulators and the same innovation increments. A bound Δ+L‖x-y‖ on the
target difference gives rate ν(L−1); no Lipschitz factor for the floor map is paid.
The comparison envelope is absolutely continuous, even when the regulators are not. -/
theorem paired_reflected_comparison {I : Type*} [Fintype I]
    {H ν Δ L d₀ : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (hL : 0 ≤ L) (hd₀ : 0 ≤ d₀)
    (x y w v : I → C(HorizonTime H, ℝ)) (f g : I → ℝ → ℝ)
    (hx : ∀ i, ScalarDynamics hH (x i) (w i)
      (fun s ↦ ν * (f i s - (x i).IccExtend hH s)))
    (hy : ∀ i, ScalarDynamics hH (y i) (v i)
      (fun s ↦ ν * (g i s - (y i).IccExtend hH s)))
    (hdriver : ∀ i t, w i t - w i ⟨0, le_rfl, hH⟩ = v i t - v i ⟨0, le_rfl, hH⟩)
    (hstart : ‖fun i ↦ x i ⟨0, le_rfl, hH⟩ - y i ⟨0, le_rfl, hH⟩‖ ≤ d₀)
    (htarget : ∀ (t : HorizonTime H) i, |f i t - g i t| ≤ Δ + L * ‖fun j ↦ x j t - y j t‖) :
    ∀ t, ‖fun i ↦ x i t - y i t‖ ≤ gronwallBound d₀ (ν*(L-1)) (ν*Δ) t := by
  let d : ℝ → ℝ := fun s ↦ ‖fun i ↦ (x i).IccExtend hH s - (y i).IccExtend hH s‖
  have hdc : Continuous d := by unfold d; fun_prop
  let U : ℝ → ℝ := fun s ↦ Δ + L*d s
  have hUc : Continuous U := by unfold U; fun_prop
  let B := expConv ν d₀ U
  have hBd (s : ℝ) : HasDerivAt B (ν*(U s-B s)) s :=
    expConv_hasDerivAt_continuous hUc ν d₀ s
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun s ↦ (hBd s).continuousAt
  have hBnn (t : HorizonTime H) : 0 ≤ B t := by
    change 0 ≤ Real.exp (-ν*t)*(d₀+ν*∫ s in (0 : ℝ)..(t : ℝ), Real.exp (ν*s)*U s)
    apply mul_nonneg (Real.exp_pos _).le
    apply add_nonneg hd₀
    apply mul_nonneg hν.le
    exact intervalIntegral.integral_nonneg t.property.1 fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (add_nonneg hΔ (mul_nonneg hL (norm_nonneg _)))
  let BC : C(HorizonTime H,ℝ) := ⟨fun t ↦ B t, hBc.comp continuous_subtype_val⟩
  have hbi : IntervalIntegrable (fun s ↦ ν*(U s-B s)) volume 0 H :=
    (hUc.sub hBc).const_mul ν |>.intervalIntegrable 0 H
  have hBeq (t : HorizonTime H) : BC t = BC ⟨0, le_rfl, hH⟩ +
      ∫ s in (0 : ℝ)..(t : ℝ), ν*(U s-B s) := by
    have he := (expConv_integral (ν := ν) (x₀ := d₀) hH
      (hUc.intervalIntegrable 0 H)).2 0 t le_rfl t.property.1 t.property.2
    change B t - B 0 = _ at he
    change B t = B 0 + _
    linarith
  have he (t : HorizonTime H) : d t = ‖fun i ↦ x i t-y i t‖ := by
    change ‖fun i ↦ Set.IccExtend hH (x i) t - Set.IccExtend hH (y i) t‖ = _
    simp only [Set.IccExtend_val]
  have hcoord (t : HorizonTime H) (i : I) : |x i t-y i t| ≤ B t := by
    have hs : |x i ⟨0, le_rfl, hH⟩-y i ⟨0, le_rfl, hH⟩| ≤ d₀ :=
      le_trans (by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (fun j ↦ x j ⟨0, le_rfl, hH⟩-y j ⟨0, le_rfl, hH⟩) i) hstart
    have hbzero : BC ⟨0, le_rfl, hH⟩ = d₀ := expConv_zero ν d₀ U
    have hup := scalar_common_noise_barrier hH (x i) (y i) (w i) (v i) BC _ _ _
      (hx i) (hy i) hbi hBnn hBeq (hdriver i)
      (by rw [hbzero]; exact (abs_le.mp hs).2) (by
        intro s hxs
        change ν * (_ - Set.IccExtend hH _ s) ≤
          ν * (_ - Set.IccExtend hH _ s) + ν * (U s-B s)
        simp only [Set.IccExtend_val]
        have hr := (abs_le.mp (htarget s i)).2
        rw [← he s] at hr
        change y i s + B s ≤ x i s at hxs
        change ν * (f i s-x i s) ≤ ν * (g i s-y i s) + ν*(Δ+L*d s-B s)
        calc
          _ ≤ ν*((g i s-y i s)+(Δ+L*d s-B s)) :=
            mul_le_mul_of_nonneg_left (by linarith) hν.le
          _ = _ := by ring) t
    have hlo := scalar_common_noise_barrier hH (y i) (x i) (v i) (w i) BC _ _ _
      (hy i) (hx i) hbi hBnn hBeq (fun s ↦ (hdriver i s).symm)
      (by rw [hbzero]; linarith [(abs_le.mp hs).1]) (by
        intro s hxs
        change ν * (_ - Set.IccExtend hH _ s) ≤
          ν * (_ - Set.IccExtend hH _ s) + ν * (U s-B s)
        simp only [Set.IccExtend_val]
        have hr := (abs_le.mp (htarget s i)).1
        rw [← he s] at hr
        change x i s + B s ≤ y i s at hxs
        change ν * (g i s-y i s) ≤ ν * (f i s-x i s) + ν*(Δ+L*d s-B s)
        calc
          _ ≤ ν*((f i s-x i s)+(Δ+L*d s-B s)) :=
            mul_le_mul_of_nonneg_left (by linarith) hν.le
          _ = _ := by ring) t
    change x i t-y i t ≤ B t at hup
    change y i t-x i t ≤ B t at hlo
    exact abs_le.mpr ⟨by linarith, hup⟩
  have hdB (s : ℝ) (hs : s ∈ Icc 0 H) : d s ≤ B s := by
    rw [he ⟨s,hs⟩]
    exact (pi_norm_le_iff_of_nonneg (hBnn ⟨s,hs⟩)).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using hcoord ⟨s,hs⟩ i
  have hgr := ae_gronwall (φ := B) (m := fun _ ↦ 0)
    (δ := d₀) (μ := ν*(L-1)) (c := ν*Δ) hH
    (expConv_integral hH (hUc.intervalIntegrable 0 H)).1 intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (by rw [show B 0 = d₀ from expConv_zero ν d₀ U])
    (Eventually.of_forall fun s hs _ ↦ by
      rw [(hBd s).deriv]
      have hh := hdB s ⟨hs.1.le,hs.2.le⟩
      dsimp only [U]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hL) hν.le
      nlinarith)
  intro t
  have hh := hgr t t.property
  simp only [intervalIntegral.integral_zero,mul_zero,add_zero] at hh
  rw [← he t]
  exact (hdB t t.property).trans hh

/-- The probe response factor, including the zero growth-rate case L=1. -/
def probeFactor (ν L s : ℝ) : ℝ :=
  if L = 1 then ν*s else (Real.exp (ν*(L-1)*s)-1)/(L-1)

theorem probe_gronwall {ν : ℝ} (hν : 0 < ν) (d₀ L Δ s : ℝ) :
    gronwallBound d₀ (ν*(L-1)) (ν*Δ) s =
      d₀*Real.exp (ν*(L-1)*s)+Δ*probeFactor ν L s := by
  by_cases hL : L = 1
  · simp [hL,probeFactor,gronwallBound]
    ring
  · have hn : ν*(L-1) ≠ 0 := mul_ne_zero hν.ne' (sub_ne_zero.mpr hL)
    rw [gronwallBound_of_K_ne_0 hn]
    simp only [probeFactor,hL,ite_false]
    field_simp

theorem probeFactor_pos {ν L s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    0 < probeFactor ν L s := by
  unfold probeFactor
  split_ifs with hL
  · exact mul_pos hν hs
  · rcases lt_or_gt_of_ne hL with hlt | hgt
    · apply div_pos_of_neg_of_neg
      · exact sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hν (sub_neg.mpr hlt)) hs))
      · exact sub_neg.mpr hlt
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (mul_pos (mul_pos hν (sub_pos.mpr hgt)) hs))) (sub_pos.mpr hgt)

theorem probeFactor_nonneg {ν L s : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) :
    0 ≤ probeFactor ν L s := by
  rcases hs.eq_or_lt with he | hp
  · simp [← he,probeFactor]
  · exact (probeFactor_pos hν hp).le

end
end MindFormal
