import MindFormal.Run.RestartedActivity
import MindFormal.Tools.RetellingSeparation.ConvolutionLead

set_option linter.style.header false
set_option linter.style.longLine false

/-! The upper activity comparison restarted at any cut, in convolution form: the actual
reflected activity stays within twice the driver's increment of the exponential convolution of
its actual targets after the cut. Target bounds enter only through the integral, so they are
needed on the open window only; sums of activities compare with the convolution of the summed
targets. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem expConv_mono_Ioo {ν x₀ x₀' t : ℝ} {f g : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (hx : x₀ ≤ x₀')
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hle : ∀ w ∈ Ioo 0 t, f w ≤ g w) : expConv ν x₀ f t ≤ expConv ν x₀' g t := by
  rw [expConv_eq, expConv_eq]
  have hint : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * f w ≤
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * g w :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht (hf.continuousOn_mul (by fun_prop))
      (hg.continuousOn_mul (by fun_prop))
      fun w hw ↦ mul_le_mul_of_nonneg_left (hle w hw) (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-ν * t)).le
  have h2 := mul_le_mul_of_nonneg_left hint hν.le
  linarith

theorem expConv_level {ν : ℝ} (hν : 0 < ν) (x h t : ℝ) :
    expConv ν x (fun _ ↦ h) t = Real.exp (-ν * t) * x + (1 - Real.exp (-ν * t)) * h := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have he := expKernel_integral hν t
  rw [← mul_assoc, he]

theorem shifted_target_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) {c t : ℝ}
    (hc : 0 ≤ c) (hct : c ≤ t) :
    IntervalIntegrable (fun r ↦ G.target i (c + r)) volume 0 (t - c) := by
  have hf := G.target_integrable i (hc.trans hct)
  have hsub : IntervalIntegrable (G.target i) volume c (c + (t - c)) := hf.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (hc.trans hct)]
    exact Icc_subset_Icc hc (by linarith))
  simpa only [sub_self, add_sub_cancel_left] using hsub.comp_add_left c

/-- The restarted upper comparison in convolution form. -/
theorem restarted_upper (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {c t δ : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (hξ : ∀ r ∈ Icc c t, |G.driver r.toNNReal (.inr (.inl i)) - G.driver c.toNNReal (.inr (.inl i))| ≤ δ) :
    mindActivity (G.state t) i ≤
      expConv G.data.activity.ν (mindActivity (G.state c) i) (fun r ↦ G.target i (c + r)) (t - c) +
        2 * δ := by
  let H : ℝ≥0 := ⟨t, hc.trans hct⟩
  let D := G.toFinite H
  let cc : HorizonTime (H : ℝ) := ⟨c, hc, hct⟩
  let hcH : 0 ≤ (H : ℝ) - cc := sub_nonneg.mpr hct
  let ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  let xx := shiftPath cc x
  let ww := shiftPath cc w
  let x₀ := mindActivity (G.state c) i
  let f : ℝ → ℝ := fun r ↦ G.target i (c + r)
  have hf : IntervalIntegrable f volume 0 ((H : ℝ) - cc) := shifted_target_integrable G i hc hct
  obtain ⟨hmac, hmeq⟩ := expConv_integral (ν := ν) (x₀ := x₀) hcH hf
  have hmc : ContinuousOn (expConv ν x₀ f) (Icc 0 ((H : ℝ) - cc)) := by
    have := hmac.continuousOn
    rwa [uIcc_of_le hcH] at this
  let y : C(HorizonTime ((H : ℝ) - cc), ℝ) := ⟨(Icc 0 ((H : ℝ) - cc)).domRestrict (expConv ν x₀ f), hmc.domRestrict⟩
  let e : HorizonTime ((H : ℝ) - cc) := ⟨t - c, hcH, le_rfl⟩
  let o : HorizonTime ((H : ℝ) - cc) := ⟨0, le_rfl, hcH⟩
  have hzero : shiftTime cc o = cc := by apply Subtype.ext; exact add_zero _
  have hx (r : HorizonTime (H : ℝ)) : x r = mindActivity (G.state r) i := G.window_activity H i r
  have hw (r : HorizonTime (H : ℝ)) : w r = G.driver (r : ℝ).toNNReal (.inr (.inl i)) := G.window_driver H i r
  have hbase := G.activity_window_dynamics H cc i
  have hx0 : xx o = x₀ := by
    change x (shiftTime cc o) = _
    rw [hzero, hx]
  have hxe : xx e = mindActivity (G.state t) i := by
    change x (shiftTime cc e) = _
    rw [hx]
    congr 2
    change c + (t - c) = t
    ring
  have hy0 : y o = x₀ := expConv_zero _ _ _
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hξ c ⟨le_rfl, hct⟩)
  have hfnn (r : ℝ) : 0 ≤ f r := (G.target_bounds i _).1
  have hynn (τ : HorizonTime ((H : ℝ) - cc)) : 0 ≤ y τ := by
    change 0 ≤ expConv ν x₀ f τ
    unfold expConv
    apply mul_nonneg (Real.exp_pos _).le
    have h1 : 0 ≤ ∫ r in (0:ℝ)..(τ : ℝ), Real.exp (ν * r) * f r :=
      intervalIntegral.integral_nonneg τ.property.1 fun r _ ↦ mul_nonneg (Real.exp_pos _).le (hfnn r)
    have : 0 ≤ x₀ := (G.realPath c).property.1 i
    positivity
  have hg : IntervalIntegrable (fun r ↦ ν * (f r - expConv ν x₀ f r)) volume 0 ((H : ℝ) - cc) :=
    (hf.sub (hmc.intervalIntegrable_of_Icc hcH)).const_mul ν
  have hcmp := scalar_dissipative_upper_comparison hcH xx y ww (ContinuousMap.const _ 0)
    (fun r ↦ G.data.activity.ν * (G.target i (cc + r) - xx.IccExtend hcH r))
    (fun r ↦ ν * (f r - expConv ν x₀ f r)) hbase hg hynn
    ⟨ContinuousMap.const _ 0, fun _ _ _ ↦ le_rfl, fun τ ↦ by
      have hh := hmeq 0 τ le_rfl τ.property.1 τ.property.2
      change expConv ν x₀ f τ = expConv ν x₀ f 0 + _ + (0 - 0) + 0
      linarith⟩
    e hδ (by rw [hx0, hy0, sub_self]; exact hδ)
    (fun r _ ↦ by
      change |(w (shiftTime cc r) - w (shiftTime cc o)) - (0 - 0)| ≤ δ
      rw [hzero, hw, hw, sub_self, sub_zero]
      exact hξ (c + r) ⟨by linarith [r.property.1], by
        have hh : (r : ℝ) ≤ t - c := r.property.2
        linarith⟩)
    (fun r _ hyx ↦ by
      have hext : xx.IccExtend hcH r = xx r := Set.IccExtend_val hcH xx r
      change G.data.activity.ν * (G.target i (c + r) - xx.IccExtend hcH r) ≤
        ν * (G.target i (c + r) - expConv ν x₀ f r)
      rw [hext]
      change expConv ν x₀ f r ≤ xx r at hyx
      exact mul_le_mul_of_nonneg_left (by linarith) hν.le)
  rw [hxe] at hcmp
  change mindActivity (G.state t) i - expConv ν x₀ f (t - c) ≤ 2 * δ at hcmp
  linarith

/-- One activity after a cut, with a target cap on the open window. -/
theorem restarted_level (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {c t δ h : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (hξ : ∀ r ∈ Icc c t, |G.driver r.toNNReal (.inr (.inl i)) - G.driver c.toNNReal (.inr (.inl i))| ≤ δ)
    (hT : ∀ r ∈ Ioo c t, G.target i r ≤ h) :
    mindActivity (G.state t) i ≤ Real.exp (-G.data.activity.ν * (t - c)) * mindActivity (G.state c) i +
      (1 - Real.exp (-G.data.activity.ν * (t - c))) * h + 2 * δ := by
  have hν := G.data.activity.ν_pos
  have h1 := restarted_upper G i hc hct hξ
  have h2 := expConv_mono_Ioo (ν := G.data.activity.ν) (x₀ := mindActivity (G.state c) i)
    (x₀' := mindActivity (G.state c) i) (f := fun r ↦ G.target i (c + r)) (g := fun _ ↦ h) hν
    (by linarith) le_rfl (shifted_target_integrable G i hc hct) intervalIntegrable_const
    (fun r hr ↦ hT (c + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [expConv_level hν] at h2
  linarith

/-- Two activities after a cut, with a cap on their summed targets on the open window. -/
theorem restarted_pair (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {c t δ h : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (hξ : ∀ r ∈ Icc c t, ∀ k ∈ ({i, j} : Set (Fin N)),
      |G.driver r.toNNReal (.inr (.inl k)) - G.driver c.toNNReal (.inr (.inl k))| ≤ δ)
    (hT : ∀ r ∈ Ioo c t, G.target i r + G.target j r ≤ h) :
    mindActivity (G.state t) i + mindActivity (G.state t) j ≤
      Real.exp (-G.data.activity.ν * (t - c)) * (mindActivity (G.state c) i + mindActivity (G.state c) j) +
        (1 - Real.exp (-G.data.activity.ν * (t - c))) * h + 4 * δ := by
  have hν := G.data.activity.ν_pos
  have hi := restarted_upper G i hc hct (fun r hr ↦ hξ r hr i (by simp))
  have hj := restarted_upper G j hc hct (fun r hr ↦ hξ r hr j (by simp))
  have hfi := shifted_target_integrable G i hc hct
  have hfj := shifted_target_integrable G j hc hct
  rw [← sub_le_iff_le_add] at hi hj
  have hsum := RetellingSeparation.expConv_add_exact (ν := G.data.activity.ν) (x := mindActivity (G.state c) i)
    (y := mindActivity (G.state c) j) hfi hfj
  have hmono := expConv_mono_Ioo (ν := G.data.activity.ν)
    (x₀ := mindActivity (G.state c) i + mindActivity (G.state c) j)
    (x₀' := mindActivity (G.state c) i + mindActivity (G.state c) j)
    (f := fun r ↦ G.target i (c + r) + G.target j (c + r)) (g := fun _ ↦ h) hν
    (by linarith) le_rfl (hfi.add hfj) intervalIntegrable_const
    (fun r hr ↦ hT (c + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [hsum, expConv_level hν] at hmono
  linarith

end
end MindFormal.A705SupportPrograms
