import MindFormal.Run.CompanionNoisePilot.OneBounds
import MindFormal.Run.A595Carried.Trace
import MindFormal.Tools.A695GamesRoles.UniformFilter
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The trace of the native one-rate D4 equation is its actual activity's
stable convolution. This retains the moving trace, rather than prescribing it. -/
theorem native_unit_trace (G : PhysicalGlobalData 1 2 Unit Unit)
    (hrate : G.data.rate () = 1) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) 0 () = expConv 1 (mindTrace (G.state 0) 0 ())
      (fun s ↦ mindActivity (G.state s) 0) t := by
  rw [A595Carried.actual_trace_convolution G 0 () ht, hrate, expConv_eq]

theorem reference_trace_filter (t : ℝ) :
    expConv 1 (3 / 5) (fun s ↦ 3 / 5 * Real.exp (-s)) t =
      3 / 5 * (1 + t) * Real.exp (-t) := by
  unfold expConv
  simp only [one_mul]
  have hi : (∫ s in (0 : ℝ)..t, Real.exp s * (3 / 5 * Real.exp (-s))) = t * (3 / 5) := by
    have he : (fun s : ℝ ↦ Real.exp s * (3 / 5 * Real.exp (-s))) = fun _ ↦ 3 / 5 := by
      funext s
      rw [mul_left_comm, ← Real.exp_add]
      simp
    rw [he]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hi]
  simp only [neg_mul, one_mul]
  ring

/-- The sharp errors (15), derived after the native zero-target
bootstrap. The two deterministic curves are reference paths, not averages. -/
theorem one_zero_filter (G : PhysicalGlobalData 1 2 Unit Unit)
    (hν : G.data.activity.ν = 1) (hrate : G.data.rate () = 1)
    (hx0 : mindActivity (G.state 0) 0 = 3 / 5)
    (hr0 : mindTrace (G.state 0) 0 () = 3 / 5)
    (hξx : ∀ t ∈ Icc (0 : ℝ) 2, |G.driver t.toNNReal (.inr (.inl 0))| ≤ 1 / 1000)
    (hT : ∀ t ∈ Icc (0 : ℝ) 2, G.target 0 t = 0) :
    (∀ t ∈ Icc (0 : ℝ) 2,
      |mindActivity (G.state t) 0 - 3 / 5 * Real.exp (-t)| ≤ 1 / 500) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      |mindTrace (G.state t) 0 () - 3 / 5 * (1 + t) * Real.exp (-t)| ≤ 1 / 500) := by
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      |mindActivity (G.state t) 0 - 3 / 5 * Real.exp (-t)| ≤ 1 / 500 := by
    have h := G.activity_near_targetConv 0 hξx t ht
    have hc : G.targetConv 0 t = 3 / 5 * Real.exp (-t) := by
      unfold PhysicalGlobalData.targetConv expConv
      rw [hν, hx0]
      have hi : (∫ s in (0 : ℝ)..t, Real.exp (1 * s) * G.target 0 s) = 0 := by
        calc
          _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le ht.1] at hs
            change Real.exp (1 * s) * G.target 0 s = 0
            rw [hT s ⟨hs.1, hs.2.trans ht.2⟩, mul_zero]
          _ = 0 := by simp
      rw [hi]
      simp only [mul_zero, add_zero, neg_mul, one_mul]
      ring
    rw [hc] at h
    norm_num at h ⊢
    exact h
  refine ⟨hx, ?_⟩
  intro t ht
  rw [native_unit_trace G hrate ht.1, hr0, ← reference_trace_filter]
  have hb := A695GamesRoles.filter_uniform_error (nu := 1) (d := 0) (e := 1 / 500)
    (x := (3 / 5 : ℝ)) (xb := (3 / 5 : ℝ)) (by norm_num) ht.1 (by norm_num)
    (((continuous_apply _).comp G.state.continuous).intervalIntegrable 0 t)
    ((by fun_prop : Continuous (fun s : ℝ ↦ 3 / 5 * Real.exp (-s))).intervalIntegrable 0 t)
    (by simp) (fun s hs ↦ hx s ⟨hs.1, hs.2.trans ht.2⟩)
  simpa [Function.comp_def, mindActivity] using hb

end
end MindFormal.CompanionNoisePilot
