import MindFormal.Run.A876HistoryRepair.ClockValues

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clock_scalar_unique (w z ξ : ℝ → ℝ) (hcw : Continuous w) (hcz : Continuous z)
    {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ t ∈ Icc (0:ℝ) T, w t = (∫ s in (0:ℝ)..t, -2*w s) + ξ t)
    (hz : ∀ t ∈ Icc (0:ℝ) T, z t = (∫ s in (0:ℝ)..t, -2*z s) + ξ t) :
    w T = z T := by
  let e := fun t ↦ w t - z t
  have hec : Continuous e := hcw.sub hcz
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      e s = 0 + (∫ u in (0:ℝ)..s, (0 - 2*e u)) + 0 := by
    dsimp only [e]
    rw [hw s hs,hz s hs,zero_add,add_zero]
    have hiw : IntervalIntegrable (fun u ↦ -2*w u) volume 0 s :=
      (continuous_const.mul hcw).intervalIntegrable _ _
    have hiz : IntervalIntegrable (fun u ↦ -2*z u) volume 0 s :=
      (continuous_const.mul hcz).intervalIntegrable _ _
    rw [show ((∫ u in (0:ℝ)..s,-2*w u)+ξ s) -
      ((∫ u in (0:ℝ)..s,-2*z u)+ξ s) =
      (∫ u in (0:ℝ)..s,-2*w u)-(∫ u in (0:ℝ)..s,-2*z u) by ring,
      ← intervalIntegral.integral_sub hiw hiz]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    ring
  have hv := linear_variation (W0 := 0) hT e (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
    intervalIntegrable_const intervalIntegrable_const hec continuous_const he
  simp only [mul_zero,intervalIntegral.integral_zero,zero_add,sub_zero] at hv
  dsimp only [e] at hv
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second value kind follows one scalar additive equation in both
world branches, on the original shared Brownian row. -/
theorem clock_native_second_kind (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) 5, ∀ i : Fin 2,
      mindValue ((clockRun G hG bit hm ω).state t) i 1 () =
        (∫ s in (0:ℝ)..t, -2 * mindValue ((clockRun G hG bit hm ω).state s) 0 1 ()) +
          G.brownian 2 t.toNNReal ω := by
  filter_upwards [clock_run_fields G hG bit hm] with ω hω
  let R := clockRun G hG bit hm ω
  have hbase : ∀ t ∈ Icc (0:ℝ) 5, ∀ i : Fin 2,
      mindValue (R.state t) i 1 () =
        (∫ s in (0:ℝ)..t, -(mindValue (R.state s) 0 1 () + mindValue (R.state s) 1 1 ())) +
          G.brownian 2 t.toNNReal ω := by
    intro t ht i
    let j : ClockCoord := .inr (.inr (.inl (i,1,())))
    have he := physicalGlobal_coordinate_equation R t ht.1 j
    have hz : R.state 0 j = 0 := by rw [clock_run_start]; simp [j,clockStartValue]
    have hi : (∫ s in (0:ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j) =
        ∫ s in (0:ℝ)..t, -(mindValue (R.state s) 0 1 () + mindValue (R.state s) 1 1 ()) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hp := clock_trace_plateau R rfl rfl s ⟨hs.1,hs.2.trans ht.2⟩
      change assembledDrift clockMind.drift (R.input s) (R.pulse s) (R.state s)
        (.inr (.inr (.inl (i,1,())))) = _
      rw [clock_value_drift _ _ _ hp]
      norm_num
    rw [hz,hi,hω.1,clock_driver_coordinates] at he
    simpa only [j,mindValue,zero_add,add_zero] using he
  have hoff (t : ℝ) (ht : t ∈ Icc (0:ℝ) 5) :
      mindValue (R.state t) 1 1 () = mindValue (R.state t) 0 1 () :=
    (hbase t ht 1).trans (hbase t ht 0).symm
  intro t ht i
  rw [hbase t ht i]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only
  rw [hoff s ⟨hs.1,hs.2.trans ht.2⟩]
  ring

theorem clock_second_kind_match (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (a b : Ω → Bool)
    (ha : Measurable[G.filtration 0] a) (hb : Measurable[G.filtration 0] b) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) 5, ∀ i : Fin 2,
      mindValue ((clockRun G hG a ha ω).state t) i 1 () =
        mindValue ((clockRun G hG b hb ω).state t) i 1 () := by
  filter_upwards [clock_native_second_kind G hG a ha,clock_native_second_kind G hG b hb]
    with ω hA hB t ht i
  have h0 : mindValue ((clockRun G hG a ha ω).state t) 0 1 () =
      mindValue ((clockRun G hG b hb ω).state t) 0 1 () := by
    apply clock_scalar_unique _ _ (fun s ↦ G.brownian 2 s.toNNReal ω)
      (by unfold mindValue; fun_prop) (by unfold mindValue; fun_prop) ht.1
    · intro s hs; exact hA s ⟨hs.1,hs.2.trans ht.2⟩ 0
    · intro s hs; exact hB s ⟨hs.1,hs.2.trans ht.2⟩ 0
  have hiA := (hA t ht i).trans (hA t ht 0).symm
  have hiB := (hB t ht i).trans (hB t ht 0).symm
  exact hiA.trans (h0.trans hiB.symm)

end
end MindFormal.A876HistoryRepair
