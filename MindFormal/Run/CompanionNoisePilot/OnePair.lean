import MindFormal.Run.CompanionNoisePilot.OneSetup
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {G Q : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}

theorem OneSetup.no_floor_push (P : OneSetup G a m γ) (hξ : OneTube G) :
    ∀ t ∈ Icc (0 : ℝ) 2, G.realPush t 0 = 0 := by
  intro t ht
  have hr := physicalGlobal_reflection_field G 0
  have he := hr.2.2.2 0 t le_rfl ht.1
    (fun s hs ↦ (P.positive hξ s ⟨hs.1, hs.2.trans ht.2⟩).1)
  exact he.symm.trans hr.1

theorem OneSetup.activity_kernel (P : OneSetup G a m γ) (hξ : OneTube G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    mindActivity (G.state t) 0 = doseRetention (fun _ ↦ 1) t * (3 / 5) +
      (G.driver t.toNNReal (.inr (.inl 0)) -
        ∫ s in (0 : ℝ)..t,
          doseKernel (fun _ ↦ 1) t s * 1 * G.driver s.toNNReal (.inr (.inl 0))) := by
  let ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inl 0))
  have hξc : Continuous ξ := by unfold ξ; fun_prop
  have hxc : Continuous (fun s ↦ mindActivity (G.state s) 0) := by unfold mindActivity; fun_prop
  have hν : G.data.activity.ν = 1 := by rw [P.data]; rfl
  have he : ∀ s ∈ Icc 0 t, mindActivity (G.state s) 0 = (3 / 5) +
      (∫ u in (0 : ℝ)..s, (0 : ℝ) - 1 * mindActivity (G.state u) 0) + ξ s := by
    intro s hs
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
    have hi := G.activity_increment 0 le_rfl hs.1
    rw [P.activity, Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero,
      P.no_floor_push hξ s hs2, P.no_floor_push hξ 0 (by norm_num), sub_self, add_zero] at hi
    have hh : (∫ u in (0 : ℝ)..s, G.data.activity.ν *
        (G.target 0 u - mindActivity (G.state u) 0)) =
        ∫ u in (0 : ℝ)..s, (0 : ℝ) - 1 * mindActivity (G.state u) 0 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      change G.data.activity.ν * (G.target 0 u - mindActivity (G.state u) 0) = _
      rw [hν, P.zero_target hξ u ⟨hu.1, hu.2.trans hs2.2⟩]
      ring
    rw [hh] at hi
    dsimp only [ξ]
    linarith
  have hf := linear_variation_kernel ht.1 (fun s ↦ mindActivity (G.state s) 0) ξ
    (fun _ ↦ 1) (fun _ ↦ 0) intervalIntegrable_const intervalIntegrable_const hxc hξc he
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero, ξ] using hf

/-- Synchronous original activity innovations force exact activity and
D4 equality, even though the two native records and value starts differ. -/
theorem one_native_pair_equal (P : OneSetup G a m γ) (R : OneSetup Q a m γ)
    (hG : OneTube G) (hQ : OneTube Q)
    (hshared : ∀ t ∈ Icc (0 : ℝ) 2,
      G.driver t.toNNReal (.inr (.inl 0)) = Q.driver t.toNNReal (.inr (.inl 0))) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      mindActivity (G.state t) 0 = mindActivity (Q.state t) 0 ∧
        mindTrace (G.state t) 0 () = mindTrace (Q.state t) 0 () := by
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      mindActivity (G.state t) 0 = mindActivity (Q.state t) 0 := by
    rw [P.activity_kernel hG t ht, R.activity_kernel hQ t ht, hshared t ht]
    have hi : (∫ s in (0 : ℝ)..t,
        doseKernel (fun _ ↦ 1) t s * 1 * G.driver s.toNNReal (.inr (.inl 0))) =
        ∫ s in (0 : ℝ)..t,
        doseKernel (fun _ ↦ 1) t s * 1 * Q.driver s.toNNReal (.inr (.inl 0)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change _ * G.driver s.toNNReal (.inr (.inl 0)) = _
      rw [hshared s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hi]
  intro t ht
  refine ⟨hx t ht, ?_⟩
  rw [native_unit_trace G (by rw [P.data]; rfl) ht.1,
    native_unit_trace Q (by rw [R.data]; rfl) ht.1, P.trace, R.trace]
  unfold expConv
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (1 * s) * mindActivity (G.state s) 0) =
      ∫ s in (0 : ℝ)..t, Real.exp (1 * s) * mindActivity (Q.state s) 0 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change Real.exp (1 * s) * mindActivity (G.state s) 0 = _
    rw [hx s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hi]

end
end MindFormal.CompanionNoisePilot
