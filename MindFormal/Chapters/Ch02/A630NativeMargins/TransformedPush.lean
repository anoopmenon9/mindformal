import MindFormal.Run.A630NativeMargins.SharpPush
import MindFormal.Run.A630NativeMargins.WeightedFirstMoment
import MindFormal.Chapters.Ch02.NativeTargetConvolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair CountableContinuationRepair A674GeneralNoise A617Judgment ReflectedOU
open scoped NNReal Topology BigOperators

variable {N₀ n₀ : ℕ} {V₀ Λ₀ : Type*} [Fintype V₀] [Fintype Λ₀]

/-- The integrating-factor floor map is exactly the discounted minimal
physical regulator, including every contact with the zero boundary. -/
theorem sharp_discounted_push (P : SharpPath N₀ n₀ V₀ Λ₀) (i : Fin N₀) (H : ℝ≥0) :
    rpDecayingVariation P.data.activity.ν (fun t ↦ P.realPush t i) H =
      Real.exp (-P.data.activity.ν*H) *
        floorRegulator (nativeActivityLift P i H) ⟨H,H.coe_nonneg,le_rfl⟩ := by
  let ν := P.data.activity.ν
  let w := activityDriver P i H
  let x := fun t ↦ mindActivity (P.state t) i
  let k := fun t ↦ P.realPush t i
  have hx : Continuous x := by dsimp [x, mindActivity]; fun_prop
  have hk : ContinuousOn k (Icc (0 : ℝ) H) :=
    (P.reflection_field i).2.1.mono (fun _ ht ↦ ht.1)
  have hw0 : w ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
    rw [activityDriver_eq, Real.toNNReal_zero, P.driver_zero, Pi.zero_apply]
  have he := rp_damped_convolution P.data.activity.ν_pos H.coe_nonneg x
    (fun t ↦ w.IccExtend H.coe_nonneg t + k t) (P.target i) hx.continuousOn
    ((w.IccExtend H.coe_nonneg).continuous.continuousOn.add hk)
    (by
      rw [show w.IccExtend H.coe_nonneg 0 = w ⟨0,le_rfl,H.coe_nonneg⟩ from
        Set.IccExtend_val H.coe_nonneg w ⟨0,le_rfl,H.coe_nonneg⟩,
        hw0, show k 0 = 0 from (P.reflection_field i).1, add_zero])
    (P.target_integrable i H.coe_nonneg) (by
      intro t ht
      have hh := P.activity_increment i (a := 0) (b := t) le_rfl ht.1
      rw [Real.toNNReal_zero, P.driver_zero, Pi.zero_apply,
        (P.reflection_field i).1, sub_zero, sub_zero] at hh
      rw [show w.IccExtend H.coe_nonneg t = w ⟨t,ht⟩ from
        Set.IccExtend_val H.coe_nonneg w ⟨t,ht⟩, activityDriver_eq]
      dsimp only [x,k,ν]
      linarith)
  rw [rpDecayingVariation_add _ _ _
    (w.IccExtend H.coe_nonneg).continuous.continuousOn
      (by rwa [uIcc_of_le H.coe_nonneg])] at he
  have hn : rpDecayingVariation ν (w.IccExtend H.coe_nonneg) H =
      Real.exp (-ν*H)*lift H.coe_nonneg ν w ⟨H,H.coe_nonneg,le_rfl⟩ := by
    have hh := lift_discounted P i H
      (fun t ↦ P.driver t (.inr (.inl i))) (fun _ ↦ rfl) ⟨H,H.coe_nonneg,le_rfl⟩
    rw [hh]
    unfold rpDecayingVariation discountedPrimitive expWeight
    simp only [Real.toNNReal_coe, sub_self, mul_zero, Real.exp_zero, one_mul]
    rw [show w.IccExtend H.coe_nonneg (H : ℝ) = w ⟨H,H.coe_nonneg,le_rfl⟩ from
      Set.IccExtend_val H.coe_nonneg w ⟨H,H.coe_nonneg,le_rfl⟩, activityDriver_eq]
    simp only [Real.toNNReal_coe]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    dsimp only
    rw [show w.IccExtend H.coe_nonneg s = w ⟨s,hs⟩ from
      Set.IccExtend_val H.coe_nonneg w ⟨s,hs⟩, activityDriver_eq]
  rw [hn] at he
  have hb : Real.exp (-ν*H)*
      weightedTarget H.coe_nonneg ν (x 0) (P.target i)
        (P.target_integrable i H.coe_nonneg) ⟨H,H.coe_nonneg,le_rfl⟩ =
      expConv ν (x 0) (P.target i) H := by
    change Real.exp (-ν*H)*(Real.exp (ν*H)*expConv ν (x 0) (P.target i) H) = _
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hf := native_activity_formula P i H ⟨H,H.coe_nonneg,le_rfl⟩
  change x H = Real.exp (-ν*H)*
    (weightedTarget H.coe_nonneg ν (x 0) (P.target i)
      (P.target_integrable i H.coe_nonneg) ⟨H,H.coe_nonneg,le_rfl⟩ +
        lift H.coe_nonneg ν w ⟨H,H.coe_nonneg,le_rfl⟩ +
          floorRegulator (nativeActivityLift P i H) ⟨H,H.coe_nonneg,le_rfl⟩) at hf
  rw [mul_add, mul_add, hb] at hf
  change rpDecayingVariation ν k H = _
  linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_discounted_push_bound (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ,
      0 ≤ dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∧
      dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ≤
        innovationSup H (discountedPrimitive (E.observed.member a).activity.ν H
          (activityInnovation E a i)) ω := by
  have hd := discounted_excursion_memLp (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos bound
  filter_upwards [A678NativeEncounter.sharp_path E a floor, hd.2.1] with ω
    ⟨P,hP,hx,hu,hq,hw⟩ hb
  have hk := sharp_push_identification E a ω P hP hx hu hq hw i
  have hformula := sharp_discounted_push P i H
  have he : rpDecayingVariation P.data.activity.ν (fun t ↦ P.realPush t i) H =
      dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω := by
    rw [show P.data.activity.ν = (E.observed.member a).activity.ν from congrArg
      (fun d ↦ d.activity.ν) hP]
    unfold rpDecayingVariation dampedInnovation
    dsimp only
    rw [hk H H.coe_nonneg, Real.toNNReal_coe]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    dsimp only
    rw [hk s hs.1]
  rw [he] at hformula
  have hp := transformed_floor_bound P i H ENNReal.toReal_nonneg (by
    intro t
    rw [lift_discounted P i H (fun s ↦ activityInnovation E a i s ω)
      (fun s ↦ hw s (.inr (.inl i)))]
    rw [show P.data.activity.ν = (E.observed.member a).activity.ν from congrArg
      (fun d ↦ d.activity.ν) hP]
    exact hb (t : ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2))
  rwa [← hformula] at hp

end
end MindFormal.A630NativeMargins
