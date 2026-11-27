import MindFormal.Run.GivenCompleteHistory.Constant
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- The named CA5 comparison changes only the activity innovation/target
holds. Its ordinary activity floor is extracted from the original normal
push; every other original row and clock stays in the complete history. -/
theorem constant_activity : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i,
    (E.normal.range a).lower (.inr (.inl i)) = some 0 →
    (E.normal.range a).upper (.inr (.inl i)) = none → ∀ targetValue : ℝ,
    (∀ s : ℝ≥0, s ≤ H → target E.observed a s ω i = targetValue) →
    (∀ s : ℝ≥0, s ≤ H → innovation E k a (.inr (.inl i)) ω s = 0) →
    ∀ t ∈ Icc (0 : ℝ) H, activity E.observed a t.toNNReal ω i =
      referenceActivity (E.observed.member a).activity.ν targetValue
        (activity E.observed a 0 ω i) t := by
  filter_upwards [coordinate_dynamics E, E.normal.zero, E.normal.net,
    E.normal.lower_monotone, E.normal.lower_support, E.normal.upper_absent,
    E.observed.physical] with ω he hz hnet hm hs hu hp k a H hH i hlo hup T hT hN
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let ν := (E.observed.member a).activity.ν
  let x : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ activity E.observed a t.val.toNNReal ω i,
      ((activity_continuous E.observed a ω i).comp continuous_real_toNNReal).comp
        continuous_subtype_val⟩
  let K : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ E.normal.lower a t.val.toNNReal ω c,
      (((continuous_apply c).comp (E.normal.lower_continuous a ω)).comp
        continuous_real_toNNReal).comp continuous_subtype_val⟩
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) :
      x.IccExtend H.coe_nonneg t = activity E.observed a t.toNNReal ω i := by
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rfl
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) :
      writer E a ω t.toNNReal c = ν * (T - x.IccExtend H.coe_nonneg t) := by
    change ν * (target E.observed a t.toNNReal ω i -
      activity E.observed a t.toNNReal ω i) = _
    rw [hT t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2), hx t ht]
  have hpush (t : ℝ≥0) : E.observed.push a t ω c = E.normal.lower a t ω c := by
    have hh := congrFun (hnet a t) c
    rw [Pi.sub_apply, hu a c hup t, sub_zero] at hh
    exact hh
  have hf : IntervalIntegrable (fun s ↦ ν * (T - x.IccExtend H.coe_nonneg s))
      volume 0 H := by
    apply (he k a H hH c).1.congr
    intro s hsI
    rw [uIoc_of_le H.coe_nonneg] at hsI
    exact hw s ⟨hsI.1.le, hsI.2⟩
  have hK0 : K ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    change E.normal.lower a (0 : ℝ).toNNReal ω c = 0
    simp only [Real.toNNReal_zero, (hz a).1, Pi.zero_apply]
  have hKm : Monotone K := by
    intro s t hst
    exact hm a c (Real.toNNReal_le_toNNReal (show (s : ℝ) ≤ t from hst))
  have hKflat : ∀ s t, s ≤ t → (∀ v ∈ Icc s t, 0 < x v) → K s = K t := by
    intro s t hst hpos
    apply hs a c 0 hlo s.val.toNNReal t.val.toNNReal
      (Real.toNNReal_le_toNNReal (show (s : ℝ) ≤ t from hst))
    intro v hv
    have hvH : (v : ℝ) ≤ H := by
      have hh := hv.2.trans (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
      exact_mod_cast hh
    let v' : HorizonTime (H : ℝ) := ⟨v, v.coe_nonneg, hvH⟩
    have hvs : s ≤ v' := by
      change (s : ℝ) ≤ v
      exact Real.toNNReal_le_iff_le_coe.mp hv.1
    have hvt : v' ≤ t := by
      change (v : ℝ) ≤ t
      have hv' : (v : ℝ) ≤ ((t.val.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hv.2
      simpa only [Real.coe_toNNReal _ t.property.1] using hv'
    simpa only [x, v', c, ContinuousMap.coe_mk, activity, mindActivity,
      Real.toNNReal_coe] using
      hpos v' ⟨hvs, hvt⟩
  have heq : ∀ t, x t = x ⟨0, le_rfl, H.coe_nonneg⟩ +
      (∫ s in (0 : ℝ)..(t : ℝ), ν * (T - x.IccExtend H.coe_nonneg s)) +
        ((0 : C(HorizonTime (H : ℝ), ℝ)) t - 0) + K t := by
    intro t
    have htH : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
    have hh := (he k a H hH c).2 t.val.toNNReal htH
    have hNt := hN t.val.toNNReal htH
    rw [Real.coe_toNNReal _ t.property.1] at hNt
    rw [Real.coe_toNNReal _ t.property.1, hNt, hpush] at hh
    have hi : (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) =
        ∫ s in (0 : ℝ)..(t : ℝ), ν * (T - x.IccExtend H.coe_nonneg s) := by
      apply intervalIntegral.integral_congr
      intro s hsI
      rw [uIcc_of_le t.property.1] at hsI
      exact hw s ⟨hsI.1, hsI.2.trans t.property.2⟩
    rw [hi] at hh
    simpa only [x, K, activity, mindActivity, c, ContinuousMap.coe_mk,
      Real.toNNReal_zero, ContinuousMap.zero_apply, sub_zero, add_zero] using hh
  have hxn : ∀ t, 0 ≤ x t := fun t ↦ (hp a t.val.toNNReal).1 i
  have hscalar : ScalarDynamics H.coe_nonneg x 0
      (fun s ↦ ν * (T - x.IccExtend H.coe_nonneg s)) :=
    ⟨hf, ⟨K, hK0, hKm, hKflat, by simpa only [ContinuousMap.zero_apply, sub_self] using heq⟩,
      hxn⟩
  have hT0 : 0 ≤ T := by
    rw [← hT 0 (show (0 : ℝ≥0) ≤ H from zero_le)]
    exact le_max_right _ _
  have hresult := scalar_constant_exact H.coe_nonneg (E.observed.member a).activity.ν_pos
    hT0 x hscalar
  intro t ht
  simpa only [x, ContinuousMap.coe_mk, Real.toNNReal_zero] using hresult ⟨t, ht⟩

end
end MindFormal.GivenCompleteHistory
