import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Tools.ScalarComparison
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The actual activity restricted to a closed finite horizon. -/
def nativeActivityPath (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ activity E.observed a t.val.toNNReal ω i,
    ((activity_continuous E.observed a ω i).comp continuous_real_toNNReal).comp
      continuous_subtype_val⟩

/-- Takes a supplied complete native experiment, an original localization
window covering the requested horizon, and the printed physical boundary
choice (activity reflected at zero, with no upper boundary). Provides its
scalar reflected integral equation with the actual full-pool target and
the exact original stochastic integral, together with the nonnegative
target bound. The continuous scalar driver is constructed from the original
row, not chosen with a prescribed law. All native writers, clocks, unfinished
pulses and causal received input stay in `E`; no bounded physical state or
constant loading assumption is used. Consumers use the returned equation
for scalar comparison and separately identify a noise law when needed. -/
theorem native_scalar_dynamics : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i,
    (E.normal.range a).lower (.inr (.inl i)) = some 0 →
    (E.normal.range a).upper (.inr (.inl i)) = none →
    ∃ w : C(HorizonTime (H : ℝ), ℝ),
      (∀ t, w t = innovation E k a (.inr (.inl i)) ω t) ∧
      ScalarDynamics H.coe_nonneg (nativeActivityPath E a i H ω) w
        (fun s ↦ (E.observed.member a).activity.ν *
          (target E.observed a s.toNNReal ω i -
            (nativeActivityPath E a i H ω).IccExtend H.coe_nonneg s)) ∧
      ∀ s : HorizonTime (H : ℝ), 0 ≤ target E.observed a s.val.toNNReal ω i := by
  filter_upwards [coordinate_dynamics E, innovation_continuous E,
    E.normal.zero, E.normal.net, E.normal.lower_monotone,
    E.normal.lower_support, E.normal.upper_absent, E.observed.physical]
    with ω he hi hz hnet hm hs hu hp k a H hH i hlo hup
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let x := nativeActivityPath E a i H ω
  let w : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ innovation E k a c ω t, (hi k a c).comp continuous_subtype_val⟩
  let K : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ E.normal.lower a t.val.toNNReal ω c,
      (((continuous_apply c).comp (E.normal.lower_continuous a ω)).comp
        continuous_real_toNNReal).comp continuous_subtype_val⟩
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) :
      x.IccExtend H.coe_nonneg t = activity E.observed a t.toNNReal ω i := by
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rfl
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) :
      writer E a ω t.toNNReal c = (E.observed.member a).activity.ν *
        (target E.observed a t.toNNReal ω i - x.IccExtend H.coe_nonneg t) := by
    rw [hx t ht]
    rfl
  have hpush (t : ℝ≥0) : E.observed.push a t ω c = E.normal.lower a t ω c := by
    have hh := congrFun (hnet a t) c
    rw [Pi.sub_apply, hu a c hup t, sub_zero] at hh
    exact hh
  have hf : IntervalIntegrable (fun s ↦ (E.observed.member a).activity.ν *
      (target E.observed a s.toNNReal ω i - x.IccExtend H.coe_nonneg s)) volume 0 H := by
    apply (he k a H hH c).1.congr
    intro s hsI
    rw [uIoc_of_le H.coe_nonneg] at hsI
    exact hw s ⟨hsI.1.le, hsI.2⟩
  have hK0 : K ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    change E.normal.lower a (0 : ℝ).toNNReal ω c = 0
    simp only [Real.toNNReal_zero, (hz a).1, Pi.zero_apply]
  have hw0 : w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    have hh := (he k a H hH c).2 0 (show (0 : ℝ≥0) ≤ H from zero_le)
    rw [hpush] at hh
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero,
      (hz a).1, Pi.zero_apply] at hh
    change innovation E k a c ω 0 = 0
    linarith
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
    simpa only [x, nativeActivityPath, v', c, ContinuousMap.coe_mk, activity,
      mindActivity, Real.toNNReal_coe] using hpos v' ⟨hvs, hvt⟩
  refine ⟨w, fun _ ↦ rfl, ⟨hf, ⟨K, hK0, hKm, hKflat, ?_⟩,
    fun t ↦ (hp a t.val.toNNReal).1 i⟩, fun _ ↦ le_max_right _ _⟩
  intro t
  have htH : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
  have hh := (he k a H hH c).2 t.val.toNNReal htH
  rw [Real.coe_toNNReal _ t.property.1, hpush] at hh
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) =
      ∫ s in (0 : ℝ)..(t : ℝ), (E.observed.member a).activity.ν *
        (target E.observed a s.toNNReal ω i - x.IccExtend H.coe_nonneg s) := by
    apply intervalIntegral.integral_congr
    intro s hsI
    rw [uIcc_of_le t.property.1] at hsI
    exact hw s ⟨hsI.1, hsI.2.trans t.property.2⟩
  rw [hint] at hh
  rw [hw0, sub_zero]
  simpa only [nativeActivityPath, x, w, K, ContinuousMap.coe_mk,
    Real.toNNReal_zero, activity, mindActivity, c, add_right_comm] using hh

end
end MindFormal.A699Shared
