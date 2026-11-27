/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionBounds.ReflectedConvolution
import MindFormal.Run.CalibrationTransfer.Coordinates
import MindFormal.Run.A641Awareness.ReflectionAllowance
import MindFormal.Run.A630NativeMargins.ActivityInnovation

/-! Native variation of constants. The innovation is the original-row
innovation of the complete experiment. The regulator is its own normal push,
with zero initial value, monotonicity and support on the activity floor. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityPath (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  mindActivity (E.observed.path a s.toNNReal ω) i

def targetPath (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  GivenCompleteHistory.target E.observed a s.toNNReal ω i

def innovationPath (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i))
    s.toNNReal ω

def pushPath (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  E.observed.push a s.toNNReal ω (.inr (.inl i))

omit [Finite J] in
/-- Geometry of the literal activity push; its support condition is the
minimal zero-floor condition, rather than a freely supplied increasing path. -/
theorem native_floor_push (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, Continuous (pushPath E a i ω) ∧
      Monotone (pushPath E a i ω) ∧ pushPath E a i ω 0 = 0 ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        (∀ u ∈ Icc s t, 0 < activityPath E a i ω u) →
        pushPath E a i ω t = pushPath E a i ω s := by
  filter_upwards [E.normal.net, E.normal.lower_monotone, E.normal.upper_absent,
    E.normal.zero, E.normal.lower_support] with ω hn hm hu hz hs
  have hp (t : ℝ) : pushPath E a i ω t =
      E.normal.lower a t.toNNReal ω (.inr (.inl i)) := by
    simp only [pushPath, hn, Pi.sub_apply, hu a _ hup, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((continuous_apply (.inr (.inl i))).comp
      (E.observed.push_continuous a ω)).comp continuous_real_toNNReal)
  · intro s t hst
    rw [hp, hp]
    exact hm a _ (Real.toNNReal_mono hst)
  · rw [hp, Real.toNNReal_zero, (hz a).1]
    rfl
  · intro s t h0 hst hpos
    rw [hp, hp]
    symm
    apply hs a _ 0 hlo s.toNNReal t.toNNReal (Real.toNNReal_mono hst)
    intro u hu
    have hus : s ≤ (u : ℝ) := by
      simpa only [Real.coe_toNNReal _ h0] using (show (s.toNNReal : ℝ) ≤ u from hu.1)
    have hut : (u : ℝ) ≤ t := by
      simpa only [Real.coe_toNNReal _ (h0.trans hst)] using
        (show (u : ℝ) ≤ t.toNNReal from hu.2)
    simpa only [activityPath, mindActivity, Real.toNNReal_coe] using hpos u ⟨hus, hut⟩

/-- Exact native convolution, with both original stochastic and minimal
floor contributions retained. The full target is integrable as a consequence
of the native scalar equation, including endogenous inputs and switches. -/
theorem native_convolution (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, IntervalIntegrable (targetPath E a i ω) volume 0 H ∧
      activityPath E a i ω H =
        expConv (E.observed.member a).activity.ν (activityPath E a i ω 0)
          (targetPath E a i ω) H +
        discountedVariation (E.observed.member a).activity.ν (innovationPath E a i ω) H +
        discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H ∧
      0 ≤ discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H := by
  filter_upwards [CalibrationTransfer.native_geometry E a H,
    A641Awareness.native_activity E a H i hlo hup, native_floor_push E a i hlo hup,
    GivenCompleteHistory.coordinate_dynamics E, E.equations.coverage,
    ae_all_iff.mpr (CountableScopeRepair.CompleteProjection.window_innovation E)]
    with ω hG hscalar hk he hc hw
  obtain ⟨G⟩ := hG
  obtain ⟨x, w, f, hx, _, hf, hd, _⟩ := hscalar
  have hT := A641Awareness.scalar_target_integrable H.coe_nonneg x w
    (targetPath E a i ω) f hd (E.observed.member a).activity.ν_pos.ne' (by
      intro t
      have ht : (t : ℝ).toNNReal = (⟨t, t.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ t.property.1
      simpa only [targetPath, ht, hx] using hf t)
  have hxc : Continuous (activityPath E a i ω) :=
    (GivenCompleteHistory.activity_continuous E.observed a ω i).comp continuous_real_toNNReal
  have hwc : ContinuousOn (innovationPath E a i ω) (Icc (0 : ℝ) H) := by
    apply (G.noise (.inr (.inl i))).IccExtend H.coe_nonneg |>.continuous.continuousOn.congr
    intro t ht
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
    exact (G.noise_actual _ ⟨t, ht⟩).symm
  have hw0 : innovationPath E a i ω 0 = 0 := by
    simpa only [innovationPath, Real.toNNReal_zero] using
      (G.noise_actual (.inr (.inl i)) ⟨0, le_rfl, H.coe_nonneg⟩).symm.trans
        (G.noise_zero _)
  obtain ⟨k, hHk⟩ := hc H
  have hn (t : ℝ≥0) (ht : t ≤ H) :
      GivenCompleteHistory.innovation E k a (.inr (.inl i)) ω t =
        innovationPath E a i ω t := by
    have hh := hw k a t (ht.trans (hHk.trans ((E.equations.window k).time_le ω)))
      (.inr (.inl i))
    rw [min_eq_left (ht.trans hHk)] at hh
    simpa only [GivenCompleteHistory.innovation, innovationPath, Real.toNNReal_coe]
      using hh.symm
  have hwriter (s : ℝ) : GivenCompleteHistory.writer E a ω s.toNNReal (.inr (.inl i)) =
      (E.observed.member a).activity.ν * (targetPath E a i ω s - activityPath E a i ω s) :=
    rfl
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      activityPath E a i ω t = activityPath E a i ω 0 +
        (∫ s in (0 : ℝ)..t, (E.observed.member a).activity.ν *
          (targetPath E a i ω s - activityPath E a i ω s)) +
        (innovationPath E a i ω t + pushPath E a i ω t) := by
    have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hh := (he k a H hHk (.inr (.inl i))).2 t.toNNReal htH
    rw [hn t.toNNReal htH, Real.coe_toNNReal _ ht.1] at hh
    simp only [hwriter] at hh
    simpa only [activityPath, pushPath, innovationPath, mindActivity,
      Real.toNNReal_zero, Real.toNNReal_coe, add_assoc, add_comm, add_left_comm] using hh
  have hconv := damped_convolution (E.observed.member a).activity.ν_pos H.coe_nonneg
    (activityPath E a i ω) (fun s ↦ innovationPath E a i ω s + pushPath E a i ω s)
    (targetPath E a i ω) hxc.continuousOn (hwc.add hk.1.continuousOn)
    (by rw [hw0, hk.2.2.1, add_zero]) hT heq
  rw [discountedVariation_add _ _ _
    (by simpa only [uIcc_of_le H.coe_nonneg] using hwc) hk.1.continuousOn] at hconv
  exact ⟨hT, by simpa only [add_assoc] using hconv,
    (push_contribution (E.observed.member a).activity.ν_pos H.coe_nonneg
    _ hk.1.continuousOn hk.2.2.1 (hk.2.1.monotoneOn _)).2.1⟩

end
end MindFormal.CompanionBounds
