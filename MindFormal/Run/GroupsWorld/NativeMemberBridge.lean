import MindFormal.Run.GroupsWorld.NativeSignals
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Actual member identification. The original-row equation is constructed
for the native raw receipt/pulse program and agrees indistinguishably with
the coupled native path. Physical invariance removes the auxiliary extensions. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

theorem rawInput_identifies (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) (t : ℝ≥0), t ≤ k →
      r.rawInput t ω = (r.finite k).carrier.input t ω := by
  filter_upwards [r.records_identifies, ae_all_iff.mpr fun k ↦ (r.finite k).input_own]
    with ω hr hi k t ht
  rw [r.rawInput_horizon ht ω]
  have hh : (fun a ↦ r.records k ω a false) =
      (fun a ↦ (r.finite k).carrier.records k ω a false) :=
    funext fun a ↦ congrFun (hr k a) false
  rw [hh]
  exact (hi k t).symm

theorem rawMode_identifies (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure, t ≤ k →
      r.rawMode t ω = (r.finite k).carrier.mode t ω := by
  filter_upwards [r.records_identifies, ae_all_iff.mpr fun k ↦ (r.finite k).mode_own]
    with ω hr hm k
  filter_upwards [hm k] with t ht htk
  rw [r.rawMode_horizon htk ω, ht]
  funext a
  exact congrArg (fun h ↦ residualPulse (G.pulseRemaining a ω)
    ((G.member a).pause true) (h true).val t) (hr k a)

theorem member_identification [ℱ.IsRightContinuous] (r : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (a : A) :
    ∃ sol : NativeGlobalRealization (extendMindData (G.member a).drift)
      (G.admission a).nativeLoading hB (G.start a)
      (fun t ω ↦ r.rawInput t ω a) (fun t ω ↦ r.rawMode t ω a),
      ∀ᵐ ω ∂μ, ∀ t, sol.path t ω = r.path a t ω := by
  obtain ⟨sol⟩ := exists_native_global_realization (extendMindData (G.member a).drift)
    (extendMindData_regular _ (G.admission a).physical_regular)
    (G.admission a).nativeLoading hB
    (fun t ω ↦ r.rawInput t ω a) (fun t ω ↦ r.rawMode t ω a)
    (progressive_group_apply r.rawInput_progressive a)
    (progressive_group_apply r.rawMode_progressive a)
    (locallyBounded_group_apply r.rawInput_locallyBounded a)
    (fun t ω ↦ binary_mode_norm (r.rawMode_binary t ω a)) hnull (G.start_measurable a)
  have hc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ k →
      (r.finite k).carrier.state a t ω = sol.path t ω := by
    have he := ((r.finite k).carrier.response a).eq_of_ae_agree_until sol
      (progressive_group_apply (r.finite k).carrier.input_progressive a)
      (progressive_group_apply r.rawInput_progressive a)
      (locallyBounded_group_apply (r.finite k).carrier.input_locallyBounded a)
      (locallyBounded_group_apply r.rawInput_locallyBounded a)
      (isStoppingTime_const ℱ (k : ℝ≥0)) hnull (by
        filter_upwards [r.rawInput_identifies, r.rawMode_identifies] with ω hi hm
        filter_upwards [hm k] with t ht htk
        have htk' := WithTop.coe_le_coe.mp htk
        exact ⟨(congrFun (hi k t htk') a).symm, (congrFun (ht htk') a).symm⟩)
    filter_upwards [he] with ω hω t ht
    exact hω t (WithTop.coe_le_coe.mpr ht)
  refine ⟨sol, ?_⟩
  filter_upwards [r.identifies, ae_all_iff.mpr hc] with ω hi hcω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (hcω k t hk).symm.trans (hi k a t hk).symm

theorem physical_member_coefficients (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ a t,
      assembledDrift (extendMindData (G.member a).drift)
          (r.rawInput t ω a) (r.rawMode t ω a) (r.path a t ω) =
        assembledDrift (G.member a).drift
          (r.rawInput t ω a) (r.rawMode t ω a) (r.path a t ω) ∧
      ∀ c j, (G.admission a).nativeLoading.amp
          (r.rawInput t ω a, r.rawMode t ω a, r.path a t ω) c j =
        (G.member a).amplitude (r.path a t ω, r.rawInput t ω a, r.rawMode t ω a) c j := by
  filter_upwards [r.physical] with ω hp a t
  refine ⟨extendMindData_drift_eq (G.member a).drift _ _ _
    (r.rawInput_nonnegative t ω a) (r.rawMode_binary t ω a) (hp a t).2, ?_⟩
  exact (G.admission a).nativeLoading_eq _ _ _ (r.rawInput_nonnegative t ω a)
    (r.rawMode_binary t ω a) (hp a t)

end
end MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
