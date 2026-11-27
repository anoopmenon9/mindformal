import MindFormal.Run.GroupsWorld.ProgressiveNative
import MindFormal.Tools.GroupsWorld.LocalRealizationLocality
import MindFormal.Tools.GroupsWorld.OccupationPredictable
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Local receipt bounds suffice for the native equation on each fixed
history. The constructed bounded equations are compared on occupation stops
and pasted on the original complete ground. No global moment is inferred. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Output of receipt localization, including its original-row witnesses.
This structure is constructed from coefficient and primitive receipt data. -/
structure NativeInputRealization (d : MindDriftData C n V Λ)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (s₀ : Ω → MindState C n V Λ) (u q : ℝ≥0 → Ω → C → ℝ) where
  coeff : ℕ → HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J
  bounded : ∀ k, (coeff k).Realization hB H (.floor mindFloor) s₀
  drift_eq : ∀ k z s, (coeff k).drift z s = assembledDrift d
    (boundedPredVersion k (fun t ω ↦ clampBox k (u t ω)) z) (boundedPredVersion 1 q z) s
  amp_eq : ∀ k z s, (coeff k).amp z s = a.amp
    (boundedPredVersion k (fun t ω ↦ clampBox k (u t ω)) z, boundedPredVersion 1 q z, s)
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ occupationStop u k ω → path t ω = (bounded k).path t ω

set_option maxHeartbeats 800000 in
-- The cutoff family is constructed, compared, and pasted without changing the original drivers.
theorem exists_native_input_realization [ℱ.IsRightContinuous]
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 → Ω → C → ℝ) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hqb : ∀ t ω, ‖q t ω‖ ≤ 1) {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) (hs₀2 : MemLp s₀ 2 μ) :
    Nonempty (NativeInputRealization d a hB H s₀ u q) := by
  classical
  have hex (k : ℕ) := exists_native_progressive_realization d hd a hB
    (fun t ω ↦ clampBox k (u t ω)) q (progressive_clampBox hu k) hq k
    (fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem k _)) hqb
    (H := H) hnull hs₀ hs₀2
  choose c hc hβ ha _ using hex
  let r : ∀ k, (c k).Realization hB H (.floor mindFloor) s₀ :=
    fun k ↦ Classical.choice (hc k)
  have hcons : ∀ k l : ℕ, k ≤ l → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ occupationStop u k ω → (r k).path t ω = (r l).path t ω := by
    intro k l hkl
    apply (r k).eq_of_agree_until (r l) (isStoppingTime_occupationStop hu k) hnull
    filter_upwards [ae_capped_predVersion_eq_predMeasure (μ := μ) hu
      (show (k : ℝ≥0) ≤ l by exact_mod_cast hkl) H] with z hz hstop
    have he := hz hstop
    rw [hβ k, hβ l, ha k, ha l, he]
    exact ⟨rfl, rfl⟩
  have hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
      (T : WithTop ℝ≥0) < occupationStop u k ω := by
    filter_upwards [hlocal] with ω hω T
    exact occupationStop_coverage hu ω hω T
  obtain ⟨X, hXa, hXc, hXi⟩ := exists_continuous_state_pasting hnull
    (fun k ↦ (r k).path) (fun k ↦ occupationStop u k)
    (fun k ↦ (r k).adapted) (fun k ↦ .of_forall (r k).continuous) hcover hcons
  exact ⟨⟨c, r, hβ, ha, X, hXa, hXc, hXi⟩⟩

namespace NativeInputRealization

theorem frozen
    {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
    {hB : BrownianFiltration μ ℱ B} {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    {u q : ℝ≥0 → Ω → C → ℝ} (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t H) ω = r.path t ω := by
  filter_upwards [r.identifies, hlocal, ae_all_iff.mpr fun k ↦ (r.bounded k).frozen]
    with ω hi hl hf t
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl t
  rw [hi k (min t H) ((WithTop.coe_le_coe.mpr (min_le_left t H)).trans hk.le),
    hi k t hk.le]
  exact hf k t

end NativeInputRealization
end
end MindFormal.GroupsWorld
