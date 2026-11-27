import MindFormal.Run.GroupsWorld.NativeHorizon
import MindFormal.Run.GroupsWorld.StartLocality
import MindFormal.Run.GroupsWorld.PhysicalContinuation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! One original-ground fixed-input continuation on all finite windows.
Its finite equations and cutoff witnesses are outputs of the constructor.
No global moment bound or true-martingale claim is imposed on this path. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

structure NativeGlobalRealization (d : MindDriftData C n V Λ)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (s₀ : Ω → MindState C n V Λ) (u q : ℝ≥0 → Ω → C → ℝ) where
  finite : ∀ k : ℕ, NativeStartRealization d a hB k s₀ u q
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (t : ℝ≥0), t ≤ k → path t ω = (finite k).path t ω

theorem exists_native_global_realization [ℱ.IsRightContinuous]
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 → Ω → C → ℝ) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hqb : ∀ t ω, ‖q t ω‖ ≤ 1) {s₀ : Ω → MindState C n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) :
    Nonempty (NativeGlobalRealization d a hB s₀ u q) := by
  classical
  let r : ∀ k : ℕ, NativeStartRealization d a hB k s₀ u q := fun k ↦
    Classical.choice (exists_native_start_realization d hd a hB u q hu hq hlocal hqb
      (H := k) hnull hs₀)
  have hc : ∀ k l : ℕ, k ≤ l → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (k : ℝ≥0) → (r k).path t ω = (r l).path t ω := by
    intro k l hkl
    have he := (r l).eq_horizon (r k) (by exact_mod_cast hkl) hu hlocal hnull
    filter_upwards [he] with ω hω t ht
    have htk : t ≤ (k : ℝ≥0) := WithTop.coe_le_coe.mp ht
    have he' : (r l).path t ω = (r k).path t ω := by
      simpa only [min_eq_left htk] using hω t
    exact he'.symm
  have hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ, (T : WithTop ℝ≥0) < (k : ℝ≥0) := by
    apply Eventually.of_forall
    intro _ T
    obtain ⟨k, hk⟩ := exists_nat_gt T
    exact ⟨k, WithTop.coe_lt_coe.mpr hk⟩
  obtain ⟨X, hXa, hXc, hXi⟩ := exists_continuous_state_pasting hnull
    (fun k ↦ (r k).path) (fun k _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
    (fun k ↦ (r k).adapted) (fun k ↦ .of_forall (r k).continuous) hcover hc
  exact ⟨⟨r, X, hXa, hXc, by
    filter_upwards [hXi] with ω hω k t ht
    exact hω k t (WithTop.coe_le_coe.mpr ht)⟩⟩

namespace NativeGlobalRealization

variable {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {s₀ : Ω → MindState C n V Λ} {u q v p : ℝ≥0 → Ω → C → ℝ}

theorem eq_of_agree_until [ℱ.IsRightContinuous]
    (r : NativeGlobalRealization d a hB s₀ u q)
    (r' : NativeGlobalRealization d a hB s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  have hc (k : ℕ) := (r.finite k).eq_of_agree_until (r'.finite k)
    hu hv hlocalu hlocalv hτ hnull hagree
  filter_upwards [r.identifies, r'.identifies, ae_all_iff.mpr hc] with ω hi hi' he t ht
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (hi k t hk).trans ((he k t ht).trans (hi' k t hk).symm)

end NativeGlobalRealization
end
end MindFormal.GroupsWorld
