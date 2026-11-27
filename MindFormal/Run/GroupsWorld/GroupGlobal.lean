import MindFormal.Run.GroupsWorld.GroupHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! One native heterogeneous group path on every finite original window.
The finite equation witnesses are constructed outputs and retain the same
countably many original sources, preparations and external world randomness. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

structure NativeContinuation (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) where
  finite : ∀ k : ℕ, FiniteNativeContinuation G hB k
  path : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  adapted : ∀ a, StronglyAdapted ℱ (path a)
  continuous : ∀ a ω, Continuous fun t ↦ path a t ω
  identifies : ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
    path a t ω = (finite k).carrier.state a t ω

theorem exists_native_continuation [ℱ.IsRightContinuous]
    (G : PrimitiveGroup μ ℱ A N n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    Nonempty (NativeContinuation G hB) := by
  classical
  let fr : ∀ k : ℕ, FiniteNativeContinuation G hB k := fun k ↦
    ⟨G.finalStage hB k hnull,
      (G.ae_agree hB k hnull).mono (fun _ hag t ↦ final_input_own k hnull hag t),
      (G.ae_agree hB k hnull).mono (fun _ hag ↦ final_mode_own k hnull hag)⟩
  have hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
      (T : WithTop ℝ≥0) < (k : ℝ≥0) := by
    apply Eventually.of_forall
    intro _ T
    obtain ⟨k, hk⟩ := exists_nat_gt T
    exact ⟨k, WithTop.coe_lt_coe.mpr hk⟩
  have hc : ∀ k l : ℕ, k ≤ l → ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0),
      (t : WithTop ℝ≥0) ≤ (k : ℝ≥0) →
        (fr k).carrier.state a t ω = (fr l).carrier.state a t ω := by
    intro k l hkl
    filter_upwards [G.finalStage_horizon hB (S := (k : ℝ≥0)) (T := (l : ℝ≥0))
      (by exact_mod_cast hkl) hnull] with ω hω a t ht
    exact hω a t (WithTop.coe_le_coe.mp ht)
  have hx (a : A) := exists_continuous_state_pasting hnull
    (fun k ↦ (fr k).carrier.state a) (fun k _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
    (fun k ↦ (fr k).carrier.adapted a)
    (fun k ↦ .of_forall ((fr k).carrier.continuous a)) hcover
    (fun k l hkl ↦ (hc k l hkl).mono (fun _ hω ↦ hω a))
  choose X hXa hXc hXi using hx
  refine ⟨⟨fr, X, hXa, hXc, ?_⟩⟩
  filter_upwards [ae_all_iff.mpr hXi] with ω hω k a t ht
  exact hω a k t (WithTop.coe_le_coe.mpr ht)

namespace NativeContinuation

def records (r : NativeContinuation G hB) (H : ℝ≥0) (ω : Ω) (a : A) : ClockHistories (N a) :=
  carriedProcRecords (G.member a).reads (G.member a).pause (G.admission a).pause_positive
    (G.release a) (r.continuous a) H ω

theorem physical (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ a t, PhysicalMindState (r.path a t ω) := by
  filter_upwards [r.identifies, ae_all_iff.mpr fun k ↦ (r.finite k).carrier.physical]
    with ω hi hp a t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  rw [hi k a t hk]
  exact hp k a t

theorem initial (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ a, r.path a 0 ω = G.start a ω := by
  filter_upwards [r.identifies, (r.finite 0).carrier.initial] with ω hi hinit a
  exact (hi 0 a 0 (by norm_num)).trans (hinit a)

theorem records_identifies (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) a, r.records k ω a = (r.finite k).carrier.records k ω a := by
  filter_upwards [r.identifies] with ω hi k a
  have hprefix := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) (r.continuous a)
    ((r.finite k).carrier.continuous a)
    le_rfl ω (hi k a)
  have hself := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) ((r.finite k).carrier.continuous a)
    ((r.finite k).carrier.continuous a) (S := k) (T := k) le_rfl ω (fun _ _ ↦ rfl)
  exact hprefix.trans hself.symm

end NativeContinuation
end
end MindFormal.GroupsWorld.PrimitiveGroup
