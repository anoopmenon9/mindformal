import MindFormal.Run.GroupsWorld.GroupGlobal
import MindFormal.Run.GroupsWorld.GroupHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The native group construction is causal in its world.

The same group in another world (`reworld`: the same members, admissions, entering state, both
remaining releases and live pulses) is built by the same switches. When the two worlds read the
same at every time through `S`, whatever the action history, every stage of the two
constructions agrees through `S` (`cross_stage`): the same programs, switch times and accepted
histories. Hence the final stages, and the canonical native continuations pasted from them
(`exists_canonical`), have the same paths through `S` (`canonical_cross`). -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The same group in another world: the same members, admissions, entering state, both
remaining releases and live pulses. -/
def reworld (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (W : PrimitiveWorld μ ℱ (fun a ↦ (G.member a).sensed)) : PrimitiveGroup μ ℱ A N n V Λ J :=
  { G with world := W }

variable {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {W : PrimitiveWorld μ ℱ (fun a ↦ (G.member a).sensed)}

/-- A stage of a group and a stage of the same group in another world agree through `S`: the
same programs through `S`, the same switch time and the same accepted histories. -/
def CrossPrefix (S : ℝ≥0) (small : G.Stage hB) (big : (reworld G W).Stage hB) (ω : Ω) : Prop :=
  (∀ t ≤ S, small.input t ω = big.input t ω ∧ small.mode t ω = big.mode t ω) ∧
    small.time ω = big.time ω ∧ small.hist ω = big.hist ω

theorem cross_state_eq [ℱ.IsRightContinuous] (S : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {small : G.Stage hB} {big : (reworld G W).Stage hB}
    (hp : ∀ᵐ ω ∂μ, ∀ t ≤ S,
      small.input t ω = big.input t ω ∧ small.mode t ω = big.mode t ω) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → small.state a t ω = big.state a t ω := by
  have he (a : A) := (small.response a).eq_of_agree_until (big.response a)
    (progressive_group_apply small.input_progressive a)
    (progressive_group_apply big.input_progressive a)
    (locallyBounded_group_apply small.input_locallyBounded a)
    (locallyBounded_group_apply big.input_locallyBounded a)
    (isStoppingTime_const ℱ S) hnull (by
      filter_upwards [hp] with ω hω t ht
      have h := hω t (WithTop.coe_le_coe.mp ht)
      exact ⟨congrFun h.1 a, congrFun h.2 a⟩)
  filter_upwards [ae_all_iff.mpr he] with ω hω a t ht
  exact hω a t (WithTop.coe_le_coe.mpr ht)

theorem cross_records {small : G.Stage hB} {big : (reworld G W).Stage hB} {S : ℝ≥0} {ω : Ω}
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) (a : A) :
    small.records S ω a = big.records S ω a := by
  have h1 := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) (small.continuous a) (big.continuous a)
    (le_refl S) ω (hag a)
  have h2 := carriedProcRecords_prefix (G.member a).reads (G.member a).pause
    (G.admission a).pause_positive (G.release a) (big.continuous a) (big.continuous a)
    (le_refl S) ω (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

theorem cross_nextTime {small : G.Stage hB} {big : (reworld G W).Stage hB} {S : ℝ≥0} {ω : Ω}
    (hp : CrossPrefix S small big ω)
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    small.nextTime S ω = big.nextTime S ω := by
  unfold Stage.nextTime
  apply iInf_congr
  intro a
  change max (small.time ω) (firstNew (G.clockCap S) (small.records S ω a) (small.hist ω a)) =
    max (big.time ω) (firstNew ((reworld G W).clockCap S) (big.records S ω a) (big.hist ω a))
  rw [cross_records hag a, hp.2.1, hp.2.2]
  rfl

theorem cross_nextHist {small : G.Stage hB} {big : (reworld G W).Stage hB} {S : ℝ≥0} {ω : Ω}
    (hθ : small.nextTime S ω = big.nextTime S ω)
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    small.nextHist S ω = big.nextHist S ω := by
  funext a c
  apply Subtype.ext
  change censorHistory (small.nextTime S ω) (small.records S ω a c).val =
    censorHistory (big.nextTime S ω) (big.records S ω a c).val
  rw [cross_records hag a, hθ]

/-- One switch of the two constructions keeps their agreement through `S`. -/
theorem cross_next [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {S : ℝ≥0}
    (hW : ∀ t ≤ S, ∀ h ω, G.world.read t h ω = W.read t h ω)
    {small : G.Stage hB} {big : (reworld G W).Stage hB} {ω : Ω}
    (hp : CrossPrefix S small big ω)
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    CrossPrefix S (small.next S hnull) (big.next S hnull) ω := by
  have hθ := cross_nextTime hp hag
  have hh := cross_nextHist hθ hag
  refine ⟨fun t ht ↦ ?_, hθ, hh⟩
  by_cases hb : big.nextTime S ω < (t : WithTop ℝ≥0)
  · have hs : small.nextTime S ω < (t : WithTop ℝ≥0) := hθ ▸ hb
    constructor
    · change switchInput (small.nextTime S) small.input
          (G.world.after (small.nextTime S) (small.nextActions S)) t ω =
        switchInput (big.nextTime S) big.input
          (W.after (big.nextTime S) (big.nextActions S)) t ω
      unfold switchInput PrimitiveWorld.after
      rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hb, ite_eq_left hb]
      have hx : small.nextActions S ω = big.nextActions S ω := by
        unfold Stage.nextActions
        rw [hh]
      rw [hx]
      exact hW t ht _ ω
    · change switchInput (small.nextTime S) small.mode (small.nextMode S) t ω =
        switchInput (big.nextTime S) big.mode (big.nextMode S) t ω
      rw [switchInput, ite_eq_left hs, switchInput, ite_eq_left hb]
      funext a
      unfold Stage.nextMode
      rw [carriedPiecePulse_after _ _ _ _ hs, carriedPiecePulse_after _ _ _ _ hb]
      have hx := congrArg (fun h ↦ (h a true).val) hh
      unfold residualPulse
      rw [hx]
      rfl
  · have hs : ¬ small.nextTime S ω < (t : WithTop ℝ≥0) := fun h ↦ hb (hθ ▸ h)
    constructor
    · exact (small.next_input_of_le S hnull (not_lt.mp hs)).trans
        ((hp.1 t ht).1.trans (big.next_input_of_le S hnull (not_lt.mp hb)).symm)
    · exact (small.next_mode_of_le S hnull (not_lt.mp hs)).trans
        ((hp.1 t ht).2.trans (big.next_mode_of_le S hnull (not_lt.mp hb)).symm)

theorem cross_base [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {S : ℝ≥0}
    (hW : ∀ t ≤ S, ∀ h ω, G.world.read t h ω = W.read t h ω) (ω : Ω) :
    CrossPrefix S (G.baseStage hB hnull) ((reworld G W).baseStage hB hnull) ω := by
  refine ⟨fun t ht ↦ ⟨?_, rfl⟩, rfl, rfl⟩
  exact hW t ht _ ω

/-- **Every stage of the two constructions agrees through `S`.** -/
theorem cross_stage [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {S : ℝ≥0}
    (hW : ∀ t ≤ S, ∀ h ω, G.world.read t h ω = W.read t h ω) (k : ℕ) :
    ∀ᵐ ω ∂μ, CrossPrefix S (G.stage hB S hnull k) ((reworld G W).stage hB S hnull k) ω := by
  induction k with
  | zero => exact .of_forall (cross_base hnull hW)
  | succ k ih =>
    have hs := cross_state_eq S hnull (ih.mono fun _ h ↦ h.1)
    filter_upwards [ih, hs] with ω hp hag
    exact cross_next hnull hW hp hag

theorem cross_final [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {S : ℝ≥0}
    (hW : ∀ t ≤ S, ∀ h ω, G.world.read t h ω = W.read t h ω) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → (G.finalStage hB S hnull).state a t ω =
      ((reworld G W).finalStage hB S hnull).state a t ω :=
  cross_state_eq S hnull ((cross_stage hnull hW (G.stageBound S)).mono fun _ h ↦ h.1)

/-- **The canonical native continuation**: the final stages of every finite horizon, pasted;
on every horizon `k` its paths are those of the final stage of horizon `k`. -/
theorem exists_canonical [ℱ.IsRightContinuous] (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : NativeContinuation G hB, ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      r.path a t ω = (G.finalStage hB k hnull).state a t ω := by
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
  refine ⟨⟨fr, X, hXa, hXc, ?_⟩, ?_⟩
  · filter_upwards [ae_all_iff.mpr hXi] with ω hω k a t ht
    exact hω a k t (WithTop.coe_le_coe.mpr ht)
  · filter_upwards [ae_all_iff.mpr hXi] with ω hω k a t ht
    exact hω a k t (WithTop.coe_le_coe.mpr ht)

/-- **Causality of the native continuation in its world.** Canonical continuations of a group
and of the same group in another world that reads the same through `S` have the same paths
through `S`. -/
theorem canonical_cross [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {S : ℝ≥0}
    (hW : ∀ t ≤ S, ∀ h ω, G.world.read t h ω = W.read t h ω)
    {r : NativeContinuation G hB} {r' : NativeContinuation (reworld G W) hB}
    (hr : ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      r.path a t ω = (G.finalStage hB k hnull).state a t ω)
    (hr' : ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      r'.path a t ω = ((reworld G W).finalStage hB k hnull).state a t ω) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → r.path a t ω = r'.path a t ω := by
  obtain ⟨k, hk⟩ := exists_nat_ge S
  filter_upwards [hr, hr', cross_final hnull hW, G.finalStage_horizon hB hk hnull,
    (reworld G W).finalStage_horizon hB hk hnull] with ω h1 h2 hc hs hs' a t ht
  rw [h1 k a t (ht.trans hk), h2 k a t (ht.trans hk), ← hs a t ht, ← hs' a t ht]
  exact hc a t ht

end
end MindFormal.A784CutWellPosed
