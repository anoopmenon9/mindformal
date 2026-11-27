import MindFormal.Run.GroupsWorld.GroupPrefixStep
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The actual coupled group construction is consistent on shorter original
windows. The comparison preserves common drivers and whole preparations;
no restarted Brownian space or supplied native identification is used. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

theorem Stage.state_eq_of_input_eq (S : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {small big : G.Stage hB}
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

theorem stage_prefix (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) {S T : ℝ≥0} (hST : S ≤ T)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (k : ℕ) :
    ∀ᵐ ω ∂μ, (G.stage hB S hnull k).Prefix S (G.stage hB T hnull k) ω := by
  induction k with
  | zero =>
    apply Eventually.of_forall
    intro ω
    refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
    · change ((0 : ℝ≥0) : WithTop ℝ≥0) = cutClock S 0
      rw [cutClock, ite_eq_left zero_le]
      norm_num
    · funext a c
      apply Subtype.ext
      apply Subtype.ext
      funext j
      change emptyActionSlot (Fin (N a)) =
        if slotTime (emptyActionSlot (Fin (N a))) ≤ (S : WithTop ℝ≥0)
        then emptyActionSlot (Fin (N a)) else emptyActionSlot (Fin (N a))
      split_ifs <;> rfl
  | succ k ih =>
    have hs := Stage.state_eq_of_input_eq S hnull (ih.mono fun _ h ↦ h.1)
    have hi := (G.ae_agree hB T hnull).mono fun _ hag ↦ stage_inv T hnull hag k
    filter_upwards [ih, hs, hi] with ω hp hag hinv
    exact Stage.next_prefix hnull hST hp hinv hag

theorem stage_horizon (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) {S T : ℝ≥0} (hST : S ≤ T)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S →
      (G.stage hB S hnull k).state a t ω = (G.stage hB T hnull k).state a t ω :=
  Stage.state_eq_of_input_eq S hnull ((G.stage_prefix hB hST hnull k).mono fun _ h ↦ h.1)

theorem stage_after_final (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
      (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
        (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    {m : ℕ} (hm : G.stageBound H ≤ m) : ∀ a t,
      (G.stage hB H hnull m).state a t ω = (G.finalStage hB H hnull).state a t ω := by
  rcases eq_or_lt_of_le hm with he | hl
  · subst m
    exact fun _ _ ↦ rfl
  · intro a t
    have ht : (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (G.stageBound H)).time ω := by
      rw [show (G.stage hB H hnull (G.stageBound H)).time ω = ⊤ from
        finalStage_time H hnull hag]
      exact le_top
    exact stage_state_eq H hnull hag (Nat.succ_le_of_lt hl) a t
      (ht.trans (G.stage_time_mono hB H hnull (Nat.le_succ _) ω))

theorem finalStage_horizon (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) {S T : ℝ≥0} (hST : S ≤ T)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → (G.finalStage hB S hnull).state a t ω =
      (G.finalStage hB T hnull).state a t ω := by
  let m := max (G.stageBound S) (G.stageBound T)
  filter_upwards [G.ae_agree hB S hnull, G.ae_agree hB T hnull,
    G.stage_horizon hB hST hnull m] with ω hs ht hc a t hts
  exact (stage_after_final S hnull hs (le_max_left _ _) a t).symm.trans
    ((hc a t hts).trans (stage_after_final T hnull ht (le_max_right _ _) a t))

theorem finalStage_records_horizon (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) {S T : ℝ≥0} (hST : S ≤ T)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ a, (G.finalStage hB S hnull).records S ω a =
      cutClocks S ((G.finalStage hB T hnull).records T ω a) := by
  filter_upwards [G.finalStage_horizon hB hST hnull] with ω hag a
  exact Stage.records_prefix hST hag a

end
end MindFormal.GroupsWorld.PrimitiveGroup
