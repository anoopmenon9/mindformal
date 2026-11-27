import MindFormal.Run.GroupsWorld.GroupInvariant
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Identification of the native feedback program. Receipts agree at every
time, including switch times. Focus modes agree outside the countable switch
set; the native right-closed-at-entry pulse itself remains the recorded read. -/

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
  (H : ℝ≥0) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

theorem stage_input_eq {ω : Ω} {k m : ℕ} (hkm : k + 1 ≤ m) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω) :
    (G.stage hB H hnull m).input t ω = (G.stage hB H hnull k).input t ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact (G.stage hB H hnull k).next_input_of_le H hnull ht
  | succ m _ ih =>
    rw [← ih]
    exact (G.stage hB H hnull m).next_input_of_le H hnull
      (ht.trans (G.stage_time_mono hB H hnull (m := m + 1) (by omega) ω))

theorem stage_mode_eq {ω : Ω} {k m : ℕ} (hkm : k + 1 ≤ m) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω) :
    (G.stage hB H hnull m).mode t ω = (G.stage hB H hnull k).mode t ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact (G.stage hB H hnull k).next_mode_of_le H hnull ht
  | succ m _ ih =>
    rw [← ih]
    exact (G.stage hB H hnull m).next_mode_of_le H hnull
      (ht.trans (G.stage_time_mono hB H hnull (m := m + 1) (by omega) ω))

theorem stage_input_piece {ω : Ω} (k : ℕ) {t : ℝ≥0}
    (ht : (G.stage hB H hnull k).time ω < (t : WithTop ℝ≥0)) :
    (G.stage hB H hnull k).input t ω =
      G.world.read t (fun a ↦ (G.stage hB H hnull k).hist ω a false) ω := by
  cases k with
  | zero => rfl
  | succ k =>
    change (G.stage hB H hnull k).nextTime H ω < (t : WithTop ℝ≥0) at ht
    change switchInput ((G.stage hB H hnull k).nextTime H)
      (G.stage hB H hnull k).input
      (G.world.after ((G.stage hB H hnull k).nextTime H)
        ((G.stage hB H hnull k).nextActions H)) t ω = _
    simp only [switchInput, PrimitiveWorld.after, ite_eq_left ht]
    rfl

theorem stage_mode_piece {ω : Ω} (k : ℕ) {t : ℝ≥0}
    (ht : (G.stage hB H hnull k).time ω < (t : WithTop ℝ≥0)) :
    (G.stage hB H hnull k).mode t ω = fun a ↦
      residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        ((G.stage hB H hnull k).hist ω a true).val t := by
  cases k with
  | zero =>
    funext a i
    simp [stage, baseStage, stageOfInputs, emptyGroupClocks, emptyClocks,
      enteringPulse, residualPulse, historyPulse, emptyHistory, emptyActionSlot]
    split_ifs <;> norm_num
  | succ k =>
    change (G.stage hB H hnull k).nextTime H ω < (t : WithTop ℝ≥0) at ht
    change switchInput ((G.stage hB H hnull k).nextTime H)
      (G.stage hB H hnull k).mode ((G.stage hB H hnull k).nextMode H) t ω = _
    rw [switchInput, ite_eq_left ht]
    funext a
    exact carriedPiecePulse_after _ _ _ _ ht

theorem accepted_at_later {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    {k m : ℕ} (hkm : k + 1 ≤ m) :
    (∀ a c j, SlotFull (((G.stage hB H hnull k).hist ω a c).val.val j) →
      ((G.stage hB H hnull k).hist ω a c).val.val j =
        ((G.stage hB H hnull m).records H ω a c).val.val j) ∧
    (∀ a c j, SlotFull (((G.stage hB H hnull m).records H ω a c).val.val j) →
      slotTime (((G.stage hB H hnull m).records H ω a c).val.val j) <
        (G.stage hB H hnull (k + 1)).time ω →
      SlotFull (((G.stage hB H hnull k).hist ω a c).val.val j)) := by
  have hstate := stage_state_eq H hnull hag hkm
  have hinv := stage_inv H hnull hag k
  constructor
  · intro a c j hf
    obtain ⟨h1, h2⟩ := hinv.1 a c j hf
    rw [h1]
    have hf' : SlotFull (((G.stage hB H hnull k).records H ω a c).val.val j) := h1 ▸ hf
    have h2' : slotTime (((G.stage hB H hnull k).records H ω a c).val.val j) ≤
        (G.stage hB H hnull (k + 1)).time ω := by
      rw [← h1]
      exact h2.trans ((G.stage hB H hnull k).le_nextTime H ω)
    exact (carriedProcRecords_transfer _ _ _ (G.release a) ((G.stage hB H hnull k).continuous a)
      ((G.stage hB H hnull m).continuous a) H (hstate a) c j hf' h2').symm
  · intro a c j hf hlt
    have htr : ((G.stage hB H hnull k).records H ω a c).val.val j =
        ((G.stage hB H hnull m).records H ω a c).val.val j :=
      carriedProcRecords_transfer _ _ _ (G.release a) ((G.stage hB H hnull m).continuous a)
        ((G.stage hB H hnull k).continuous a) H (fun t ht ↦ (hstate a t ht).symm) c j hf hlt.le
    apply (G.stage hB H hnull k).accepted H hinv a c j
    · rw [htr]
      exact hf
    · rw [htr]
      exact hlt

theorem active_stage {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    {t : ℝ≥0} (ht0 : 0 < t) : ∃ k, k + 1 ≤ G.stageBound H ∧
      (G.stage hB H hnull k).time ω < (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω := by
  have hone : 1 ≤ G.stageBound H := by simp [stageBound]
  have htK : (t : WithTop ℝ≥0) ≤
      (G.stage hB H hnull (G.stageBound H - 1 + 1)).time ω := by
    rw [show G.stageBound H - 1 + 1 = G.stageBound H by omega]
    rw [show (G.stage hB H hnull (G.stageBound H)).time ω = ⊤ from finalStage_time H hnull hag]
    exact le_top
  have hex : ∃ k, (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω := ⟨_, htK⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have hmin := Nat.find_min' hex htK
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hp
    · rw [hz]
      exact WithTop.coe_lt_coe.mpr ht0
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
      exact not_le.mp hmin

theorem final_input_own {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    (t : ℝ≥0) : (G.finalStage hB H hnull).input t ω =
      G.world.read t (fun a ↦ (G.finalStage hB H hnull).records H ω a false) ω := by
  have compare {k : ℕ} (hk : k + 1 ≤ G.stageBound H)
      (ht : (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω) :
      G.world.read t (fun a ↦ (G.stage hB H hnull k).hist ω a false) ω =
        G.world.read t (fun a ↦ (G.finalStage hB H hnull).records H ω a false) ω := by
    obtain ⟨h1, h2⟩ := accepted_at_later H hnull hag hk
    unfold PrimitiveWorld.read
    congr 1
    funext a
    exact actionPast_eq_of_accept ((G.stage hB H hnull k).hist ω a false).property
      ((G.finalStage hB H hnull).records H ω a false).property (h1 a false) (h2 a false) ht
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with hz | hp
  · subst t
    have hk : 0 + 1 ≤ G.stageBound H := by simp [stageBound]
    have ht : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ (G.stage hB H hnull (0 + 1)).time ω := zero_le
    exact (stage_input_eq H hnull hk ht).trans (compare hk ht)
  · obtain ⟨k, hk, hprev, hnext⟩ := active_stage H hnull hag hp
    exact (stage_input_eq H hnull hk hnext).trans
      ((stage_input_piece H hnull k hprev).trans (compare hk hnext))

theorem final_mode_own {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω) :
    ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure, (G.finalStage hB H hnull).mode t ω = fun a ↦
      residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        ((G.finalStage hB H hnull).records H ω a true).val t := by
  have hneq : ∀ k : ℕ,
      ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure,
      (t : WithTop ℝ≥0) ≠ (G.stage hB H hnull k).time ω := by
    intro k
    by_cases ht : (G.stage hB H hnull k).time ω = ⊤
    · exact .of_forall fun t ↦ by rw [ht]; exact WithTop.coe_ne_top
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
      have hne : ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure, t ≠ s :=
        ae_iff.mpr (by simpa using MathFin.ItoIntegralL2.timeMeasure_singleton s)
      filter_upwards [hne] with t h
      rw [← hs]
      exact fun he ↦ h (WithTop.coe_injective he)
  have hpos : ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure, 0 < t := by
    have hne : ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure, t ≠ 0 :=
      ae_iff.mpr (by simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0)
    filter_upwards [hne] with t ht using pos_iff_ne_zero.mpr ht
  filter_upwards [ae_all_iff.mpr hneq, hpos] with t hne hp
  obtain ⟨k, hk, hprev, hnext⟩ := active_stage H hnull hag hp
  have hlt : (t : WithTop ℝ≥0) < (G.stage hB H hnull (k + 1)).time ω :=
    lt_of_le_of_ne hnext (hne (k + 1))
  obtain ⟨h1, h2⟩ := accepted_at_later H hnull hag hk
  rw [show (G.finalStage hB H hnull).mode t ω = (G.stage hB H hnull k).mode t ω from
    stage_mode_eq H hnull hk hnext, stage_mode_piece H hnull k hprev]
  funext a
  unfold residualPulse
  rw [historyPulse_eq_of_accept ((G.finalStage hB H hnull).records H ω a true).property
    (h1 a true) (h2 a true) _ hlt]

end
end MindFormal.GroupsWorld.PrimitiveGroup
