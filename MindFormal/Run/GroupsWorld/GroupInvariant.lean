import MindFormal.Run.GroupsWorld.GroupClocks
import MindFormal.Run.StateBridge
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Acceptance and termination of the coupled native event recursion.
Only the finite contents, membership and positive clock pauses enter its count;
the original Brownian source set remains countable. -/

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

def Stage.Inv (st : G.Stage hB) (ω : Ω) : Prop :=
  (∀ a c j, SlotFull ((st.hist ω a c).val.val j) →
    (st.hist ω a c).val.val j = (st.records H ω a c).val.val j ∧
      slotTime ((st.hist ω a c).val.val j) ≤ st.time ω) ∧
  (∀ a c j, SlotFull ((st.records H ω a c).val.val j) →
    slotTime ((st.records H ω a c).val.val j) < st.time ω →
      SlotFull ((st.hist ω a c).val.val j))

theorem baseStage_inv (ω : Ω) : (G.baseStage hB hnull).Inv H ω := by
  refine ⟨fun a c j hf ↦ ?_, fun a c j _ hlt ↦ ?_⟩
  · exact absurd hf (by simp [baseStage, stageOfInputs, emptyGroupClocks,
      emptyClocks, emptyHistory, SlotFull, emptyActionSlot])
  · exact absurd hlt (not_lt.mpr zero_le)

theorem Stage.nextHist_val (st : G.Stage hB) (ω : Ω) (a : A) (c : Bool) (j : ℕ) :
    ((st.next H hnull).hist ω a c).val.val j =
      if slotTime ((st.records H ω a c).val.val j) ≤ st.nextTime H ω
      then (st.records H ω a c).val.val j else emptyActionSlot (Fin (N a)) :=
  censorHistory_val _ _ j

theorem Stage.next_inv (st : G.Stage hB) {ω : Ω}
    (hag : ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ st.nextTime H ω →
      (st.next H hnull).state a t ω = st.state a t ω) :
    (st.next H hnull).Inv H ω := by
  refine ⟨fun a c j hf ↦ ?_, fun a c j hf hlt ↦ ?_⟩
  · rw [st.nextHist_val H hnull] at hf ⊢
    split_ifs at hf ⊢ with hle
    · exact ⟨(carriedProcRecords_transfer _ _ _ (G.release a) (st.continuous a)
        ((st.next H hnull).continuous a) H (hag a) c j hf hle).symm, hle⟩
    · exact absurd hf (by simp [SlotFull, emptyActionSlot])
  · have htr : (st.records H ω a c).val.val j =
        ((st.next H hnull).records H ω a c).val.val j :=
      carriedProcRecords_transfer _ _ _ (G.release a) ((st.next H hnull).continuous a)
        (st.continuous a) H (fun t ht ↦ (hag a t ht).symm) c j hf hlt.le
    change slotTime (((st.next H hnull).records H ω a c).val.val j) < st.nextTime H ω at hlt
    rw [st.nextHist_val H hnull, htr, ite_eq_left hlt.le]
    exact hf

omit [ℱ.IsRightContinuous] in
theorem Stage.accepted (st : G.Stage hB) {ω : Ω} (hinv : st.Inv H ω)
    (a : A) (c : Bool) (j : ℕ) (hf : SlotFull ((st.records H ω a c).val.val j))
    (hlt : slotTime ((st.records H ω a c).val.val j) < st.nextTime H ω) :
    SlotFull ((st.hist ω a c).val.val j) := by
  classical
  by_cases h1 : slotTime ((st.records H ω a c).val.val j) < st.time ω
  · exact hinv.2 a c j hf h1
  · by_contra hn
    have hj : j < G.clockCap H :=
      (carriedPathRecord_full_index _ _ _ (G.release a ω) H.property _ c j hf).trans_lt
        (G.lt_clockCap H a c)
    have hfirst : firstNew (G.clockCap H) (st.records H ω a) (st.hist ω a) ≤
        slotTime ((st.records H ω a c).val.val j) := by
      unfold firstNew
      refine (Finset.inf_le (b := (c, j)) (by simp [hj])).trans (le_of_eq ?_)
      exact ite_eq_left ⟨hf, hn⟩
    have hm : st.memberNext H a ω ≤ slotTime ((st.records H ω a c).val.val j) :=
      max_le (not_lt.mp h1) hfirst
    exact absurd hlt (not_lt.mpr ((st.nextTime_le_member H ω a).trans hm))

open Classical in
def Stage.accCount (st : G.Stage hB) (ω : Ω) : ℕ :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range (G.clockCap H))).filter
    (fun acj : A × Bool × ℕ ↦ SlotFull ((st.hist ω acj.1 acj.2.1).val.val acj.2.2)) |>.card

omit [ℱ.IsRightContinuous] in
theorem Stage.accCount_le (st : G.Stage hB) (ω : Ω) :
    st.accCount H ω ≤ Fintype.card A * (2 * G.clockCap H) := by
  classical
  unfold accCount
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Finset.card_product]

omit [ℱ.IsRightContinuous] in
theorem Stage.nextTime_attained (st : G.Stage hB) {ω : Ω}
    (hne : st.nextTime H ω ≠ ⊤) : ∃ a, st.nextTime H ω = st.memberNext H a ω := by
  classical
  have hA : Nonempty A := by
    by_contra hn
    have : IsEmpty A := not_nonempty_iff.mp hn
    exact hne (by simp [nextTime])
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun a ↦ st.memberNext H a ω)
  exact ⟨a, by simpa [nextTime, Finset.inf_eq_iInf] using ha⟩

theorem Stage.accCount_lt (st : G.Stage hB) {ω : Ω} (hinv : st.Inv H ω)
    (hne : st.nextTime H ω ≠ ⊤) : st.accCount H ω < (st.next H hnull).accCount H ω := by
  classical
  unfold accCount
  refine Finset.card_lt_card ⟨fun acj hacj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hacj ⊢
    refine ⟨hacj.1, ?_⟩
    obtain ⟨h1, h2⟩ := hinv.1 acj.1 acj.2.1 acj.2.2 hacj.2
    rw [st.nextHist_val H hnull, ite_eq_left ((h1 ▸ h2).trans (st.le_nextTime H ω))]
    exact h1 ▸ hacj.2
  · obtain ⟨a, ha⟩ := st.nextTime_attained H hne
    have hfn : firstNew (G.clockCap H) (st.records H ω a) (st.hist ω a) ≠ ⊤ := by
      intro ht
      apply hne
      rw [ha]
      change max (st.time ω) (firstNew (G.clockCap H) (st.records H ω a) (st.hist ω a)) = ⊤
      rw [ht, max_eq_right le_top]
    have hs : (Finset.univ ×ˢ Finset.range (G.clockCap H)).Nonempty :=
      ⟨(false, 0), by simp [clockCap]⟩
    obtain ⟨⟨c, j⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf _ hs
      (fun cj : Bool × ℕ ↦
        if SlotFull ((st.records H ω a cj.1).val.val cj.2) ∧
          ¬ SlotFull ((st.hist ω a cj.1).val.val cj.2)
        then slotTime ((st.records H ω a cj.1).val.val cj.2) else ⊤)
    have he : firstNew (G.clockCap H) (st.records H ω a) (st.hist ω a) = _ := heq
    simp only at he
    split_ifs at he with hcj
    · have hle : slotTime ((st.records H ω a c).val.val j) ≤ st.nextTime H ω := by
        rw [ha]
        change _ ≤ max (st.time ω) (firstNew (G.clockCap H) (st.records H ω a) (st.hist ω a))
        rw [he]
        exact le_max_right _ _
      have hnew : (a, c, j) ∈
          (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range (G.clockCap H))).filter
            (fun acj : A × Bool × ℕ ↦
              SlotFull (((st.next H hnull).hist ω acj.1 acj.2.1).val.val acj.2.2)) := by
        simp only [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, hmem⟩, ?_⟩
        rw [st.nextHist_val H hnull, ite_eq_left hle]
        exact hcj.1
      have hold := hsub hnew
      simp only [Finset.mem_filter] at hold
      exact hcj.2 hold.2
    · exact hfn he

variable (G hB)

def stage : ℕ → G.Stage hB
  | 0 => G.baseStage hB hnull
  | k + 1 => (stage k).next H hnull

def stageBound : ℕ := Fintype.card A * (2 * G.clockCap H) + 1

def finalStage : G.Stage hB := G.stage hB H hnull (G.stageBound H)

theorem stage_time_mono {k m : ℕ} (hkm : k ≤ m) (ω : Ω) :
    (G.stage hB H hnull k).time ω ≤ (G.stage hB H hnull m).time ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans ((G.stage hB H hnull m).le_nextTime H ω)

theorem ae_agree : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω :=
  ae_all_iff.mpr fun k ↦ (G.stage hB H hnull k).next_agree H hnull

variable {G hB}

theorem stage_inv {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    (k : ℕ) : (G.stage hB H hnull k).Inv H ω := by
  cases k with
  | zero => exact baseStage_inv (G := G) (hB := hB) H hnull ω
  | succ k => exact (G.stage hB H hnull k).next_inv H hnull (hag k)

theorem stage_state_eq {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω)
    {k m : ℕ} (hkm : k + 1 ≤ m) : ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull m).state a t ω = (G.stage hB H hnull k).state a t ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact hag k
  | succ m _ ih =>
    intro a t ht
    rw [hag m a t (ht.trans (G.stage_time_mono hB H hnull (by omega) ω)), ih a t ht]

theorem finalStage_time {ω : Ω} (hag : ∀ k : ℕ, ∀ a (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ (G.stage hB H hnull (k + 1)).time ω →
      (G.stage hB H hnull (k + 1)).state a t ω = (G.stage hB H hnull k).state a t ω) :
    (G.finalStage hB H hnull).time ω = ⊤ := by
  by_contra hne
  have hall : ∀ k < G.stageBound H, (G.stage hB H hnull k).nextTime H ω ≠ ⊤ := by
    intro k hk ht
    have hm := G.stage_time_mono hB H hnull (show k + 1 ≤ G.stageBound H by omega) ω
    change (G.stage hB H hnull k).nextTime H ω ≤ _ at hm
    rw [ht] at hm
    exact hne (top_le_iff.mp hm)
  have hcount : ∀ k ≤ G.stageBound H, k ≤ (G.stage hB H hnull k).accCount H ω := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (by omega)).trans_lt
        ((G.stage hB H hnull k).accCount_lt H hnull (stage_inv H hnull hag k) (hall k (by omega)))
  have hb := (hcount (G.stageBound H) le_rfl).trans
    ((G.stage hB H hnull (G.stageBound H)).accCount_le H ω)
  simp [stageBound] at hb

end
end MindFormal.GroupsWorld.PrimitiveGroup
