import MindFormal.Example.PageBankProbability
set_option linter.style.header false

/-! The noisy-interface certificates contain the loading event, stopped
states and preceding innovation certificates. They contain no agreement event. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- The next entering region includes qualification for the preceding ideal bit.
Every correct label qualifies, and every wrong label is excluded. -/
def releaseRegion {M n : ℕ} (P : Program M n) (k : ℕ) :
    Set (PhysicalState 3 2 Unit Unit) := {z |
  z ∈ boundsRegion (relationScale k) ∧
  ∀ j : Fin n, j.val + 1 = k →
    (∀ i, correct (idealMarks P j (P.gates j).1)
      (idealMarks P j (P.gates j).2.1) i →
      (3 / 10 : ℝ) ≤ PageFamily.score (1 / 1000)
        (mindActivity z.val i, mindValue z.val i)) ∧
    ∀ i, ¬ correct (idealMarks P j (P.gates j).1)
      (idealMarks P j (P.gates j).2.1) i →
      PageFamily.score (1 / 1000) (mindActivity z.val i, mindValue z.val i) < 3 / 10}

theorem releaseRegion_measurable {M n : ℕ} (P : Program M n) (k : ℕ) :
    MeasurableSet (releaseRegion P k) := by
  have hm (i : Fin 3) : Measurable (fun z : PhysicalState 3 2 Unit Unit ↦
      PageFamily.score (1 / 1000) (mindActivity z.val i, mindValue z.val i)) :=
    (PageFamily.score_regular (1 / 1000)).continuous.measurable.comp
      (measurable_subtype_coe.comp (physicalReadState i).continuous.measurable)
  unfold releaseRegion
  simp only [ofPred_and, ofPred_forall]
  apply (boundsRegion_measurable (relationScale k)).inter
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (hm i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hm i) measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G)

local notation "bank" => experimentWorld P s hs G hG H W
local notation "clock" => blockClock P s hs G hG H W

/-- The original twelve-row excursion from the actual stopping start. -/
def blockExcursion (k : ℕ) : Set Ω :=
  (bank).ownExcursion billedRow (fun _ ↦ 1 / 1000) (clock k) (1 / 5)

/-- Full-state membership at the actual next release. -/
def releaseReady (k : ℕ) : Set Ω := {ω |
  ((bank).supportHistory ω).path (clock k ω) ∈ releaseRegion P k}

/-- Exactly K, the header certificate, every preceding entering state and
every preceding no-excursion certificate. No presentation event is included. -/
def certificates (K : Set Ω) : ℕ → Set Ω
  | 0 => K ∩ headerReady P s hs G hG H W
  | k + 1 => certificates K k ∩ releaseReady P s hs G hG H W (k + 1) ∩
      (blockExcursion P s hs G hG H W k)ᶜ

theorem clock_mono {j k : ℕ} (hjk : j ≤ k) (ω : Ω) : clock j ω ≤ clock k ω := by
  dsimp only [blockClock]
  gcongr

theorem block_horizon (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H)
    {k : ℕ} (hk : k < n) : ∀ᵐ ω ∂G.μ, clock k ω + 1 / 5 ≤ (bank).horizon := by
  apply Eventually.of_forall
  intro ω
  change clock k ω + 1 / 5 ≤ H
  rw [← blockClock_succ]
  refine (blockClock_bound P s hs G hG H W (k + 1) ω).trans ?_
  have hh : (1 / 100 : ℝ≥0) + n * (1 / 5) ≤ H := by exact_mod_cast hH
  refine le_trans ?_ hh
  gcongr
  exact_mod_cast (show k + 1 ≤ n by omega)

theorem releaseReady_known (k : ℕ) :
    MeasurableSet[(blockClock_stopping P s hs G hG H W k).measurableSpace]
      (releaseReady P s hs G hG H W k) :=
  (releaseRegion_measurable P k).preimage (block_state_measurable P s hs G hG H W k)

/-- All conditioning certificates are known at the block's start. K's
time-zero measurability is the application's sole event-with-time hold. -/
theorem certificates_known (K : Set Ω) (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) : ∀ k ≤ n,
    MeasurableSet[(blockClock_stopping P s hs G hG H W k).measurableSpace]
      (certificates P s hs G hG H W K k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hm := (blockClock_stopping P s hs G hG H W 0).le_measurableSpace_of_const_le
      (fun _ ↦ bot_le) _ hK
    have hh := (headerClock_stopping P s hs G hG H W).measurableSpace_mono
      (blockClock_stopping P s hs G hG H W 0) (fun ω ↦ by
        simp only [blockClock, Nat.cast_zero, zero_mul, add_zero, le_refl])
    exact hm.inter (hh _ (headerReady_known P s hs G hG H W))
  | succ k ih =>
    intro hk
    have hp := ih (by omega)
    have hm := (blockClock_stopping P s hs G hG H W k).measurableSpace_mono
      (blockClock_stopping P s hs G hG H W (k + 1)) (fun ω ↦
        WithTop.coe_le_coe.mpr (clock_mono P s hs G hG H W (by omega) ω))
    have he := (bank).ownExcursion_adapted (PageFamily.constantNoise (parameters s hs))
      billedRow (fun _ ↦ 1 / 1000) (blockClock_stopping P s hs G hG H W k)
      (1 / 5) (block_horizon P s hs G hG H W hH (by omega))
    have hn := (isStoppingTime_add_const (blockClock_stopping P s hs G hG H W k)
      (1 / 5)).measurableSpace_mono (blockClock_stopping P s hs G hG H W (k + 1))
      (fun ω ↦ by simp only [← WithTop.coe_add, blockClock_succ, le_refl])
    exact ((hm _ hp).inter (releaseReady_known P s hs G hG H W (k + 1))).inter
      (hn _ he.compl)

/-- Passing a certificate retains every earlier certificate. -/
theorem certificates_antitone (K : Set Ω) :
    Antitone (certificates P s hs G hG H W K) := by
  apply antitone_nat_of_succ_le
  intro k ω hω
  exact hω.1.1

/-- State certificates alone determine the original native action prefix.
No earlier agreement is required or inferred. -/
theorem certificates_native (K : Set Ω) {k : ℕ} (hk : k ≤ n) {ω : Ω}
    (hc : ω ∈ certificates P s hs G hG H W K k)
    (B : ℝ≥0) (hB : clock k ω ≤ B) :
    ((((bank).supportHistory ω).native B false).search 0).event =
      some ((clock 0 ω : ℝ), 2) ∧
    ∀ j : Fin n, j.val < k → ∃ i,
      ((((bank).supportHistory ω).native B false).search (j.val + 1)).event =
        some ((clock (j.val + 1) ω : ℝ), i) ∧
      correct (idealMarks P j (P.gates j).1) (idealMarks P j (P.gates j).2.1) i := by
  induction k with
  | zero =>
    refine ⟨?_, fun j hj ↦ by omega⟩
    simpa only [blockClock, Nat.cast_zero, zero_mul, add_zero] using
      (headerReady_native P s hs G hG H W ω hc.2 B
        (by simpa only [blockClock, Nat.cast_zero, zero_mul, add_zero] using hB)).1
  | succ k ih =>
    have hp := ih (by omega) hc.1.1
      ((clock_mono P s hs G hG H W (Nat.le_succ k) ω).trans hB)
    let j : Fin n := ⟨k, by omega⟩
    let S := ((bank).supportHistory ω).native B false
    have hcur : ∃ i, (S.search k).event = some ((clock k ω : ℝ), i) := by
      by_cases hz : k = 0
      · subst k
        exact ⟨2, hp.1⟩
      · let l : Fin n := ⟨k - 1, by omega⟩
        obtain ⟨i, hi, _⟩ := hp.2 l (by dsimp [l]; omega)
        have hl : l.val + 1 = k := by dsimp [l]; omega
        change (S.search (l.val + 1)).event = some ((clock (l.val + 1) ω : ℝ), i) at hi
        rw [hl] at hi
        exact ⟨i, hi⟩
    obtain ⟨i₀, he⟩ := hcur
    have hr : S.release (k + 1) = (clock (k + 1) ω : ℝ) := by
      rw [S.next_release k _ i₀ he, blockClock_succ]
      rfl
    have hz := hc.1.2.2 j rfl
    have hnext := native_release_in_set (S.search (k + 1))
      {i | correct (idealMarks P j (P.gates j).1) (idealMarks P j (P.gates j).2.1) i}
      (by rw [hr]; exact hB) (by
        obtain ⟨i, hi⟩ := correct_exists (idealMarks P j (P.gates j).1)
          (idealMarks P j (P.gates j).2.1)
        refine ⟨i, hi, ?_⟩
        rw [hr]
        change 0 ≤ PageFamily.score (1 / 1000)
          (mindActivity _ i, mindValue _ i) - (3 / 10 : ℝ)
        simpa only [PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
          Real.toNNReal_coe] using sub_nonneg.mpr (hz.1 i hi)) (by
          intro i hi
          rw [hr]
          change PageFamily.score (1 / 1000)
            (mindActivity _ i, mindValue _ i) - (3 / 10 : ℝ) < 0
          simpa only [PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
            Real.toNNReal_coe] using sub_neg.mpr (hz.2 i hi))
    obtain ⟨i, hi, hei⟩ := hnext
    simp only [hr] at hei
    refine ⟨hp.1, ?_⟩
    intro l hl
    by_cases hlk : l.val < k
    · exact hp.2 l hlk
    · have hlj : l = j := Fin.ext (by dsimp [j]; omega)
      subst l
      exact ⟨i, hei, hi⟩

end
end MindFormal.PageBank.InWorld
