import MindFormal.Run.GivenHistoryRecords.Native
import MindFormal.Tools.A641Awareness.Population

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def gazeSlots (H : ℝ≥0) (a : A) (ω : Ω) (gaze : Set (Fin (N a))) : Set ℕ :=
  {k | ∃ t i,(GivenHistoryRecords.search E.observed H a ω k).event=some (t,i) ∧ i ∈ gaze}

def gazeCount (H : ℝ≥0) (a : A) (gaze : Set (Fin (N a))) (ω : Ω) : ℝ :=
  (gazeSlots E H a ω gaze).ncard

def actCountCap (H : ℝ≥0) (a : A) : ℕ := 1+⌊(H:ℝ)/(E.observed.member a).pause false⌋₊

theorem gazeSlots_finite (H : ℝ≥0) (a : A) (ω : Ω) (gaze : Set (Fin (N a))) :
    (gazeSlots E H a ω gaze).Finite ∧
      gazeCount E H a gaze ω ≤ actCountCap E H a := by
  have hfull := native_schedule_finite_count (GivenHistoryRecords.schedule E.observed H a ω)
  have hs : gazeSlots E H a ω gaze ⊆
      {k | ((GivenHistoryRecords.schedule E.observed H a ω).search k).event ≠ none} := by
    rintro k ⟨t,i,he,hi⟩
    change ((GivenHistoryRecords.search E.observed H a ω k).event ≠ none)
    rw [he]
    simp
  refine ⟨hfull.1.subset hs,?_⟩
  have hcard := (Set.ncard_le_ncard hs hfull.1).trans hfull.2
  dsimp only [gazeCount,actCountCap]
  exact_mod_cast hcard

def allGazeSlots (a : A) (ω : Ω) (gaze : Set (Fin (N a))) : Set ℕ :=
  {k | ∃ H : ℝ≥0,k ∈ gazeSlots E H a ω gaze}
def totalGazeCount (a : A) (gaze : Set (Fin (N a))) (ω : Ω) : ℝ :=
  (allGazeSlots E a ω gaze).ncard
def postGazeCount (H : ℝ≥0) (a : A) (gaze : Set (Fin (N a))) (ω : Ω) : ℝ :=
  ((allGazeSlots E a ω gaze).ncard-(gazeSlots E H a ω gaze).ncard : ℕ)

theorem gazeCount_decomposition (H : ℝ≥0) (a : A) (gaze : Set (Fin (N a))) (ω : Ω)
    (hf : (allGazeSlots E a ω gaze).Finite) :
    totalGazeCount E a gaze ω=gazeCount E H a gaze ω+postGazeCount E H a gaze ω := by
  have hle : (gazeSlots E H a ω gaze).ncard ≤ (allGazeSlots E a ω gaze).ncard :=
    Set.ncard_le_ncard (fun k hk ↦ ⟨H,hk⟩) hf
  dsimp only [totalGazeCount,gazeCount,postGazeCount]
  exact_mod_cast (Nat.add_sub_of_le hle).symm

def correctTimes (a : A) (ω : Ω) (correct : Fin (N a)) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ H : ℝ≥0,∃ k,
    (GivenHistoryRecords.search E.observed H a ω k).event=some (t,correct)}
def identification (a : A) (correct : Fin (N a)) (ω : Ω) : ℝ :=
  sInf (correctTimes E a ω correct)

theorem identification_nonneg (a : A) (correct : Fin (N a)) (ω : Ω)
    (he : (correctTimes E a ω correct).Nonempty) : 0 ≤ identification E a correct ω :=
  le_csInf he (fun _ ht ↦ ht.1)

end
end MindFormal.A641Awareness
