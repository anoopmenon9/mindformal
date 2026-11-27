import MindFormal.Run.A641Awareness.GazeHorizon

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem gazeSlots_mono {S T : ℝ≥0} (hST : S ≤ T) (a : A) (ω : Ω)
    (gaze : Set (Fin (N a))) : gazeSlots E S a ω gaze ⊆ gazeSlots E T a ω gaze := by
  rintro k ⟨t,i,he,hi⟩
  exact ⟨t,i,(native_event_horizon E hST a ω k t i
    ((GivenHistoryRecords.search E.observed S a ω k).attained t i he).2.1).mp he,hi⟩

theorem actCountCap_mono {S T : ℝ≥0} (hST : S ≤ T) (a : A) :
    actCountCap E S a ≤ actCountCap E T a := by
  unfold actCountCap
  gcongr
  exact (E.observed.pause_positive a false).le

/-- The endpoint is part of the actual trial protocol; in particular it may
be the native correct-selection time. Counts stop there, even if the mind
continues to produce gaze acts afterwards. -/
def trialGazeCount (H : ℝ≥0) (stop : Ω → ℝ≥0) (a : A)
    (gaze : Set (Fin (N a))) (ω : Ω) : ℝ := gazeCount E (min H (stop ω)) a gaze ω

def trialTotalGazeCount (stop : Ω → ℝ≥0) (a : A)
    (gaze : Set (Fin (N a))) (ω : Ω) : ℝ := gazeCount E (stop ω) a gaze ω

def trialPostGazeCount (H : ℝ≥0) (stop : Ω → ℝ≥0) (a : A)
    (gaze : Set (Fin (N a))) (ω : Ω) : ℝ :=
  ((gazeSlots E (stop ω) a ω gaze).ncard-
    (gazeSlots E (min H (stop ω)) a ω gaze).ncard : ℕ)

theorem trialGazeCount_decomposition (H : ℝ≥0) (stop : Ω → ℝ≥0) (a : A)
    (gaze : Set (Fin (N a))) (ω : Ω) :
    trialTotalGazeCount E stop a gaze ω =
      trialGazeCount E H stop a gaze ω+trialPostGazeCount E H stop a gaze ω := by
  have hle := Set.ncard_le_ncard (gazeSlots_mono E (min_le_right H (stop ω)) a ω gaze)
    (gazeSlots_finite E (stop ω) a ω gaze).1
  dsimp only [trialTotalGazeCount,trialGazeCount,gazeCount,trialPostGazeCount]
  exact_mod_cast (Nat.add_sub_of_le hle).symm

end
end MindFormal.A641Awareness
