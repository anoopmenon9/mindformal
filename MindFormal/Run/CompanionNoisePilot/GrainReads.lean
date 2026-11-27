import MindFormal.Equations.CompanionNoisePilot.GrainMaps
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section

def fineGrainScore : C(NativeReadState 2 Unit,ℝ) :=
  ⟨fun z ↦ z.val.1 + (z.val.2 0 () - z.val.2 1 ()) / 2,by fun_prop⟩

def coarseGrainScore : C(NativeReadState 2 Unit,ℝ) :=
  ⟨fun z ↦ z.val.1 + 2 * max (z.val.2 0 ()) (-(z.val.2 1 ())),by fun_prop⟩

def fineGrainReads : PhysicalNativeReads 2 2 Unit where
  attention := fineGrainScore
  output := fineGrainScore
  outputs _ := true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 1

def coarseGrainReads : PhysicalNativeReads 1 2 Unit where
  attention := coarseGrainScore
  output := coarseGrainScore
  outputs _ := true
  awarenessBar := 0
  attentionBar := 2
  actionBar := 2

def grainPhysicalLift : C(PhysicalState 1 2 Unit Unit,PhysicalState 2 2 Unit Unit) :=
  ⟨fun s ↦ ⟨grainLift s.val,grainLift_physical s.property⟩,
    (grainLift.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem grain_score (s : PhysicalState 1 2 Unit Unit) (c : Bool) :
    coarseGrainReads.scores c s 0 =
      2 * max (fineGrainReads.scores c (grainPhysicalLift s) 0)
        (fineGrainReads.scores c (grainPhysicalLift s) 1) := by
  cases c <;>
    change mindActivity s.val 0 +
        2 * max (mindValue s.val 0 0 ()) (-mindValue s.val 0 1 ()) =
      2 * max
        ((1 / 2) * mindActivity s.val 0 +
          (1 * mindValue s.val 0 0 () - (-1) * mindValue s.val 0 0 ()) / 2)
        ((1 / 2) * mindActivity s.val 0 +
          ((-1) * mindValue s.val 0 1 () - 1 * mindValue s.val 0 1 ()) / 2)
  all_goals
    rcases le_total (mindValue s.val 0 0 ()) (-mindValue s.val 0 1 ()) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring

theorem fineGrain_qualification (s : PhysicalState 2 2 Unit Unit) (i : Fin 2)
    (c : Bool) :
    0 ≤ fineGrainReads.guards c s i ↔ 1 ≤ fineGrainReads.scores false s i := by
  cases c
  · change (0 : ℝ) ≤ fineGrainReads.scores false s i - 1 ↔
      1 ≤ fineGrainReads.scores false s i
    exact sub_nonneg
  · change 0 ≤ min (mindActivity s.val i - 0)
      (fineGrainReads.scores false s i - 1) ↔ _
    rw [le_min_iff]
    simp only [sub_zero, s.property.1 i, true_and, sub_nonneg]

theorem coarseGrain_qualification (s : PhysicalState 1 2 Unit Unit) (c : Bool) :
    0 ≤ coarseGrainReads.guards c s 0 ↔ 2 ≤ coarseGrainReads.scores false s 0 := by
  cases c
  · change (0 : ℝ) ≤ coarseGrainReads.scores false s 0 - 2 ↔
      2 ≤ coarseGrainReads.scores false s 0
    exact sub_nonneg
  · change 0 ≤ min (mindActivity s.val 0 - 0)
      (coarseGrainReads.scores false s 0 - 2) ↔ _
    rw [le_min_iff]
    simp only [sub_zero, s.property.1 0, true_and, sub_nonneg]

theorem grain_qualification (s : PhysicalState 1 2 Unit Unit) (c : Bool) :
    0 ≤ coarseGrainReads.guards c s 0 ↔
      ∃ i, 0 ≤ fineGrainReads.guards c (grainPhysicalLift s) i := by
  simp only [coarseGrain_qualification, fineGrain_qualification, grain_score]
  rw [Fin.exists_fin_two]
  have he : (2 : ℝ) ≤ 2 * max
      (fineGrainReads.scores false (grainPhysicalLift s) 0)
      (fineGrainReads.scores false (grainPhysicalLift s) 1) ↔
      1 ≤ max (fineGrainReads.scores false (grainPhysicalLift s) 0)
        (fineGrainReads.scores false (grainPhysicalLift s) 1) := by
    constructor <;> intro h <;> linarith
  exact he.trans le_max_iff

end
end MindFormal.CompanionNoisePilot
