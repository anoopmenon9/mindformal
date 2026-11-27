import MindFormal.Run.A709HeldConcepts.ScalarPassage
import MindFormal.Tools.ReflectedProcess
import Mathlib.MeasureTheory.Measure.Continuity
set_option linter.style.header false

/-! Removing a state box on the actual complete native continuation.
This is the original-ground nonexplosion step. A Gaussian integral
representation additionally needs the measurable Wiener response map. -/

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def nativeBoxEvent
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (R : ℕ) : Set Ω :=
  {ω | ∀ a, (H : WithTop ℝ≥0) < exitTime (E.observed.path a) R ω}

omit [Countable J] in
/-- Every native finite-horizon event is the increasing limit of its
restrictions before state-box exit. Neither a boundary-zero condition
nor a global second moment is needed. -/
theorem native_box_event_limit
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (S : Set Ω) :
    Tendsto (fun R ↦ μ (S ∩ nativeBoxEvent E H R)) atTop (𝓝 (μ S)) := by
  have hm : Monotone (fun R ↦ S ∩ nativeBoxEvent E H R) := by
    intro R Q hRQ ω hω
    refine ⟨hω.1, fun a ↦ not_le.mp fun hQ ↦ ?_⟩
    obtain ⟨t, ht, hnorm⟩ := (exitTime_le_iff (E.observed.continuous a ω) H).mp hQ
    have hR : exitTime (E.observed.path a) R ω ≤ H :=
      (exitTime_le_iff (E.observed.continuous a ω) H).mpr ⟨t, ht,
        (show ((R : ℝ≥0) : ℝ) ≤ (Q : ℝ≥0) by exact_mod_cast hRQ).trans hnorm⟩
    exact (not_le_of_gt (hω.2 a)) hR
  have he : (⋃ R, S ∩ nativeBoxEvent E H R) = S := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ ↦ inter_subset_left
    · intro ω hω
      have hb : ∀ᶠ R : ℕ in atTop, ∀ a,
          (H : WithTop ℝ≥0) < exitTime (E.observed.path a) R ω :=
        eventually_all.mpr fun a ↦ eventually_lt_exitTime (E.observed.continuous a ω) H
      obtain ⟨R, hR⟩ := hb.exists
      exact mem_iUnion.mpr ⟨R, hω, hR⟩
  simpa only [he, Function.comp_def] using
    (tendsto_measure_iUnion_atTop (μ := μ) hm)

omit [Countable J] in
/-- In particular, the actual native arrival chance has the box-removal
limit, including tangencies. This remains a measure on the original
ground until a jointly measurable Gaussian response is constructed. -/
theorem native_passage_box_limit
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) (bar : ℝ) :
    Tendsto (fun R ↦ μ.real ({ω | ∃ t,
      bar ≤ A699Shared.nativeActivityPath E a i H ω t} ∩ nativeBoxEvent E H R))
      atTop (𝓝 (A709HeldConcepts.nativePassage E a i H bar)) := by
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (native_box_event_limit E H _)

end
end MindFormal.A881NativeLaw
