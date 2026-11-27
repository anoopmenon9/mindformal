import MindFormal.Run.A930LoadedSources.Restrict
import MindFormal.Run.A674GeneralNoise.Continuation
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! A complete experiment on the sources its members can load. Every member's
amplitude vanishes on the other sources, so their rows are zero, the continuous
integrals agree, and the experiment on the remaining sources is the same path,
push, input, release and records, now against a smaller Brownian family. -/

namespace MindFormal.A930LoadedSources
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The sources some member loads at some argument. -/
def loaded (r : ObservedContinuation μ ℱ A N n V Λ J) : Set J :=
  {j | ∃ b z c, (r.member b).amplitude z c j ≠ 0}

theorem loaded_mem (r : ObservedContinuation μ ℱ A N n V Λ J) {b : A} {z} {c} {j : J}
    (h : (r.member b).amplitude z c j ≠ 0) : j ∈ loaded r :=
  ⟨b, z, c, h⟩

/-- The observed continuation read against the sources in `S`. -/
def restrictObserved (r : ObservedContinuation μ ℱ A N n V Λ J) (S : Set J) :
    ObservedContinuation μ ℱ A N n V Λ S where
  member a := restrictInstance (r.member a) S
  pause_positive := r.pause_positive
  release := r.release
  release_measurable := r.release_measurable
  pulseRemaining := r.pulseRemaining
  pulse_measurable := r.pulse_measurable
  path := r.path
  adapted := r.adapted
  continuous := r.continuous
  physical := r.physical
  push := r.push
  push_adapted := r.push_adapted
  push_continuous := r.push_continuous
  input := r.input
  input_progressive := r.input_progressive
  input_locallyBounded := r.input_locallyBounded
  input_nonnegative := r.input_nonnegative
  input_sensed := r.input_sensed

/-- An original row of a window vanishes at a source no member loads. -/
theorem window_row_zero (r : ObservedContinuation μ ℱ A N n V Λ J) {S : Set J}
    (hS : ∀ b z c j, (r.member b).amplitude z c j ≠ 0 → j ∈ S) {H : ℝ≥0}
    (w : r.EquationWindow hB H) (a : A) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (j : J) (hj : j ∉ S) : w.rows a i j = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hP : MeasurableSet[ℱ.predictable]
      {z : ℝ≥0 × Ω | z.1 ∈ Ioc 0 H → w.rows a i j z = 0} := by
    have he : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | w.rows a i j z = 0} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const
    have hs : {z : ℝ≥0 × Ω | z.1 ∈ Ioc 0 H → w.rows a i j z = 0} =
        (Ioc 0 H ×ˢ univ)ᶜ ∪ {z | w.rows a i j z = 0} := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_prod, mem_univ, and_true]
      tauto
    rw [hs]
    exact (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 H MeasurableSet.univ).compl.union he
  have h1 := ae_predMeasure_of_ae_ae (μ := μ) (T := H) hP (by
    filter_upwards [w.rows_native] with ω hω
    rw [ae_restrict_iff' measurableSet_Ioc] at hω
    filter_upwards [hω] with t ht hmem
    change w.rows a i j (t, ω) = 0
    rw [ht hmem a i j]
    split_ifs
    · by_contra h
      exact hj (hS a _ i j h)
    · rfl)
  filter_upwards [h1, MindFormal.ReflectedOU.pred_time_mem (μ := μ) (ℱ := ℱ) H] with z hz hmem
  exact hz ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩

/-- A native window read against the sources in `S`. -/
def restrictWindow (r : ObservedContinuation μ ℱ A N n V Λ J) (S : Set J)
    [DecidablePred (· ∈ S)] (hS : ∀ b z c j, (r.member b).amplitude z c j ≠ 0 → j ∈ S)
    {H : ℝ≥0} (w : r.EquationWindow hB H) :
    (restrictObserved r S).EquationWindow (restrict_brownian hB S) H where
  time := w.time
  stopping := w.stopping
  time_le := w.time_le
  drift := w.drift
  drift_predictable := w.drift_predictable
  drift_square := w.drift_square
  rows a i := restrictLp S (w.rows a i)
  drift_native := w.drift_native
  rows_native := by
    filter_upwards [w.rows_native] with ω hω
    filter_upwards [hω] with t ht a i j
    exact ht a i j
  equation := by
    filter_upwards [w.equation, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      rowCont_restrict hB S H (w.rows a i) (window_row_zero r hS w a i)] with ω he hr a t ht
    refine (he a t ht).trans ?_
    congr 1
    funext i
    exact (hr a i t).symm

/-- **The experiment on the sources in `S`**, when every member loads only sources in `S`. -/
def restrictExperiment (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (S : Set J) [DecidablePred (· ∈ S)]
    (hS : ∀ b z c j, (E.observed.member b).amplitude z c j ≠ 0 → j ∈ S) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (restrict_brownian hB S) where
  observed := restrictObserved E.observed S
  admitted a := restrictAdmission (E.admitted a) S (fun z c j h ↦ hS a z c j h)
  equations :=
    { window := fun k ↦ restrictWindow E.observed S hS (E.equations.window k)
      coverage := E.equations.coverage }
  normal := { E.normal with }
  receipts := { E.receipts with }

theorem floorOnly_restrict (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (S : Set J) [DecidablePred (· ∈ S)]
    (hS : ∀ b z c j, (E.observed.member b).amplitude z c j ≠ 0 → j ∈ S)
    (floor : A674GeneralNoise.FloorOnly E) :
    A674GeneralNoise.FloorOnly (restrictExperiment E S hS) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

theorem records_restrict (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (S : Set J) [DecidablePred (· ∈ S)]
    (hS : ∀ b z c j, (E.observed.member b).amplitude z c j ≠ 0 → j ∈ S) :
    (restrictExperiment E S hS).observed.records = E.observed.records := rfl

end
end MindFormal.A930LoadedSources
