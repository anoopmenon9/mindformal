import MindFormal.Example.A678NativeEncounter.WitnessRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter.ReceivedWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

abbrev Experiment := CompleteExperiment (A := A) (N := fun _ ↦ 1)
  (n := fun _ ↦ 2) (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB

/-- Exactly the observer's own initial state, releases, unfinished pulse,
received input and original integrated innovations through H. -/
def received (E : Experiment (A := A) (hB := hB)) (a : A) (H : ℝ≥0) (ω : Ω) :=
  ((E.observed.path a 0 ω, E.observed.release a ω, E.observed.pulseRemaining a ω),
    (fun t : Iic H ↦ E.observed.input t ω a,
      fun t : Iic H ↦ fun c : Coord ↦
        CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω))

structure Constructed (partner : A) (kind reached : Bool) where
  run : PrimitiveGroup.NativeContinuation
    (group (μ := μ) (ℱ := ℱ) partner kind reached) hB
  push : run.Regulator
  experiment : Experiment (A := A) (hB := hB)
  identifies : experiment.observed = push.observed
  floor : A674GeneralNoise.FloorOnly experiment

variable {partner : A}

/-- Equality concerns the entire received record, not a selected statistic.
Original constant rows are identified on the original common Brownian ground. -/
theorem available_equal (P : Constructed (hB := hB) partner false true)
    (Q : Constructed (hB := hB) partner true true)
    (a : A) (H : ℝ≥0) (hH : (H : ℝ) < 2) :
    ∀ᵐ ω ∂μ, received P.experiment a H ω = received Q.experiment a H ω := by
  have innovations (R : Bool) (T : Constructed (hB := hB) partner R true) (c : Coord) :=
    A640SharedReports.coordinate_constant_innovation T.experiment a H c
      ((UnconfinedLearning.mind 1).amplitude (0, 0, 0) c)
      (by intro t ω j; rw [T.identifies]; rfl)
  filter_upwards [reached_record P.run P.push H hH, reached_record Q.run Q.push H hH,
    P.run.initial, Q.run.initial, ae_all_iff.mpr (innovations false P),
    ae_all_iff.mpr (innovations true Q)] with ω hp hq h0 h1 hξ hζ
  have hh : P.push.observed.records H ω partner false =
      Q.push.observed.records H ω partner false := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (hp partner k).trans (hq partner k).symm
  have hu := received_input_equal P.push Q.push H ω hh
  unfold received
  apply Prod.ext
  · rw [P.identifies, Q.identifies]
    apply Prod.ext
    · change P.run.path a 0 ω = Q.run.path a 0 ω
      rw [h0 a, h1 a]
      simp [group]
    · rfl
  · apply Prod.ext
    · funext t
      rw [P.identifies, Q.identifies]
      exact congrFun (hu t t.property) a
    · funext t c
      exact (hξ c t t.property).trans (hζ c t t.property).symm

/-- On the unexposed preparation the changed private threshold makes a
literal native event difference already at entry. No winner is assumed. -/
theorem unexposed_different (P : Constructed (hB := hB) partner false false)
    (Q : Constructed (hB := hB) partner true false) :
    ∀ᵐ ω ∂μ, P.experiment.observed.records 0 ω partner false ≠
      Q.experiment.observed.records 0 ω partner false := by
  filter_upwards [entry_guard P.push, entry_guard Q.push] with ω hp hq
  have hpositive : 0 ≤ Q.push.observed.nativeGuard 0 ω partner false 0 0 := by
    rw [hq 0 partner]
    norm_num
  have he := at_entry Q.push 0 ω partner hpositive
  have hnegative : P.push.observed.nativeGuard 0 ω partner false 0 0 < 0 := by
    rw [hp 0 partner]
    norm_num
  intro hh
  rw [P.identifies, Q.identifies] at hh
  have hslot := congrArg (fun h : {h : FiniteActionHistory (Fin 1) // ChronologicalHistory h} ↦
    h.val.val 0) hh
  rw [P.push.observed.native_record_slot, Q.push.observed.native_record_slot, he] at hslot
  cases hn : (P.push.observed.nativeSearch 0 ω partner false 0).event with
  | none => simp [hn, emptyActionSlot] at hslot
  | some p =>
    simp only [hn, Prod.mk.injEq, Sum.inl.injEq] at hslot
    have ha := (P.push.observed.nativeSearch 0 ω partner false 0).attained p.1 p.2 hn
    rw [hslot.1, hslot.2] at ha
    exact (not_le_of_gt hnegative) ha.2.2

variable [ℱ.IsRightContinuous]

/-- There are such actual admitted witnesses in every finite population
with a designated observer and partner. Extra members are unrestricted in
number. The same construction covers the hidden-setting and unexposed-
branch examples while retaining positive original noise and all writers. -/
theorem witnesses (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (observer partner : A) (distinct : observer ≠ partner) :
    ∃ C : ∀ kind reached, Constructed (hB := hB) partner kind reached,
      (∀ kind reached, ((C kind reached).experiment.observed.member observer).reads =
        (mind false).reads) ∧
      (∀ H : ℝ≥0, (H : ℝ) < 2 → ∀ᵐ ω ∂μ,
        received (C false true).experiment observer H ω =
          received (C true true).experiment observer H ω) ∧
      ∀ᵐ ω ∂μ, (C false false).experiment.observed.records 0 ω partner false ≠
        (C true false).experiment.observed.records 0 ω partner false := by
  have existsC (kind reached : Bool) : Nonempty (Constructed (hB := hB) partner kind reached) := by
    obtain ⟨r, L, E, hi, hf⟩ := construct hB hnull partner kind reached
    exact ⟨⟨r, L, E, hi, hf⟩⟩
  let C := fun kind reached ↦ Classical.choice (existsC kind reached)
  refine ⟨C, ?_, fun H hH ↦ available_equal _ _ observer H hH,
    unexposed_different _ _⟩
  intro kind reached
  rw [(C kind reached).identifies]
  change (mind (if observer = partner then kind else false)).reads = _
  rw [ite_eq_right distinct]

/-- One observer, one partner and any finite number of further members. -/
def Examples : Prop := ∀ m : ℕ,
  ∃ C : ∀ kind reached, Constructed (A := Fin (m + 2)) (hB := hB) 1 kind reached,
    (∀ kind reached, ((C kind reached).experiment.observed.member 0).reads =
      (mind false).reads) ∧
    (∀ H : ℝ≥0, (H : ℝ) < 2 → ∀ᵐ ω ∂μ,
      received (C false true).experiment 0 H ω = received (C true true).experiment 0 H ω) ∧
    ∀ᵐ ω ∂μ, (C false false).experiment.observed.records 0 ω 1 false ≠
      (C true false).experiment.observed.records 0 ω 1 false

theorem examples (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    Examples (hB := hB) := by
  intro m
  exact witnesses hnull (0 : Fin (m + 2)) 1 (by
    intro he
    have := congrArg Fin.val he
    norm_num at this)

end
end MindFormal.A678NativeEncounter.ReceivedWitness
