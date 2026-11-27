import MindFormal.Run.HomogeneousCompletionTime
import MindFormal.Tools.StoppedSelection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A finite menu read at entry: one of the listed native completions,
or an idle interval. The idle length is measurable and bounded by the
deadline, and every selected idle interval has the declared positive
minimum. A fixed participant list is the constant selection below. -/
structure CompletionMenu (S A : Type*) [MeasurableSpace S] (H : ℝ) where
  lists : List (List A)
  choice : S → Option (Fin lists.length)
  choice_measurable : @Measurable S (Option (Fin lists.length)) _ ⊤ choice
  idle : S → ℝ≥0
  idle_measurable : Measurable idle
  idle_le : ∀ x, idle x ≤ H.toNNReal
  minimum : ℝ≥0
  minimum_pos : 0 < minimum
  minimum_le : ∀ x, choice x = none → minimum ≤ idle x

namespace CompletionMenu
variable {S A : Type*} [MeasurableSpace S] {H : ℝ}

/-- The old fixed-list instrument is exactly a constant menu read;
it never selects the unused idle branch, including at a zero deadline. -/
def fixed (participants : List A) : CompletionMenu S A H where
  lists := [participants]
  choice := fun _ ↦ some 0
  choice_measurable := measurable_const
  idle := fun _ ↦ 0
  idle_measurable := measurable_const
  idle_le := fun _ ↦ bot_le
  minimum := 1
  minimum_pos := zero_lt_one
  minimum_le := by intro x hx; contradiction

instance : Coe (List A) (CompletionMenu S A H) := ⟨fixed⟩

end CompletionMenu

namespace CurrentSegmentProgram
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

/-- Elapsed end of the menu choice made by the complete entering state.
Only the selected first-act/deadline completion or idle length is read. -/
def stepDuration (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (menu : CompletionMenu P.State A H) (p : P.State × Source) : ℝ≥0 :=
  match menu.choice p.1 with
  | none => menu.idle p.1
  | some k => P.completionDuration menu.lists[k] p

theorem stepDuration_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (menu : CompletionMenu P.State A H) : Measurable (P.stepDuration menu) := by
  let : MeasurableSpace (Option (Fin menu.lists.length)) := ⊤
  let : MeasurableSingletonClass (Option (Fin menu.lists.length)) := ⟨fun _ ↦ trivial⟩
  let f : (P.State × Source) × Option (Fin menu.lists.length) → ℝ≥0 := fun q ↦
    match q.2 with
    | none => menu.idle q.1.1
    | some k => P.completionDuration menu.lists[k] q.1
  have hf : Measurable f := measurable_from_prod_countable_left (by
    intro k
    cases k with
    | none => exact menu.idle_measurable.comp measurable_fst
    | some k => exact P.completionDuration_measurable menu.lists[k])
  exact hf.comp (measurable_id.prodMk (menu.choice_measurable.comp measurable_fst))

theorem stepDuration_le (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (menu : CompletionMenu P.State A H) (p : P.State × Source) :
    P.stepDuration menu p ≤ H.toNNReal := by
  unfold stepDuration
  cases menu.choice p.1 with
  | none => exact menu.idle_le p.1
  | some k => exact P.completionDuration_le menu.lists[k] p

/-- A constant list read has exactly the previously delivered duration,
with no change to the first-act/deadline calculation. -/
theorem stepDuration_fixed (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (participants : List A) : P.stepDuration (CompletionMenu.fixed participants) =
      P.completionDuration participants := rfl

end CurrentSegmentProgram

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "fresh" => BrownianFiltration.continuousFuture
  (Sum.elim G.brownian W.world.privateSource)

/-- The actual menu-selected end, using original native acts and the
choice and idle length read from the complete actual entering state. -/
def completionTime (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (menu : CompletionMenu (P H).State A (H : ℝ)) (ω : Ω) : ℝ≥0 :=
  match menu.choice (X τ ω) with
  | none => τ ω + menu.idle (X τ ω)
  | some k => (E).completion τ H menu.lists[k] ω

theorem completionTime_bounds (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (menu : CompletionMenu (P H).State A (H : ℝ)) (ω : Ω) :
    τ ω ≤ W.completionTime admission constant complete start τ H menu ω ∧
      W.completionTime admission constant complete start τ H menu ω ≤ τ ω + H := by
  unfold completionTime
  cases menu.choice (X τ ω) with
  | none => exact ⟨le_add_of_nonneg_right (bot_le : 0 ≤ menu.idle (X τ ω)),
      add_le_add le_rfl (by simpa using menu.idle_le (X τ ω))⟩
  | some k => exact admitted_completion_bounds E τ H menu.lists[k] ω

/-- The menu-selected duration is identified on the original own-noise
run by the already proved fixed-list identification, on each finite choice. -/
theorem stepDuration_actual (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (menu : CompletionMenu (P H).State A (H : ℝ)) :
    W.completionTime admission constant complete start τ H menu =ᵐ[G.μ] fun ω ↦
      τ ω + (P H).stepDuration menu (X τ ω, fresh τ ω) := by
  have hh := ae_all_iff.mpr (fun k : Fin menu.lists.length ↦
    W.completionDuration_actual admission constant complete start τ H menu.lists[k])
  filter_upwards [hh] with ω hω
  unfold completionTime CurrentSegmentProgram.stepDuration
  cases menu.choice (X τ ω) with
  | none => rfl
  | some k => exact hω k

/-- The next actual menu end is stopping. Selection is known from the
proved stopped full-state read; the idle end is known at entry, and each
listed completion uses the existing native stopping theorem. -/
theorem completionTime_stopping {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (menu : CompletionMenu (P H).State A (H : ℝ)) :
    IsStoppingTime G.filtration (fun ω ↦
      (W.completionTime admission constant complete start τ H menu ω : WithTop ℝ≥0)) := by
  let : MeasurableSpace (Option (Fin menu.lists.length)) := ⊤
  let : MeasurableSingletonClass (Option (Fin menu.lists.length)) := ⟨fun _ ↦ trivial⟩
  let σ : Option (Fin menu.lists.length) → Ω → WithTop ℝ≥0 := fun k ω ↦
    match k with
    | none => (τ ω + menu.idle (X τ ω) : ℝ≥0)
    | some k => (E).completion τ H menu.lists[k] ω
  have hx := W.currentState_measurable admission constant complete start hτ
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hs (k) : IsStoppingTime G.filtration (σ k) := by
    cases k with
    | none =>
      exact stoppingTime_known G.filtration hτ
        (ht.add (menu.idle_measurable.comp hx)) (fun _ ↦ le_self_add)
    | some k => exact admitted_completion_stopping E hτ H menu.lists[k]
  have hselected := stoppingTime_selected G.filtration hτ σ hs (by
    intro k ω
    cases k with
    | none => exact WithTop.coe_le_coe.mpr le_self_add
    | some k =>
      exact WithTop.coe_le_coe.mpr
        (admitted_completion_bounds E τ H menu.lists[k] ω).1)
    (menu.choice ∘ X τ) (menu.choice_measurable.comp hx)
  convert hselected using 1
  funext ω
  unfold completionTime σ
  simp only [Function.comp_apply]
  cases menu.choice (X τ ω) <;> rfl

/-- Actual successive menu ends, retaining the original run and reading
the same menu anew from its actual complete state at each end. -/
def completionTimes (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (menu : CompletionMenu (P H).State A (H : ℝ)) : ℕ → Ω → ℝ≥0
  | 0 => τ
  | k + 1 => W.completionTime admission constant complete start
      (completionTimes τ H menu k) H menu

/-- Every successive menu end is a stopping time of the original
filtration; no restart or selected-state law is supplied. -/
theorem completionTimes_stopping {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (menu : CompletionMenu (P H).State A (H : ℝ)) (k : ℕ) :
    IsStoppingTime G.filtration (fun ω ↦
      (W.completionTimes admission constant complete start τ H menu k ω : WithTop ℝ≥0)) := by
  induction k with
  | zero => exact hτ
  | succ k ih => exact W.completionTime_stopping admission constant complete start ih H menu

/-- At a constant read the original actual completion time is preserved
definitionally; no new event or changed cut convention is introduced. -/
theorem completionTime_fixed (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A) :
    W.completionTime admission constant complete start τ H
      (CompletionMenu.fixed participants) = (E).completion τ H participants := rfl

/-- The successive constant-read times are the original successive
fixed-list times, so chapter 17 retains its original preparation statements. -/
theorem completionTimes_fixed (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A) (k : ℕ) :
    W.completionTimes admission constant complete start τ H
      (CompletionMenu.fixed participants) k = (E).completionTimes τ H participants k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [completionTimes, AdmittedGroup.completionTimes, W.completionTime_fixed, ih]

end HomogeneousGroupWorld
end
end MindFormal
