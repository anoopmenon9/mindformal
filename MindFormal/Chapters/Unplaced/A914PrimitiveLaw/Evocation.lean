import MindFormal.Run.A914PrimitiveLaw.Arrival
import MindFormal.Run.A914PrimitiveLaw.Product
import MindFormal.Run.A914PrimitiveLaw.Lift
import MindFormal.Run.CompanionSearch.Evocation
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! 10.13.1: directed by-deadline evocation is exactly a positive difference
of causal arrival-probability increments, each term the exact canonical
Gaussian functional of its own complete cue experiment. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld CompanionSearch
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem admissible_of_input (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) hB) {u : ℝ≥0 → GroupInput A N} (hin : ∀ t ω, E.observed.input t ω = u t) :
    A784CutWellPosed.Admissible (fun a ↦ (E.observed.member a).sensed) u := by
  obtain ⟨ω₀, hω₀⟩ := E.observed.input_locallyBounded.exists
  refine ⟨A784CutWellPosed.measurable_of_horizons fun k ↦ ?_, fun H ↦ ?_, fun t ↦ ?_,
    fun t a i hi ↦ ?_⟩
  · have hp := (E.observed.input_progressive k).measurable
    have he : (fun p : Iic (k : ℝ≥0) × Ω ↦ E.observed.input p.1 p.2) = fun p ↦ u p.1 :=
      funext fun p ↦ hin _ _
    rw [he] at hp
    exact hp.comp (measurable_id.prodMk (measurable_const (a := ω₀)))
  · obtain ⟨U, hU⟩ := hω₀ H
    exact ⟨max U 0, le_max_right _ _, fun t ht ↦ (hin t ω₀ ▸ hU t ht).trans (le_max_left _ _)⟩
  · exact hin t ω₀ ▸ E.observed.input_nonnegative t ω₀
  · exact hin t ω₀ ▸ E.observed.input_sensed t ω₀ a i hi

/-- The presentation of an action-independent view: its input whatever the acts. -/
def viewPresentation (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {u : ℝ≥0 → GroupInput A N} (hin : ∀ t ω, E.observed.input t ω = u t) :
    Presentation A N (fun a ↦ (E.observed.member a).sensed) Unit where
  emit t _ _ := u t
  joint := (admissible_of_input E hin).measurable.comp measurable_fst
  bound _ _ H := (admissible_of_input E hin).bounded H
  nonnegative t _ _ := (admissible_of_input E hin).nonnegative t
  off_sensed t _ _ a i hi := (admissible_of_input E hin).off_sensed t a i hi

theorem viewPresented (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {u : ℝ≥0 → GroupInput A N} (hin : ∀ t ω, E.observed.input t ω = u t)
    (floor : A674GeneralNoise.FloorOnly E) :
    Presented E.observed.member E (viewPresentation E hin) (fun _ ↦ ()) :=
  ⟨fun _ ↦ rfl, floor, measurable_const, .of_forall fun ω _ t _ ↦ hin t ω⟩

variable {Z : Type*} (P : CausalEvocation (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
  (hB := hB) Z) (floor : ∀ k, A674GeneralNoise.FloorOnly (P.experiment k))

theorem lift_test_input (k : Fin 3) (t : ℝ≥0) (ω : NullMeasurableSpace Ω μ) :
    (lift (P.experiment k)).observed.input t ω = P.preparation.inputMap t (P.view k) :=
  P.preparation.test_input k t ω

include floor in
theorem cuePresented (k : Fin 3) :
    Presented (P.experiment k).observed.member (lift (P.experiment k))
      (viewPresentation (lift (P.experiment k)) (lift_test_input P k)) (fun _ ↦ ()) :=
  viewPresented (lift (P.experiment k)) (lift_test_input P k) (floorOnly_lift _ (floor k))

/-- The joint law of a cue experiment's primitives: its entering information and its original
source paths, under the completed law of its ground. -/
abbrev cueLaw (k : Fin 3) := primLaw μ.completion (lift (P.experiment k)) (fun _ ↦ ())

/-- The canonical run of a cue experiment: a function of its members, its view and the
joint law of its entering information and original sources. -/
def cueRun (k : Fin 3) :=
  canonRun (P.experiment k).observed.member (P.experiment k).admitted
    (viewPresentation (lift (P.experiment k)) (lift_test_input P k)) (cueLaw P k)
    (primLaw_brownian aug_null (cuePresented P floor k).zeta)
    (primLaw_physical aug_null (cuePresented P floor k).zeta)

/-- A canonical by-deadline arrival chance. -/
def cueChance (k : Fin 3) (c : Fin (N P.member)) : ℝ :=
  A709HeldConcepts.nativePassage (cueRun P floor k) P.member c P.deadline P.bar

/-- 10.13 clause 1. Every admitted mind of EQUATIONS (finitely many original sources, the
activity floor only, unbounded relations and values, both writers, native IV and V) with
three complete cue experiments (background, cue for `j`, cue for `i`) from matched
preparations under action-independent presentations, on any ground. The law of each
experiment's primitives is the product of the law of its entering information and the law
of the original source paths. Each experiment is, almost surely, its canonical run, the
constructed native run of its members and view on the canonical ground of that law, read at
its own primitives. Each of CC4.1's four terms is that run's exact arrival chance (CC1.G2),
the limit over growing state boxes of the chance of arriving before leaving the box. One
concept evokes the other more than the reverse at the deadline exactly when the four-term
difference of these canonical chances is positive. -/
@[clause "10.13" 1]
theorem result_10_13_1_L914 :
    (∀ k, cueLaw P k = (μ.completion.map fun ω ↦
        (primitives (lift (P.experiment k)) (fun _ ↦ ()) ω).1).prod
      (μ.completion.map fun ω ↦ (primitives (lift (P.experiment k)) (fun _ ↦ ()) ω).2)) ∧
    (∀ k, ∀ᵐ ω ∂μ.completion, ∀ a t, (P.experiment k).observed.path a t ω =
      (cueRun P floor k).observed.path a t
        (toCanon (cueLaw P k) (primitives (lift (P.experiment k)) (fun _ ↦ ())) ω)) ∧
    (∀ k c, A709HeldConcepts.nativePassage (P.experiment k) P.member c P.deadline P.bar =
      cueChance P floor k c) ∧
    (∀ k c, Tendsto (fun R ↦ (cueLaw P k).completion.real
      ({p | ∃ t, P.bar ≤ A699Shared.nativeActivityPath (cueRun P floor k) P.member c
          P.deadline p t} ∩ A881NativeLaw.nativeBoxEvent (cueRun P floor k) P.deadline R))
      atTop (𝓝 (cueChance P floor k c))) ∧
    (P.forward - P.reverse = cueChance P floor 1 P.i - cueChance P floor 0 P.i -
      cueChance P floor 2 P.j + cueChance P floor 0 P.j) ∧
    (P.reverse < P.forward ↔ 0 < cueChance P floor 1 P.i - cueChance P floor 0 P.i -
      cueChance P floor 2 P.j + cueChance P floor 0 P.j) := by
  have hch : ∀ k c, A709HeldConcepts.nativePassage (P.experiment k) P.member c P.deadline P.bar =
      cueChance P floor k c := fun k c ↦ by
    rw [← nativePassage_lift]
    exact nativePassage_canon aug_null _ (P.experiment k).admitted (cuePresented P floor k)
      P.member c P.deadline P.bar
  have hdiff : P.forward - P.reverse = cueChance P floor 1 P.i - cueChance P floor 0 P.i -
      cueChance P floor 2 P.j + cueChance P floor 0 P.j := by
    simp only [CausalEvocation.forward, CausalEvocation.reverse, hch]
    ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, hch, fun k c ↦ ?_, hdiff, ?_⟩
  · exact primLaw_eq_prod aug_null (cuePresented P floor k).zeta
  · exact (path_eq_canonRun _ (P.experiment k).admitted _ aug_null (cuePresented P floor k)).mono
      fun _ h ↦ h.1
  · exact canon_box_limit aug_null _ (P.experiment k).admitted (cuePresented P floor k) P.member
      c P.deadline P.bar
  · rw [← sub_pos, hdiff]

end
end MindFormal.A914PrimitiveLaw
