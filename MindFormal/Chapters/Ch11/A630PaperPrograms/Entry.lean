import MindFormal.Chapters.Ch11.A630PaperPrograms.Certificates
import MindFormal.Run.A595Paper.History
import MindFormal.Run.SupportHistory

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open A595Paper

variable {Ω Γ : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

structure EnteringState (N n : ℕ) (T Λ : Type*) where
  state : MindState (Fin N) n T Λ
  attention : FiniteActionHistory (Fin N)
  actions : FiniteActionHistory (Fin N)

def enteringState (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (t : ℝ) (k : ℕ) :
    EnteringState N n T Λ :=
  ⟨G.state t, actionPast t (nativeActionHistory (G.native H true)),
    nativePrefixHistory (G.native H false) (k + 1)⟩

def learnedEntry (E : StateExperiment Ω N n T Λ J)
    (initial : Tape Γ) (decode : Fin N → Command Γ) (τ : Ω → ℝ≥0)
    (index : Ω → ℕ) (label : Ω → Fin N) (selectedPaper : Ω → Tape Γ)
    (choice access : Set Ω) (envelope : EnteringState N n T Λ → Prop) : Set Ω :=
  {ω | ω ∈ choice ∧ ω ∈ access ∧
    (((E.supportHistory ω).native E.horizon false).search (index ω)).event =
      some ((τ ω : ℝ), label ω) ∧
    historyState initial decode
      (nativePrefixHistory ((E.supportHistory ω).native E.horizon false) (index ω + 1)) =
        selectedPaper ω ∧
    envelope (enteringState (E.supportHistory ω) E.horizon (τ ω) (index ω))}

/-- 25.12.4, CR11.1. P: one continuing original experiment, an actual
stopping-time entry act and the physical paper fold of all preceding
native commands. The joint entry event pays for learned choice, access,
the selected initial paper and the complete entering state, retaining
relations, values, D4 and both records. H: its printed probability bound
and later complete conditional operation certificates. C: entry and the
whole finite execution have the product lower bound; every certified
entry has the actual selected paper and its unchanged native next release.
No identification of different minds, reset, or teleport of the view is
licensed by a learned label. The numerical old acquisition is not used. -/
@[clause "25.12" 4]
theorem result_25_12_4_L635 (E : StateExperiment Ω N n T Λ J)
    (initial : Tape Γ) (decode : Fin N → Command Γ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (index : Ω → ℕ) (label : Ω → Fin N) (selectedPaper : Ω → Tape Γ)
    (choice access : Set Ω) (envelope : EnteringState N n T Λ → Prop)
    (known : MeasurableSet[hτ.measurableSpace]
      (learnedEntry E initial decode τ index label selectedPaper choice access envelope))
    (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hentry : 1 - ε ≤ E.ground.μ.real
      (learnedEntry E initial decode τ index label selectedPaper choice access envelope))
    (operation : ℕ → Set Ω) (ho : ∀ j, MeasurableSet (operation j))
    (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (cert : ∀ j, 0 < E.ground.μ.real (completePrefix
      (learnedEntry E initial decode τ index label selectedPaper choice access envelope)
        operation j) →
      actualError E.ground.μ
        (learnedEntry E initial decode τ index label selectedPaper choice access envelope)
        operation j ≤ p j) (count : ℕ) :
    MeasurableSet
      (learnedEntry E initial decode τ index label selectedPaper choice access envelope) ∧
    (1 - ε) * (∏ j ∈ Finset.range count, (1 - p j)) ≤
      E.ground.μ.real (completePrefix
        (learnedEntry E initial decode τ index label selectedPaper choice access envelope)
        operation count) ∧
    (∀ ω ∈ learnedEntry E initial decode τ index label selectedPaper choice access envelope,
      historyState initial decode
        (nativePrefixHistory ((E.supportHistory ω).native E.horizon false) (index ω + 1)) =
          selectedPaper ω ∧
      envelope (enteringState (E.supportHistory ω) E.horizon (τ ω) (index ω)) ∧
      ((E.supportHistory ω).native E.horizon false).release (index ω + 1) =
        (τ ω : ℝ) + (E.supportHistory ω).pause false) := by
  let := E.ground.probability
  let entry := learnedEntry E initial decode τ index label selectedPaper choice access envelope
  have he : MeasurableSet entry := hτ.measurableSpace_le _ known
  have bill := complete_error_bill E.ground.μ entry operation he ho ε hε hentry p hp cert count
  have hc := probReal_add_probReal_compl (μ := E.ground.μ)
    (completePrefix_measurable he ho count)
  refine ⟨he, by linarith [bill.1], ?_⟩
  intro ω hω
  exact ⟨hω.2.2.2.1, hω.2.2.2.2,
    ((E.supportHistory ω).native E.horizon false).next_release _ _ _ hω.2.2.1⟩

/-- 25.12.3. P: the joint preparation/access/learned-entry event and
every complete primitive event on the original run. Each primitive event
is the conjunction of its native race and physical write/move/read effect,
including deadline and exit state; the latter may itself be noisy.
H: the printed reachable conditional bounds on these joint events and
the joint entry allowance. C: the complete finite all-correct prefix has
the product bill and capped sum, charging every operation, physical error
and actual entry. Exact prepared paper does not set native errors to zero.
This is a certificate bill, not a terminal-error equality after recovery. -/
@[clause "25.12" 3]
theorem result_25_12_3_L635 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (native paper : ℕ → Set Ω)
    (he : MeasurableSet entry) (hn : ∀ j, MeasurableSet (native j))
    (hw : ∀ j, MeasurableSet (paper j))
    (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) (hentry : 1 - ε ≤ μ.real entry)
    (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (cert : ∀ j, 0 < μ.real (completePrefix entry (fun k ↦ native k ∩ paper k) j) →
      actualError μ entry (fun k ↦ native k ∩ paper k) j ≤ p j) (count : ℕ) :
    μ.real (completePrefix entry (fun k ↦ native k ∩ paper k) count)ᶜ ≤
      1 - (1 - ε) * (∏ j ∈ Finset.range count, (1 - p j)) ∧
    1 - (1 - ε) * (∏ j ∈ Finset.range count, (1 - p j)) ≤
      min 1 (ε + ∑ j ∈ Finset.range count, p j) :=
  complete_error_bill μ entry (fun k ↦ native k ∩ paper k) he
    (fun j ↦ (hn j).inter (hw j)) ε hε hentry p hp cert count

end
end MindFormal.A630PaperPrograms
