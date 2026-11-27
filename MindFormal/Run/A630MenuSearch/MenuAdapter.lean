import MindFormal.Run.A595Finite.Template
import MindFormal.Tools.A630MenuSearch.DeclaredMenu
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- One source-specific F1 menu/read adapter. The value/order/aspiration
benchmark is independent data. Read margins use the complete pool and
writing bill. Response records use F1's ALL-rival/release margins, and the
empty-acceptance case has its own full no-action guard bound. -/
structure MenuAdapter (T : A595Finite.Template E a H) (M : ℕ) where
  declared : DeclaredMenu M
  label : Fin M ↪ Fin (N a)
  menu : A595Finite.Menu T.comparison (Fin M) {k : Fin M // declared.first = some k}
  content : ∀ m, menu.content m = label (declared.order m)
  level : ℝ
  accepted : ∀ m, declared.aspiration m ≤ declared.value (declared.order m) →
    level+menu.error m ≤ menu.reference m
  rejected : ∀ m, declared.value (declared.order m) < declared.aspiration m →
    menu.reference m+menu.error m < level
  clock : ∀ k, (menu.answer k).clock = false
  slot : ∀ k, (menu.answer k).slot = 0
  winner : ∀ k, (menu.answer k).winner = label k.val
  quietBounds : A595Finite.RaceBounds T.comparison false
  empty : declared.first = none → ∀ ω ∈ T.parameters.stream,
    ∀ t ∈ Icc (E.observed.nativeRelease H ω a false 0) (H : ℝ), ∀ i,
      quietBounds.guard t i < -quietBounds.guardError t i

namespace MenuAdapter
variable {T : A595Finite.Template E a H} {M : ℕ} (D : MenuAdapter T M)

def Agreement (ω : Ω) : Prop :=
  (∀ m, D.level ≤ D.menu.actual ω m ↔
    D.declared.aspiration m ≤ D.declared.value (D.declared.order m)) ∧
  (∀ k, D.declared.first = some k → ∃ t,
    (E.observed.records H ω a false).val.val 0 = (t, Sum.inl (D.label k))) ∧
  (D.declared.first = none →
    (E.observed.records H ω a false).val.val 0 = emptyActionSlot (Fin (N a)))

/-- Declared inspections and native responses share exactly one installed
F1 event. There is no supplied actual response or probability enclosure. -/
theorem event [Finite J] :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ D.menu.Success ω ∧ D.Agreement ω := by
  obtain ⟨good, hm, hp, he⟩ := T.menu_event D.menu
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  obtain ⟨hc, hs⟩ := he ω hω
  refine ⟨hc, hs, ?_, ?_, ?_⟩
  · intro m
    have hh := abs_le.mp (hs.reads m)
    constructor
    · intro h
      by_contra hn
      have hr := D.rejected m (lt_of_not_ge hn)
      linarith [hh.2]
    · intro h
      have ha := D.accepted m h
      linarith [hh.1]
  · intro k hk
    obtain ⟨t, _, ht⟩ := hs.native ⟨k,hk⟩
    refine ⟨t, ?_⟩
    simpa only [D.clock, D.slot, D.winner] using ht
  · intro hn
    exact hc.native_defers D.quietBounds 0 (D.empty hn ω hc.stream)
end MenuAdapter
end
end MindFormal.A630MenuSearch
