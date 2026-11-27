import MindFormal.Run.A617Market.Occupation
import MindFormal.Run.A641Practice.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- EQUATIONS' sole physical boundary: zero activity. Signed W and v
have neither a lower nor an upper regulator. Stops are not boundaries. -/
def PhysicalRange : Prop := ∀ a c,
  (E.normal.range a).lower c = (if mindFloor c then some 0 else none) ∧
  (E.normal.range a).upper c = none

def completeGain (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).gain (fun v b ↦
    |assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
      (E.observed.path a t ω) v b|)

def completeBracket (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  fullRelationBracket (E.observed.member a).drift (E.observed.input t ω a)
    (E.observed.rawMode t ω a) (E.observed.path a t ω) i j

def completeLesson (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  fullValueLesson (E.observed.member a).drift (E.observed.input t ω a)
    (E.observed.path a t ω) i b v

omit [Finite J] in
theorem complete_relation_product (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inl (i,j)) = completeGain E a t ω*completeBracket E a i j t ω := by
  dsimp only [writer, completeGain, completeBracket, fullRelationBracket,
    assembledDrift, Sum.elim_inl, EquationInstance.drift]
  ring

omit [Finite J] in
theorem complete_value_product (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inr (.inr (.inl (i,b,v)))) =
      (E.observed.member a).η b*completeLesson E a i b v t ω := by
  dsimp only [writer, completeLesson, fullValueLesson, assembledDrift,
    Sum.elim_inr, Sum.elim_inl, EquationInstance.drift]
  ring

omit [Finite J] in
/-- Corrected product balance in elapsed-time occupation. The innovation
expectation remains present, including at random encounter durations. -/
theorem relation_occupation (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (hphysical : PhysicalRange E) (h : StationaryCoordinate E τ a (.inl (i,j))) :
    occupation (μ := μ) τ (fun t ω ↦ completeGain E a t ω*completeBracket E a i j t ω)+
      innovationRate E τ a (.inl (i,j)) = 0 := by
  have hb := occupation_balance E τ a (.inl (i,j)) h.initial h.drift h.push h.innovation h.law
  have hp := pushRate_absent E τ a (.inl (i,j)) (hphysical a (.inl (i,j))).1
    (hphysical a (.inl (i,j))).2
  rw [hp, add_zero] at hb
  simpa only [complete_relation_product] using hb

omit [Finite J] in
theorem value_occupation (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (hphysical : PhysicalRange E)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i,b,v))))) :
    (E.observed.member a).η b*occupation (μ := μ) τ (completeLesson E a i b v)+
      innovationRate E τ a (.inr (.inr (.inl (i,b,v)))) = 0 := by
  have hb := occupation_balance E τ a (.inr (.inr (.inl (i,b,v))))
    h.initial h.drift h.push h.innovation h.law
  have hp := pushRate_absent E τ a (.inr (.inr (.inl (i,b,v))))
    (hphysical a (.inr (.inr (.inl (i,b,v))))).1
    (hphysical a (.inr (.inr (.inl (i,b,v))))).2
  rw [hp, add_zero] at hb
  simp_rw [complete_value_product] at hb
  rw [occupation_const_mul] at hb
  exact hb

/-- A complete collection of necessary occupation balances. Full joint
stationarity implies the coordinate equal-law premises. No existence,
attraction, renewal or mean-zero theorem is supplied by this collection. -/
def CompleteBalances (τ : Ω → ℝ≥0) : Prop :=
  (∀ a i j, occupation (μ := μ) τ
    (fun t ω ↦ completeGain E a t ω*completeBracket E a i j t ω)+
      innovationRate E τ a (.inl (i,j)) = 0) ∧
  (∀ a i b v, (E.observed.member a).η b*occupation (μ := μ) τ (completeLesson E a i b v)+
    innovationRate E τ a (.inr (.inr (.inl (i,b,v)))) = 0) ∧
  (∀ a i l, occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)=
    occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) ∧
  (∀ a i, (E.observed.member a).drift.activity.ν*
    (occupation (μ := μ) τ (activityTarget E a i)-
      occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))+
    pushRate E τ a (.inr (.inl i))+innovationRate E τ a (.inr (.inl i))=0)

theorem complete_balances (τ : Ω → ℝ≥0) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E τ a c)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) τ (activityTarget E a i)) :
    CompleteBalances E τ := by
  exact ⟨fun a i j ↦ relation_occupation E τ a i j hphysical (h a _),
    fun a i b v ↦ value_occupation E τ a i b v hphysical (h a _),
    fun a i l ↦ trace_occupation E τ a i l (h a _) (hx a i) (hr a i l),
    fun a i ↦ activity_occupation E τ a i (h a _) (hT a i) (hx a i)⟩

end
end MindFormal.A641Practice
