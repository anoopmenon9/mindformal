import MindFormal.Run.A674GeneralNoise.Comparison
import MindFormal.Tools.A678NativeRoles.RoleTimes

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (required : (a : A) → Finset (Fin (N a))) (G : Finset A)

/-- Selecting readers does not change the native population, inputs,
writers or innovations. Every member retains its own awareness bar. -/
def selectedMargin (side : Bool) (t : ℝ≥0) (ω : Ω) (a : G) (i : required a.val) : ℝ :=
  readMargin E required side t ω a.val i

theorem selected_continuous (side : Bool) (ω : Ω) (a : G) (i : required a.val) :
    Continuous fun t ↦ selectedMargin E required G side t ω a i :=
  activityMargin_continuous (E side) ω a.val i.val

theorem selected_adapted (side : Bool) (a : G) (i : required a.val) :
    StronglyAdapted ℱ (fun t ω ↦ selectedMargin E required G side t ω a i) :=
  activityMargin_adapted (E side) a.val i.val

/-- The updated read is made at its actual time and sample. Its infimum
does not assert closed-deadline attainment for arbitrary carrier changes. -/
def changingEntry (side everyone : Bool) (role : Role)
    (cue : ℝ≥0 → Ω → (a : G) → required a.val)
    (meaning : ℝ≥0 → Ω → (a : G) → Finset (required a.val)) (ω : Ω) : WithTop ℝ≥0 :=
  eventTime (fun t ↦ if everyone then
    ∀ a : G, (0 : WithBot ℝ) ≤ margin role (cue t ω a) (meaning t ω a)
      (selectedMargin E required G side t ω a)
    else ∃ a : G, (0 : WithBot ℝ) ≤ margin role (cue t ω a) (meaning t ω a)
      (selectedMargin E required G side t ω a))

variable {E required G}
  (cue : (a : G) → required a.val) (meaning : (a : G) → Finset (required a.val))

/-- All selected members see their cue while every calibrated meaning
carrier stays strictly below that member's bar, throughout the interval.
Empty carrier lists and empty reader selections keep their literal meanings. -/
def groupUnrecognized (side : Bool) (a b : ℝ≥0) : Set Ω :=
  {ω | ∀ g : G, ∀ t ∈ Icc a b,
    0 ≤ selectedMargin E required G side t ω g (cue g) ∧
      ∀ i ∈ meaning g, selectedMargin E required G side t ω g i < 0}

theorem groupUnrecognized_measurable (side : Bool) (a b : ℝ≥0) :
    MeasurableSet (groupUnrecognized (E := E) cue meaning side a b) := by
  have he : groupUnrecognized (E := E) cue meaning side a b =
      ⋂ g : G, {ω | ∀ t ∈ Icc a b,
        0 ≤ selectedMargin E required G side t ω g (cue g) ∧
          ∀ i ∈ meaning g, selectedMargin E required G side t ω g i < 0} := by
    ext ω
    simp only [groupUnrecognized, mem_ofPred_eq, mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun g ↦ ?_
  exact MindFormal.measurableSet_unrecognized_interval
    (fun t ω i ↦ selectedMargin E required G side t ω g i)
    (fun i ↦ selected_adapted E required G side g i)
    (fun ω i ↦ selected_continuous E required G side ω g i) (cue g) (meaning g) a b

variable {H : ℝ≥0} (D : Bounds E required H)

/-- The changing-correspondence branch of AS2.7 explicitly retains its
strict isolated first-time condition and a measurable reference branch. -/
def ChangingEarlierOn (good : Set Ω) (role : Role) (t : ℝ≥0) : Prop :=
  ∀ (cue : ℝ≥0 → Ω → (a : G) → required a.val)
    (meaning : ℝ≥0 → Ω → (a : G) → Finset (required a.val))
    (branch : Set Ω), MeasurableSet branch →
    (∀ ω ∈ branch,
      (∃ a : G, (0 : WithBot ℝ) ≤
        margin role (cue t ω a) (meaning t ω a) (lowerMargin D false ω t a.val)) ∧
      (t : WithTop ℝ≥0) < changingEntry E required G true false role cue meaning ω) →
    ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ good ∧ measured ⊆ branch ∧
      measured ⊆ {ω | changingEntry E required G false false role cue meaning ω ≤ t ∧
        (t : WithTop ℝ≥0) < changingEntry E required G true false role cue meaning ω} ∧
      max 0 (μ.real branch - price D) ≤ μ.real measured

def ChangingAbsenceOn (good : Set Ω) (role : Role) : Prop :=
  ∀ (cue : ℝ≥0 → Ω → (a : G) → required a.val)
    (meaning : ℝ≥0 → Ω → (a : G) → Finset (required a.val))
    (branch : Set Ω), MeasurableSet branch →
    (∀ ω ∈ branch, ∀ t ≤ H, ∀ a : G,
      margin role (cue t ω a) (meaning t ω a) (upperMargin D false ω t a.val) < 0) →
    ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ good ∧ measured ⊆ branch ∧
      measured ⊆ {ω | ∀ t ≤ H, ∀ a : G,
        margin role (cue t ω a) (meaning t ω a) (selectedMargin E required G false t ω a) < 0} ∧
      max 0 (μ.real branch - price D) ≤ μ.real measured

def certainUnrecognized (side : Bool) (a b : ℝ≥0) : Set Ω :=
  {ω | ∀ g : G, ∀ t ∈ Icc a b,
    0 ≤ lowerMargin D side ω t g.val (cue g) ∧
      ∀ i ∈ meaning g, upperMargin D side ω t g.val i < 0}

def possibleUnrecognized (side : Bool) (a b : ℝ≥0) : Set Ω :=
  {ω | ∀ g : G, ∀ t ∈ Icc a b,
    0 ≤ upperMargin D side ω t g.val (cue g) ∧
      ∀ i ∈ meaning g, lowerMargin D side ω t g.val i < 0}

/-- These are derived sufficient and necessary inclusions for the actual
native event, not hypotheses asserting its occurrence. -/
theorem unrecognized_inclusions (good : Set Ω)
    (bounds : ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
      lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i)
    (side : Bool) (a b : ℝ≥0) (hb : b ≤ H) :
    good ∩ certainUnrecognized cue meaning D side a b ⊆
      groupUnrecognized (E := E) cue meaning side a b ∧
    good ∩ groupUnrecognized (E := E) cue meaning side a b ⊆
      possibleUnrecognized cue meaning D side a b := by
  constructor
  · rintro ω ⟨hg, h⟩ g t ht
    have hd := bounds ω hg side t (ht.2.trans hb) g.val
    exact ⟨(h g t ht).1.trans (hd (cue g)).1,
      fun i hi ↦ ((hd i).2).trans_lt ((h g t ht).2 i hi)⟩
  · rintro ω ⟨hg, h⟩ g t ht
    have hd := bounds ω hg side t (ht.2.trans hb) g.val
    exact ⟨(h g t ht).1.trans (hd (cue g)).2,
      fun i hi ↦ ((hd i).1).trans_lt ((h g t ht).2 i hi)⟩

omit cue meaning in
/-- Reapplying the current role instrument needs an explicit strict
isolated-time separation when a representation changes. The measurable
certified subevent retains any random validity/reference branch. -/
theorem changing_earlier_transfer (good : Set Ω) (hm : MeasurableSet good)
    (hp : 1 - price D ≤ μ.real good)
    (bounds : ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
      lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i)
    (role : Role) (cue : ℝ≥0 → Ω → (a : G) → required a.val)
    (meaning : ℝ≥0 → Ω → (a : G) → Finset (required a.val))
    (t : ℝ≥0) (ht : t ≤ H) (branch : Set Ω) (hb : MeasurableSet branch)
    (test : ∀ ω ∈ branch,
      (∃ a : G, (0 : WithBot ℝ) ≤
        margin role (cue t ω a) (meaning t ω a) (lowerMargin D false ω t a.val)) ∧
      (t : WithTop ℝ≥0) < changingEntry E required G true false role cue meaning ω) :
    ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ good ∧ measured ⊆ branch ∧
      measured ⊆ {ω | changingEntry E required G false false role cue meaning ω ≤ t ∧
        (t : WithTop ℝ≥0) < changingEntry E required G true false role cue meaning ω} ∧
      max 0 (μ.real branch - price D) ≤ μ.real measured := by
  refine ⟨good ∩ branch, hm.inter hb, inter_subset_left, inter_subset_right, ?_,
    branch_transfer μ good branch _ hm hp (fun _ h ↦ h)⟩
  rintro ω ⟨hω, hbω⟩
  obtain ⟨a, ha⟩ := (test ω hbω).1
  refine ⟨eventTime_le ?_, (test ω hbω).2⟩
  exact ⟨a, ha.trans (margin_mono role (cue t ω a) (meaning t ω a)
    (fun i ↦ (bounds ω hω false t ht a.val i).1))⟩

omit cue meaning in
theorem changing_absence_transfer (good : Set Ω) (hm : MeasurableSet good)
    (hp : 1 - price D ≤ μ.real good)
    (bounds : ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
      lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i)
    (role : Role) (cue : ℝ≥0 → Ω → (a : G) → required a.val)
    (meaning : ℝ≥0 → Ω → (a : G) → Finset (required a.val))
    (branch : Set Ω) (hb : MeasurableSet branch)
    (test : ∀ ω ∈ branch, ∀ t ≤ H, ∀ a : G,
      margin role (cue t ω a) (meaning t ω a) (upperMargin D false ω t a.val) < 0) :
    ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ good ∧ measured ⊆ branch ∧
      measured ⊆ {ω | ∀ t ≤ H, ∀ a : G,
        margin role (cue t ω a) (meaning t ω a) (selectedMargin E required G false t ω a) < 0} ∧
      max 0 (μ.real branch - price D) ≤ μ.real measured := by
  refine ⟨good ∩ branch, hm.inter hb, inter_subset_left, inter_subset_right, ?_,
    branch_transfer μ good branch _ hm hp (fun _ h ↦ h)⟩
  rintro ω ⟨hω, hbω⟩ t ht a
  exact (margin_mono role (cue t ω a) (meaning t ω a)
    (fun i ↦ (bounds ω hω false t ht a.val i).2)).trans_lt (test ω hbω t ht a)

end
end MindFormal.A678NativeRoles
