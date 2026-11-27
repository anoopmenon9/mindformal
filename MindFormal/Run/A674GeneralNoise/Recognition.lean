import MindFormal.Run.A674GeneralNoise.Enclosure
import MindFormal.Tools.A674GeneralNoise.Probability

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (required : (a : A) → Finset (Fin (N a)))

def first (side everyone : Bool) (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) : Ω → WithTop ℝ≥0 :=
  if everyone then allTime (readMargin E required side) role cue meaning
  else anyTime (readMargin E required side) role cue meaning

def success (everyone : Bool) (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) (t : ℝ≥0) : Set Ω :=
  {ω | first E required false everyone role cue meaning ω ≤ t ∧
    (t : WithTop ℝ≥0) < first E required true false role cue meaning ω}

theorem first_stopping (side everyone : Bool) (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) :
    IsStoppingTime ℱ (first E required side everyone role cue meaning) := by
  have hm a (i : required a) := activityMargin_adapted (E side) a i
  have hc ω a (i : required a) := activityMargin_continuous (E side) ω a i
  cases everyone
  · exact anyTime_stopping _ role cue meaning hm hc
  · exact allTime_stopping _ role cue meaning hm hc

theorem success_measurable (everyone : Bool) (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) (t : ℝ≥0) :
    MeasurableSet (success E required everyone role cue meaning t) :=
  (measurableSet_le (first_stopping E required false everyone role cue meaning).measurable'
    measurable_const).inter
    (measurableSet_lt measurable_const
      (first_stopping E required true false role cue meaning).measurable')

variable {E required} {H : ℝ≥0} (D : Bounds E required H)

def lowerTest (everyone : Bool) (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) (t : ℝ≥0) (ω : Ω) : Prop :=
  if everyone then ∀ a, (0 : WithBot ℝ) ≤
    margin role (cue a) (meaning a) (lowerMargin D false ω t a)
  else ∃ a, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (lowerMargin D false ω t a)

def isolatedAbsence (role : Role) (cue : (a : A) → required a)
    (meaning : (a : A) → Finset (required a)) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ s ≤ t, ∀ a, margin role (cue a) (meaning a) (upperMargin D true ω s a) < 0

theorem fixed_transfer (good : Set Ω)
    (hg : ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
      lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
      readMargin E required side t ω a i ≤ upperMargin D side ω t a i) :
    ∀ ω ∈ good, ∀ everyone role cue meaning (t : ℝ≥0), t ≤ H →
      isolatedAbsence D role cue meaning t ω → lowerTest D everyone role cue meaning t ω →
      ω ∈ success E required everyone role cue meaning t := by
  intro ω hω everyone role cue meaning t ht ha hl
  have hc side a (i : required a) := activityMargin_continuous (E side) ω a i
  have h := earlier_from_bounds (readMargin E required false) (readMargin E required true)
    role cue meaning ω (hc false) (hc true) (lowerMargin D false ω) (upperMargin D true ω) t
    (fun a i ↦ (hg ω hω false t ht a i).1)
    (fun s hs a i ↦ (hg ω hω true s (hs.trans ht) a i).2) ha
  cases everyone
  · exact h.2 hl
  · exact h.1 hl

/-- A changed correspondence uses the explicit event at each time.
Unlike fixed carriers, the infimum need not be an attained recognition. -/
def changingFirst (side everyone : Bool) (role : Role)
    (cue : ℝ≥0 → Ω → (a : A) → required a)
    (meaning : ℝ≥0 → Ω → (a : A) → Finset (required a)) (ω : Ω) : WithTop ℝ≥0 :=
  eventTime fun s ↦ if everyone then ∀ a,
    (0 : WithBot ℝ) ≤ margin role (cue s ω a) (meaning s ω a) (readMargin E required side s ω a)
  else ∃ a, (0 : WithBot ℝ) ≤
    margin role (cue s ω a) (meaning s ω a) (readMargin E required side s ω a)

def changingSuccess (everyone : Bool) (role : Role)
    (cue : ℝ≥0 → Ω → (a : A) → required a)
    (meaning : ℝ≥0 → Ω → (a : A) → Finset (required a)) (t : ℝ≥0) : Set Ω :=
  {ω | changingFirst (E := E) false everyone role cue meaning ω ≤ t ∧
    (t : WithTop ℝ≥0) < changingFirst (E := E) true false role cue meaning ω}

omit [Nonempty A] in
/-- Strict isolated first-time separation is explicitly retained when
correspondences change. Only the coupled hit is inferred from the lower
margin; an absent, nonattained isolated event is never used as a shortcut. -/
theorem changing_transfer (good : Set Ω)
    (hg : ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
      lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
      readMargin E required side t ω a i ≤ upperMargin D side ω t a i) :
    ∀ ω ∈ good, ∀ everyone role cue meaning (t : ℝ≥0), t ≤ H →
      lowerTest D everyone role (cue t ω) (meaning t ω) t ω →
      (t : WithTop ℝ≥0) < changingFirst (E := E) true false role cue meaning ω →
      ω ∈ changingSuccess (E := E) everyone role cue meaning t := by
  intro ω hω everyone role cue meaning t ht hl hs
  refine ⟨eventTime_le ?_, hs⟩
  cases everyone
  · obtain ⟨a, ha⟩ := hl
    exact ⟨a, ha.trans (margin_mono role (cue t ω a) (meaning t ω a)
      (fun i ↦ (hg ω hω false t ht a i).1))⟩
  · exact fun a ↦ (hl a).trans (margin_mono role (cue t ω a) (meaning t ω a)
      (fun i ↦ (hg ω hω false t ht a i).1))

/-- A joint original-row certificate yields the complete fixed and changing
role comparison. Random branches pay their own mass minus this same price.
Changing reads receive a measurable subevent, so no unproved measurability
of an arbitrary time-dependent infimum is used to assert a probability. -/
theorem recognition_certificate [Finite J] (hH : 0 < H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1 - price D ≤ μ.real good ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H →
        MeasurableSet (success E required everyone role cue meaning t) ∧
        (∀ ω ∈ good, isolatedAbsence D role cue meaning t ω →
          lowerTest D everyone role cue meaning t ω →
          ω ∈ success E required everyone role cue meaning t) ∧
        (∀ branch : Set Ω,
          (∀ ω ∈ branch, isolatedAbsence D role cue meaning t ω ∧
            lowerTest D everyone role cue meaning t ω) →
          max 0 (μ.real branch - price D) ≤
            μ.real (success E required everyone role cue meaning t))) ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H → ∀ branch : Set Ω,
        MeasurableSet branch →
        (∀ ω ∈ branch, lowerTest D everyone role (cue t ω) (meaning t ω) t ω ∧
          (t : WithTop ℝ≥0) < changingFirst (E := E) true false role cue meaning ω) →
        ∃ measured : Set Ω, MeasurableSet measured ∧
          measured ⊆ changingSuccess (E := E) everyone role cue meaning t ∧
          max 0 (μ.real branch - price D) ≤ μ.real measured) := by
  obtain ⟨good, hm, he, hp, hg⟩ := joint_certificate D hH
  refine ⟨good, hm, he, hp, ?_, ?_⟩
  · intro everyone role cue meaning t ht
    have hx := fixed_transfer D good hg
    refine ⟨success_measurable E required everyone role cue meaning t,
      fun ω hω ↦ hx ω hω everyone role cue meaning t ht, ?_⟩
    intro branch hb
    apply branch_transfer μ good branch _ hm hp
    intro ω hω
    exact hx ω hω.1 everyone role cue meaning t ht (hb ω hω.2).1 (hb ω hω.2).2
  · intro everyone role cue meaning t ht branch hb hs
    refine ⟨good ∩ branch, hm.inter hb, ?_, branch_transfer μ good branch _ hm hp (fun _ h ↦ h)⟩
    intro ω hω
    exact changing_transfer D good hg ω hω.1 everyone role cue meaning t ht
      (hs ω hω.2).1 (hs ω hω.2).2

end
end MindFormal.A674GeneralNoise
