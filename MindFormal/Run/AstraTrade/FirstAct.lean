import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false

/-! First eligible native actions, with refusals and absence retained.
Both clocks use the installed full-path search, so all rivals, the entering
release, previous hits, and actual residual focus pulses remain in scope. -/

namespace MindFormal.AstraTrade
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

def First {C : Type*} (h : FiniteActionHistory C) (entry deadline : ℝ) (label : C) : Prop :=
  ∃ k t, entry ≤ t ∧ t ≤ deadline ∧ h.val k = (t, Sum.inl label) ∧
    ∀ j < k, ∀ d, (h.val j).2 = Sum.inl d → (h.val j).1 < entry

theorem First.unique {C : Type*} {h : FiniteActionHistory C} {entry deadline : ℝ}
    {c d : C} (hc : First h entry deadline c) (hd : First h entry deadline d) : c = d := by
  obtain ⟨k, t, ht, _, hk, hp⟩ := hc
  obtain ⟨l, u, hu, _, hl, hq⟩ := hd
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have hh := hq k hkl c (congrArg Prod.snd hk)
    rw [hk] at hh
    exact False.elim (not_lt_of_ge ht hh)
  · subst l
    exact Sum.inl.inj (congrArg Prod.snd (hk.symm.trans hl))
  · have hh := hp l hkl d (congrArg Prod.snd hl)
    rw [hl] at hh
    exact False.elim (not_lt_of_ge hu hh)

def Accepts {C : Type*} (h : FiniteActionHistory C) (entry deadline : ℝ)
    (accept : C → Prop) : Prop := ∃ c, First h entry deadline c ∧ accept c

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- A source certificate for one native decision. `earlier` checks the
entering history, while RaceMargin checks the actual release, pre-first
quiet interval, deadline qualification and EVERY eligible rival. -/
structure Decision (H : ℝ≥0) (ω : Ω) (a : A) (clock : Bool)
    (entry deadline : ℝ) where
  index : ℕ
  label : Fin (N a)
  lower : ℝ
  upper : ℝ
  entering : entry ≤ lower
  ending : upper ≤ deadline
  race : r.RaceMargin H ω a clock index label lower upper
  earlier : ∀ j < index, ∀ d,
    ((r.records H ω a clock).val.val j).2 = Sum.inl d →
      ((r.records H ω a clock).val.val j).1 < entry

theorem Decision.first {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool} {entry deadline : ℝ}
    (D : Decision r H ω a clock entry deadline) :
    First (r.records H ω a clock).val entry deadline D.label := by
  obtain ⟨t, ht, he⟩ := D.race.native_mark r
  exact ⟨D.index, t, D.entering.trans ht.1, ht.2.trans D.ending, he, D.earlier⟩

theorem Decision.accepts {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool} {entry deadline : ℝ}
    (D : Decision r H ω a clock entry deadline) (accept : Fin (N a) → Prop) :
    Accepts (r.records H ω a clock).val entry deadline accept ↔ accept D.label := by
  constructor
  · rintro ⟨c, hc, ha⟩
    exact (hc.unique (D.first r)) ▸ ha
  · intro ha
    exact ⟨D.label, D.first r, ha⟩

theorem first_qualifies {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool}
    {entry deadline : ℝ} {label : Fin (N a)}
    (h : First (r.records H ω a clock).val entry deadline label) :
    ∃ t ∈ Icc entry deadline, 0 ≤ r.nativeGuard H ω a clock t label := by
  obtain ⟨k, t, ht, hu, he, _⟩ := h
  rw [r.native_record_slot] at he
  cases hx : (r.nativeSearch H ω a clock k).event with
  | none => simp [hx, emptyActionSlot] at he
  | some p =>
    simp only [hx] at he
    have hp : p.1 = t ∧ p.2 = label := by simpa only [Prod.mk.injEq, Sum.inl.injEq] using he
    have hh := (r.nativeSearch H ω a clock k).attained p.1 p.2 hx
    exact ⟨t, ⟨ht, hu⟩, by simpa only [hp.1, hp.2] using hh.2.2⟩

/-- Positive tests use an actual first-event race. A negative test may use
either a first refusal/rival or a guard barrier for every acceptance label;
the latter permits timeouts and does not impose an event that never occurs. -/
def RaceComparison (H : ℝ≥0) (ω : Ω) (a : A) (clock : Bool)
    (entry deadline : ℝ) (accept : Fin (N a) → Prop) (test : Prop) : Prop :=
  (∃ D : Decision r H ω a clock entry deadline, accept D.label ↔ test) ∨
    (¬test ∧ ∀ t ∈ Icc entry deadline, ∀ c, accept c → r.nativeGuard H ω a clock t c < 0)

theorem RaceComparison.implements {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool}
    {entry deadline : ℝ} {accept : Fin (N a) → Prop} {test : Prop}
    (C : RaceComparison r H ω a clock entry deadline accept test) :
    Accepts (r.records H ω a clock).val entry deadline accept ↔ test := by
  rcases C with ⟨D, hc⟩ | ⟨ht, hb⟩
  · exact (D.accepts r accept).trans hc
  · constructor
    · rintro ⟨c, hf, ha⟩
      obtain ⟨t, htime, hq⟩ := first_qualifies r hf
      exact False.elim (not_lt_of_ge hq (hb t htime c ha))
    · exact fun hh ↦ False.elim (ht hh)

/-- The printed protected-comparison hypothesis is about the actual first
eligible act, including priority ties and timeouts. It is not restricted to
one sufficient strict-margin proof method. The race adapter above constructs
this hypothesis from release, pre-first, qualification and all-rival bounds. -/
def Comparison (H : ℝ≥0) (ω : Ω) (a : A) (clock : Bool)
    (entry deadline : ℝ) (accept : Fin (N a) → Prop) (test : Prop) : Prop :=
  Accepts (r.records H ω a clock).val entry deadline accept ↔ test

theorem Comparison.implements {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool}
    {entry deadline : ℝ} {accept : Fin (N a) → Prop} {test : Prop}
    (C : Comparison r H ω a clock entry deadline accept test) :
    Accepts (r.records H ω a clock).val entry deadline accept ↔ test := C

theorem RaceComparison.toComparison {H : ℝ≥0} {ω : Ω} {a : A} {clock : Bool}
    {entry deadline : ℝ} {accept : Fin (N a) → Prop} {test : Prop}
    (C : RaceComparison r H ω a clock entry deadline accept test) :
    Comparison r H ω a clock entry deadline accept test := C.implements r

end
end MindFormal.AstraTrade
