import MindFormal.Run.GivenHistoryRecords.Windows
import MindFormal.Run.GivenHistoryRecords.Laws
import MindFormal.Tools.FiniteMargins
import MindFormal.Run.GivenHistoryRecords.Practice
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

section PureRecords
omit [Countable J]

/-- 12.30.1; L576 resumed by L585. P: the supplied complete native history E
on its original countable-source ground, with all state coordinates, both
clocks, carried releases, focus pulses and returned-input receipts. H: none
beyond this printed complete-history experiment. C: the complete state path
is continuous at every real time (nonnegative-time extension), hence at every
native focus/action onset and offset all activities, both relation/value
arrays and traces have no jump. Both actual clock restrictions are retained.
No frozen learning, pulse, receipt or finite-original-source hold. No step. -/
@[clause "12.30" 1]
theorem result_12_30_1_L576
    (E : GivenCompleteHistory.History (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) :
    (∀ a ω, Continuous (GivenCompleteHistory.state E.observed a ω)) ∧
    (∀ a ω t, ContinuousAt (GivenCompleteHistory.state E.observed a ω) t) ∧
    (∀ (S T : ℝ≥0), S ≤ T → ∀ ω a,
      E.observed.records S ω a = cutClocks S (E.observed.records T ω a)) := by
  have hc : ∀ a ω, Continuous (GivenCompleteHistory.state E.observed a ω) :=
    fun a ω ↦ (E.observed.continuous a ω).comp continuous_real_toNNReal
  exact ⟨hc,fun a ω _ ↦ (hc a ω).continuousAt,
    fun _ _ h ω a ↦ E.observed.records_prefix h ω a⟩

/-- 12.32.1; L576 resumed by L585. P: the complete native history on the
same original sample/time, with continuing gain, values, traces, writers,
focus and action receipts. H: the printed full-score margin certificate on
each of the finite correct-sequence windows: unqualified before its window,
the labelled output qualified by its right endpoint, all qualified rivals
below it with the declared tie priority, and the actual entering release and
subsequent refractory calendar inside those windows. WindowTests contains
these primitive tests, no prescribed event. C: every actual native action
slot has the correct label and time within its radius, including its literal
stored record. Recurring devaluation remains an actual experiment; no value
or support coordinate is substituted for its entire output score. No step. -/
@[clause "12.32" 1]
theorem result_12_32_1_L576
    (E : GivenCompleteHistory.History (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ)
    (h : WindowTests E.observed H a ω label center radius phase) :
    ∀ q, ∃ t, (search E.observed H a ω q.val).event=some (t,label q) ∧
      (E.observed.records H ω a false).val.val q.val=(t,Sum.inl (label q)) ∧
      |t-center q| ≤ radius q :=
  windows_of_tests _ H a ω label center radius phase h

/-- 12.32.2; L576 resumed by L585. P: the same complete moving history,
original noise, input, focus and both native clocks. H: throughout the whole
finite extinction test the selected output's complete score is strictly
below its action bar, as printed; every other coordinate, rival, writer and
off-apparatus history remains in that score. C: absence in every actual
native search and every recorded action slot. This is finite-test absence,
with no permanent-extinction or universal repetition-count conclusion. No step. -/
@[clause "12.32" 2]
theorem result_12_32_2_L576
    (E : GivenCompleteHistory.History (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (hB := hB)) (H : ℝ≥0) (a : A) (ω : Ω)
    (i : Fin (N a)) (upper : ∀ t ∈ Icc 0 (H : ℝ),
      score E.observed H a ω t i < (E.observed.member a).reads.actionBar) :
    (∀ k t, (search E.observed H a ω k).event ≠ some (t,i)) ∧
    (∀ k t, (E.observed.records H ω a false).val.val k ≠ (t,Sum.inl i)) := by
  have hn := absent E.observed H a ω i upper
  refine ⟨hn,fun k t ↦ ?_⟩
  rw [record_slot]
  cases he : (search E.observed H a ω k).event with
  | none => simp [emptyActionSlot]
  | some p =>
    intro h
    change (p.1, Sum.inl p.2) = (t, Sum.inl i) at h
    have hp : p = (t,i) := by
      apply Prod.ext
      · have hfst := congrArg Prod.fst h
        exact hfst
      · have hsnd := congrArg Prod.snd h
        exact Sum.inl.inj hsnd
    exact hn k t (hp ▸ he)

end PureRecords

/-- 12.31.1; L576 resumed by L585. P: LI1 complete practice sequence and its selected elapsed intervals,
on any family of supplied complete histories on their original grounds;
the joint original innovations, full physical states, receipt programs and
both carried clocks remain. H: each printed full-score sequence-window
certificate, including every qualified rival, ties and actual releases;
selected interval coefficients, fixed positive original duration, fixed
efficiency antitone on the certified duration range. C: all correct native
labels and times with literal recorded slots, the complete weighted-duration
error, and, when the reference gap covers both errors, the actual duration,
savings and performance ordering, with strict duration/savings in the strict
gap case. No ordering is claimed without that margin. No supplied step. -/
@[clause "12.31" 1]
theorem result_12_31_1_L576 {Ξ : Type*}
    (Ev : Ξ → Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ)) (ω : Ξ → Ω) (H : ℝ≥0) (a : A) {K : ℕ}
    (label : Ξ → Fin K → Fin (N a)) (center radius phase coeff : Ξ → Fin K → ℝ)
    (tests : ∀ e, WindowTests (Ev e).history.observed H a (ω e)
      (label e) (center e) (radius e) (phase e))
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ e t, |t-(∑ q, coeff e q*center e q)| ≤
      (∑ q, |coeff e q| * radius e q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun e ↦ duration (Ev e) H a (ω e) (coeff e)
    let barTime := fun e ↦ ∑ q, coeff e q*center e q
    let error := fun e ↦ ∑ q, |coeff e q| * radius e q
    (∀ e q, ∃ t, (search (Ev e).history.observed H a (ω e) q.val).event=some (t,label e q) ∧
      ((Ev e).history.observed.records H (ω e) a false).val.val q.val=(t,Sum.inl (label e q)) ∧
      |t-center e q| ≤ radius e q) ∧
    (∀ e, |time e-barTime e| ≤ error e) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) :=
  comparison Ev ω H a label center radius phase coeff tests original horiginal
    efficiency range hrange hscore

/-- 12.34.1; L576 resumed by L585. P: LI2 complete practice sequence, savings and fixed task performance,
on any family of supplied complete histories on their original grounds;
the joint original innovations, full physical states, receipt programs and
both carried clocks remain. H: each printed full-score sequence-window
certificate, including every qualified rival, ties and actual releases;
selected interval coefficients, fixed positive original duration, fixed
efficiency antitone on the certified duration range. C: all correct native
labels and times with literal recorded slots, the complete weighted-duration
error, and, when the reference gap covers both errors, the actual duration,
savings and performance ordering, with strict duration/savings in the strict
gap case. No ordering is claimed without that margin. No supplied step. -/
@[clause "12.34" 1]
theorem result_12_34_1_L576 {Ξ : Type*}
    (Ev : Ξ → Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ)) (ω : Ξ → Ω) (H : ℝ≥0) (a : A) {K : ℕ}
    (label : Ξ → Fin K → Fin (N a)) (center radius phase coeff : Ξ → Fin K → ℝ)
    (tests : ∀ e, WindowTests (Ev e).history.observed H a (ω e)
      (label e) (center e) (radius e) (phase e))
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ e t, |t-(∑ q, coeff e q*center e q)| ≤
      (∑ q, |coeff e q| * radius e q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun e ↦ duration (Ev e) H a (ω e) (coeff e)
    let barTime := fun e ↦ ∑ q, coeff e q*center e q
    let error := fun e ↦ ∑ q, |coeff e q| * radius e q
    (∀ e q, ∃ t, (search (Ev e).history.observed H a (ω e) q.val).event=some (t,label e q) ∧
      ((Ev e).history.observed.records H (ω e) a false).val.val q.val=(t,Sum.inl (label e q)) ∧
      |t-center e q| ≤ radius e q) ∧
    (∀ e, |time e-barTime e| ≤ error e) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) :=
  comparison Ev ω H a label center radius phase coeff tests original horiginal
    efficiency range hrange hscore

end
end MindFormal.GivenHistoryRecords
