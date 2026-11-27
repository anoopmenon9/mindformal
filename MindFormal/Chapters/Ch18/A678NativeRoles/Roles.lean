import MindTag
import MindFormal.Run.A678NativeRoles.Roles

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
  (role : Role) (cue : (a : G) → required a.val)
  (meaning : (a : G) → Finset (required a.val))

/-- 23.7.22, AS2.6; L701. P: any selected finite group in the supplied
complete coupled/isolated native histories; H: declared fixed valid role
correspondences and each original member's own bar. Supplied steps: none.
C: the first entry anywhere has exactly the actual margin deadline event.
Empty selections and empty meaning carriers remain empty existential reads;
zero deadlines, equality at the bar and infinite no-entry times are retained.
The native history includes every writer, clock, act and actual causal return. -/
@[clause "23.7" 22]
theorem result_23_7_22_L701 (side : Bool) (ω : Ω) (H : ℝ≥0) :
    anyTime (selectedMargin E required G side) role cue meaning ω ≤ H ↔
      ∃ t ≤ H, ∃ a : G, (0 : WithBot ℝ) ≤
        margin role (cue a) (meaning a) (selectedMargin E required G side t ω a) :=
  anyTime_le_iff _ role cue meaning ω (selected_continuous E required G side ω) H

/-- 23.7.23, AS2.6; L701. P/H: the same complete histories and a
nonempty selected group as in AS2 §4, fixed valid correspondences with
possibly empty meaning carriers. Supplied steps: none. C: simultaneous
group entry by the deadline is exactly a single time at which every member
has its role. It does not replace that time by separate first visits. -/
@[clause "23.7" 23]
theorem result_23_7_23_L701 [Nonempty G] (side : Bool) (ω : Ω) (H : ℝ≥0) :
    allTime (selectedMargin E required G side) role cue meaning ω ≤ H ↔
      ∃ t ≤ H, ∀ a : G, (0 : WithBot ℝ) ≤
        margin role (cue a) (meaning a) (selectedMargin E required G side t ω a) :=
  allTime_le_iff _ role cue meaning ω (selected_continuous E required G side ω) H

/-- 23.7.24, AS2.6; L701. P/H: those actual native histories, with
fixed or explicitly updated role correspondences. Supplied steps: none.
C: earlier entry anywhere is equivalent to
an actual nonnegative coupled role margin strictly before the earliest
isolated role entry. The isolated time is the native finite-union first hit,
with infinity for no represented carrier; the changing case uses the
current correspondence and its actual infimum, without closed-deadline
attainment. No reset or independence is used. -/
@[clause "23.7" 24]
theorem result_23_7_24_L701 (ω : Ω) :
    (anyTime (selectedMargin E required G false) role cue meaning ω <
      anyTime (selectedMargin E required G true) role cue meaning ω ↔
    ∃ t : ℝ≥0, (t : WithTop ℝ≥0) <
      anyTime (selectedMargin E required G true) role cue meaning ω ∧
      ∃ a : G, (0 : WithBot ℝ) ≤
        margin role (cue a) (meaning a) (selectedMargin E required G false t ω a)) ∧
    ∀ (cue' : ℝ≥0 → Ω → (a : G) → required a.val)
      (meaning' : ℝ≥0 → Ω → (a : G) → Finset (required a.val)),
      changingEntry E required G false false role cue' meaning' ω <
        changingEntry E required G true false role cue' meaning' ω ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) <
        changingEntry E required G true false role cue' meaning' ω ∧
        ∃ a : G, (0 : WithBot ℝ) ≤ margin role (cue' t ω a) (meaning' t ω a)
          (selectedMargin E required G false t ω a) := by
  refine ⟨earlier_any_iff _ role cue meaning ω
    (selected_continuous E required G false ω) _, ?_⟩
  intro cue' meaning'
  exact changing_time_lt_iff _ _

/-- 23.7.25, AS2.6; L701. P/H: the same supplied histories and a
nonempty selected group, fixed or explicitly updated valid correspondences.
Supplied steps: none.
C: earlier simultaneous entry is equivalent to one common coupled time
strictly before every isolated entry, with every selected role margin
nonnegative there. Individual discoveries at different times do not suffice. -/
@[clause "23.7" 25]
theorem result_23_7_25_L701 [Nonempty G] (ω : Ω) :
    (allTime (selectedMargin E required G false) role cue meaning ω <
      anyTime (selectedMargin E required G true) role cue meaning ω ↔
    ∃ t : ℝ≥0, (t : WithTop ℝ≥0) <
      anyTime (selectedMargin E required G true) role cue meaning ω ∧
      ∀ a : G, (0 : WithBot ℝ) ≤
        margin role (cue a) (meaning a) (selectedMargin E required G false t ω a)) ∧
    ∀ (cue' : ℝ≥0 → Ω → (a : G) → required a.val)
      (meaning' : ℝ≥0 → Ω → (a : G) → Finset (required a.val)),
      changingEntry E required G false true role cue' meaning' ω <
        changingEntry E required G true false role cue' meaning' ω ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) <
        changingEntry E required G true false role cue' meaning' ω ∧
        ∀ a : G, (0 : WithBot ℝ) ≤ margin role (cue' t ω a) (meaning' t ω a)
          (selectedMargin E required G false t ω a) := by
  refine ⟨earlier_all_iff _ role cue meaning ω
    (selected_continuous E required G false ω) _, ?_⟩
  intro cue' meaning'
  exact changing_time_lt_iff _ _

omit G role cue meaning in
/-- 23.7.26, AS2.3; L701. P: same-preparation complete native paired
worlds on the original finite Brownian ground. H: the printed positive
horizon, full activity target/loading/enclosure bounds and declared private
receipt rule after removing partner channels. Supplied steps: none. C: one
measurable event brackets every required coupled and isolated margin, keeps
equal entering states/clocks/pulses and the actual private-act return rule,
and pays the common preparation/calibration/transmission failure just once.
Bounds use full original loading norms/covariance and moving native targets;
semantic correctness is a declared instrument hold, never proved by an
activity enclosure or inserted as an assumed success event. -/
@[clause "23.7" 26]
theorem result_23_7_26_L701 [Finite J] {H : ℝ≥0} (hH : 0 < H)
    (D : Bounds E required H) (P : Preparation E)
    {Pending History : Type*} (pending : Ω → Pending) (history : Ω → History)
    (privateWorld : ℝ≥0 → (a : A) → FiniteActionHistory (Fin (N a)) → Ω → (Fin (N a) → ℝ))
    (hprivate : ∀ t past ω a, (E true).receipts.emit t past ω a =
      privateWorld t a (past a) ω) :
    (∀ t K : ℝ≥0, t ≤ K → ∀ ω a, (E true).observed.input t ω a =
      privateWorld t a (actionPast t ((E true).observed.records K ω a false).val) ω) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1 - price D ≤ μ.real good ∧
      (∀ ω ∈ good, entering (E false) pending history ω = entering (E true) pending history ω) ∧
      ∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i := by
  refine ⟨isolated_receipts E privateWorld hprivate, ?_⟩
  obtain ⟨base, hb, he, hp, hg⟩ := joint_certificate D hH
  obtain ⟨good, hm, hs, hmass, henter⟩ :=
    A617Choice.event_with_ae hb (same_entering E P pending history)
  refine ⟨good, hm, hs.trans he, ?_, henter, fun ω hω ↦ hg ω (hs hω)⟩
  simpa only [measureReal_def, hmass] using hp

variable [Finite J] {H : ℝ≥0} (D : Bounds E required H)

/-- 23.7.28, AS2.7; L701. P: the original paired histories, same
declared preparation/private-removal comparison, and the printed joint
finite certificate. H: positive horizon and a declared valid role instrument.
Supplied steps: none. C: a nonnegative lower coupled margin somewhere at
t*, together with strictly negative isolated upper margins through t*,
implies actual earlier any-member entry. Every random reference branch
loses the one joint price, clipped at zero; the deterministic whole branch
gives probability at least 1-Q. Empty carriers are retained. Updated
correspondences use their separate strict isolated first-time hold and
the same measurable certified subevent; no attainment from changing
closed-deadline absence is inferred. -/
@[clause "23.7" 28]
theorem result_23_7_28_L701 [Nonempty G] (hH : 0 < H) (t : ℝ≥0) (ht : t ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - price D ≤ μ.real good ∧
      ChangingEarlierOn (G := G) D good role t ∧
      ∀ branch : Set Ω,
        (∀ ω ∈ branch,
          (∃ a : G, (0 : WithBot ℝ) ≤
            margin role (cue a) (meaning a) (lowerMargin D false ω t a.val)) ∧
          ∀ s ≤ t, ∀ a : G,
            margin role (cue a) (meaning a) (upperMargin D true ω s a.val) < 0) →
        (good ∩ branch ⊆ {ω |
          anyTime (selectedMargin E required G false) role cue meaning ω ≤ t ∧
          (t : WithTop ℝ≥0) < anyTime (selectedMargin E required G true) role cue meaning ω}) ∧
        max 0 (μ.real branch - price D) ≤ μ.real {ω |
          anyTime (selectedMargin E required G false) role cue meaning ω ≤ t ∧
          (t : WithTop ℝ≥0) < anyTime (selectedMargin E required G true) role cue meaning ω} := by
  obtain ⟨good, hm, _, hp, hg⟩ := joint_certificate D hH
  refine ⟨good, hm, hp, ?_, ?_⟩
  · intro cue' meaning' branch hb test
    exact changing_earlier_transfer D good hm hp hg role cue' meaning' t ht branch hb test
  intro branch hb
  have hs : good ∩ branch ⊆ {ω |
      anyTime (selectedMargin E required G false) role cue meaning ω ≤ t ∧
      (t : WithTop ℝ≥0) < anyTime (selectedMargin E required G true) role cue meaning ω} := by
    rintro ω ⟨hω, hbranch⟩
    exact (earlier_from_bounds _ _ role cue meaning ω
      (selected_continuous E required G false ω) (selected_continuous E required G true ω)
      (fun s a i ↦ lowerMargin D false ω s a.val i)
      (fun s a i ↦ upperMargin D true ω s a.val i) t
      (fun a i ↦ (hg ω hω false t ht a.val i).1)
      (fun s hs a i ↦ (hg ω hω true s (hs.trans ht) a.val i).2)
      (hb ω hbranch).2).2 (hb ω hbranch).1
  exact ⟨hs, branch_transfer μ good branch _ hm hp hs⟩

/-- 23.7.29, AS2.7; L701. P/H: the same original-row paired finite
certificate and a declared valid fixed or updated role instrument, positive horizon.
Supplied steps: none. C: strictly negative coupled upper role margins for
every selected member at every time imply complete group absence on the
actual paths throughout [0,H]. Random branches lose the same one price.
The conclusion is absence everywhere, stronger than failure to synchronize;
empty selections and empty meaning sets keep their literal conventions. -/
@[clause "23.7" 29]
theorem result_23_7_29_L701 (hH : 0 < H) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - price D ≤ μ.real good ∧
      ChangingAbsenceOn (G := G) D good role ∧
      ∀ branch : Set Ω,
        (∀ ω ∈ branch, ∀ t ≤ H, ∀ a : G,
          margin role (cue a) (meaning a) (upperMargin D false ω t a.val) < 0) →
        (good ∩ branch ⊆ {ω | ∀ t ≤ H, ∀ a : G,
          margin role (cue a) (meaning a) (selectedMargin E required G false t ω a) < 0}) ∧
        max 0 (μ.real branch - price D) ≤ μ.real {ω | ∀ t ≤ H, ∀ a : G,
          margin role (cue a) (meaning a) (selectedMargin E required G false t ω a) < 0} := by
  obtain ⟨good, hm, _, hp, hg⟩ := joint_certificate D hH
  refine ⟨good, hm, hp, ?_, ?_⟩
  · intro cue' meaning' branch hb test
    exact changing_absence_transfer D good hm hp hg role cue' meaning' branch hb test
  intro branch hb
  have hs : good ∩ branch ⊆ {ω | ∀ t ≤ H, ∀ a : G,
      margin role (cue a) (meaning a) (selectedMargin E required G false t ω a) < 0} := by
    rintro ω ⟨hω, hbranch⟩ t ht a
    exact (margin_mono role (cue a) (meaning a)
      (fun i ↦ (hg ω hω false t ht a.val i).2)).trans_lt (hb ω hbranch t ht a)
  exact ⟨hs, branch_transfer μ good branch _ hm hp hs⟩

omit role in
/-- 23.7.30, AS2.4; L701. P: the actual selected group's cue-aware,
meaning-absent event on a stated closed interval in the complete native
world. H: the printed joint finite certificate and valid correspondences;
positive certificate horizon. Supplied steps: none. C: deriving the
sufficient lower-cue/strict-upper-meaning inclusion gives the clipped lower
probability, with one joint price and no independence. A singleton interval
is the printed fixed-time formula; an empty interval/group is vacuous. -/
@[clause "23.7" 30]
theorem result_23_7_30_L701 (hH : 0 < H) (side : Bool)
    (a b : ℝ≥0) (hb : b ≤ H) :
    max 0 (μ.real (certainUnrecognized cue meaning D side a b) - price D) ≤
      μ.real (groupUnrecognized (E := E) cue meaning side a b) := by
  obtain ⟨good, hm, _, hp, hg⟩ := joint_certificate D hH
  exact branch_transfer μ good _ _ hm hp
    (unrecognized_inclusions cue meaning D good hg side a b hb).1

omit role in
/-- 23.7.31, AS2.4; L701. P/H: the same native selected interval
event and printed joint certificate. Supplied steps: none. C: deriving
the necessary upper-cue/strict-lower-meaning inclusion gives its probability
at most min(1, possible-branch probability + Q). Both distributions and
the actual correlated group remain intact; the target event is not a premise. -/
@[clause "23.7" 31]
theorem result_23_7_31_L701 (hH : 0 < H) (side : Bool)
    (a b : ℝ≥0) (hb : b ≤ H) :
    μ.real (groupUnrecognized (E := E) cue meaning side a b) ≤
      min 1 (μ.real (possibleUnrecognized cue meaning D side a b) + price D) := by
  obtain ⟨good, hm, _, hp, hg⟩ := joint_certificate D hH
  exact upper_transfer μ good _ _ hm hp
    (unrecognized_inclusions cue meaning D good hg side a b hb).2

omit role [Finite J] in
/-- 23.7.32, AS2.4; L701. P: actual continuous adapted native
activities of any selected finite group, own bars and fixed declared valid
cue/meaning instrument. H: only the supplied complete native history.
Supplied steps: none. C: the actual whole-interval unrecognized event is
measurable. Empty meaning carriers, an empty selection, singleton intervals
and reversed endpoints are included. No discretized observation proxy or
certificate event replaces the selected interval event. -/
@[clause "23.7" 32]
theorem result_23_7_32_L701 (side : Bool) (a b : ℝ≥0) :
    MeasurableSet (groupUnrecognized (E := E) cue meaning side a b) :=
  groupUnrecognized_measurable cue meaning side a b

end
end MindFormal.A678NativeRoles
