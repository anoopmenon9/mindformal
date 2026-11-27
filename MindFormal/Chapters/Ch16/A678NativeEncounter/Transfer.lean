import MindTag
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter

noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)

local notation "G" => GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)

/-- 19.13.19, OM1.8; L679. P: every supplied well-posed finite native
population, every complete-state coordinate, the specified checked reference
and its original finite Brownian loading. H: the printed full local writer
and cumulative interface discrepancy, initial discrepancy, stopped original
difference-row brackets, and strict region clearance; any initial, cap or
reference failure is included once in the common enclosure bill. Supplied
proof steps: none. C: one measurable event of mass at least one minus the
truncated sum of those failures and the coordinate exponential prices has
the displayed full moving-state tube and excludes first contact. Reflection
is only at the activity zero faces; W and all value kinds remain signed and
unbounded. Reference paths may retain Gaussian rows or frozen pieces, whose
entire writer discrepancy is charged. Empty groups and zero horizon are
included. Cross variation is the square of the difference of the original
rows, with zero bracket priced at zero and no coordinate independence. -/
@[clause "19.13" 19]
theorem result_19_13_19_L679 (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : G → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius :=
  complete_transfer E R floor τ hτ hd0 hb hL hΔ cap hc enclosure hm he budget close

/-- 19.13.20, section 5; L679. P: the same complete native population and
checked comparison, with finitely many native focus/action event windows
and all full guard/score margins. H: OM1.8's complete writer/interface cost
and clearance, awareness-containing focus guards, no earlier qualification,
strict rival order, endpoint qualification and refractory reserves. The
writer cost includes every pulse start/expiry and scheduled return boundary
and any uncontrolled world amplification. Supplied proof steps: none.
C: on the derived tube event, all declared native labels agree inside
their windows; actual release times follow the selected records, and raw
pulses are exactly those records with the inherited unfinished pulses.
Boundary_error gives the same window error for pulse expiries and delayed
returns. No actual winning event, tube, eligibility or frozen writer is
assumed; native_labels proves first-event selection and release induction. -/
@[clause "19.13" 20]
theorem result_19_13_20_L679 (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : G → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (count : A → Bool → ℕ)
    (margins : ∀ ω ∈ enclosure, ∀ a c,
      EventMargins E R ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H))) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ enclosure,
        (∀ a c k, k < count a c → ∃ t ∈ Icc ((margins ω henc a c).L k)
          ((margins ω henc a c).U k),
          (E.observed.records H ω a c).val.val k =
            (t, Sum.inl ((margins ω henc a c).label k)) ∧
          E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c) ∧
        (∀ t : ℝ≥0, t ≤ H → E.observed.rawMode t ω = fun a ↦
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t) :=
  complete_native_labels E R floor τ hτ hd0 hb hL hΔ cap hc enclosure hm he budget close
    count margins

end
end MindFormal.A678NativeEncounter
