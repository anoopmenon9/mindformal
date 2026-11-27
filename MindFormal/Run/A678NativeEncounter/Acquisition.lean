import MindFormal.Run.A678NativeEncounter.Learning

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open CountableScopeRepair OriginalWindows Filter ItoFiltration
open scoped NNReal ENNReal BigOperators Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

local notation "C" a => CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)
local notation "G" => GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)

/-- The price and QV are computed from differences of the actual original
rows. Both learned relation and activity probe differences are included by
choosing their coordinate weights. Cap/forcing/dose/localization failures
are added through the measurable enclosure, without independence. -/
structure DifferenceCertificate : Prop where
  tail : ∀ (a d : A) (c : (C a) → ℝ) (e : (C d) → ℝ) H τ,
    IsStoppingTime ℱ τ → ∀ b cap : ℝ, 0 ≤ cap → 0 < b →
    μ.real {ω | (∃ t ≤ H, b ≤ |differenceInnovation E E a d c e
        (stopTime (τ ω) t) ω|) ∧
      differenceBracket E E a d c e H τ ω ≤ ENNReal.ofReal cap} ≤
        CountableScopeRepair.rowPrice b cap
  qv : ∀ (a d : A) (c : (C a) → ℝ) (e : (C d) → ℝ) H τ, IsStoppingTime ℱ τ →
    TendstoInMeasure μ (BrownianFiltration.quadraticSum
      (fun t ω ↦ differenceInnovation E E a d c e (stopTime (τ ω) t) ω) H)
      atTop (fun ω ↦ (differenceBracket E E a d c e H τ ω).toReal)

/-- The full native race certificate on the same continuation. This is
the proved conditional certificate, not a supplied desired label or event. -/
def NativeRaces : Prop :=
  ∀ (H : ℝ≥0) (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
    ∀ d0 b L Δ radius ε : ℝ, 0 ≤ d0 → 0 < b → 0 ≤ L → 0 ≤ Δ →
    ∀ (cap : G → ℝ), (∀ c, 0 ≤ cap c) →
    ∀ enclosure : Set Ω, MeasurableSet enclosure → 1 - ε ≤ μ.real enclosure →
    ∀ _budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap,
    2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius →
    ∀ (count : A → Bool → ℕ)
      (margins : ∀ ω ∈ enclosure, ∀ a c,
        EventMargins E R ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H))),
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, CountableScopeRepair.rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ enclosure,
        (∀ a c k, k < count a c → ∃ t ∈ Icc ((margins ω henc a c).L k)
          ((margins ω henc a c).U k),
          (E.observed.records H ω a c).val.val k =
            (t, Sum.inl ((margins ω henc a c).label k)) ∧
          E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c) ∧
        (∀ t : ℝ≥0, t ≤ H → E.observed.rawMode t ω = fun a ↦
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t)

/-- Complete conditional acquisition: the actual moving writer at every
training/probe cut, its original difference-row noise theory, and the full
native label certificate with all intervening writers and interface costs. -/
def NativeAcquisition : Prop :=
  (∀ (a : A) (S H : ℝ≥0), ∀ᵐ ω ∂μ, ∃ P : SharpPath (N a) (n a) (V a) (Λ a),
    Identifies E a ω P ∧ MovingWriter (shiftPath P S) ∧
    ∀ c, ∃ ξ : ℝ → ℝ, Continuous ξ ∧ ∀ t ∈ Icc 0 (H : ℝ),
      ξ t = (shiftPath P S).driver t.toNNReal c) ∧
  DifferenceCertificate E ∧ NativeRaces E

theorem native_acquisition (floor : A674GeneralNoise.FloorOnly E) : NativeAcquisition E := by
  refine ⟨native_moving_writer E floor, ⟨?_, ?_⟩, ?_⟩
  · intro a d c e H τ ht b cap hc hb
    exact difference_tail E E a d c e H τ ht hc hb
  · intro a d c e H τ ht
    exact difference_quadratic_variation E E a d c e H τ ht
  · intro H R τ ht d0 b L Δ radius ε h0 hb hL hΔ cap hc enc hm he budget close count margins
    exact complete_native_labels E R floor τ ht h0 hb hL hΔ cap hc enc hm he budget close
      count margins

end
end MindFormal.A678NativeEncounter
