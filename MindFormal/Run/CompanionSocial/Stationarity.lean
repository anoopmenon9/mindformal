import MindFormal.Run.CompanionSocial.HiddenMinds
import MindFormal.Tools.CompanionSocial.Drift

set_option linter.style.header false

namespace MindFormal.CompanionSocial.DriftingWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory HiddenMinds
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared exogenous world carries a nonnegative-integer counter,
advancing once per unit observation interval. It ignores the mind's acts
and supplies the admitted zero sensed-input process. This coordinate is
part of the WORLD state, not a bounded neural variable. -/
def worldCounter (initial time : ℕ) : ℕ := initial + time

theorem worldCounter_step (z n : ℕ) :
    worldCounter z (n + 1) = Nat.succ (worldCounter z n) := by
  simp only [worldCounter, Nat.add_succ]

/-- Full physical coordinates and both actual clock histories, with the
sample time retained for the native release/eligibility clocks. -/
abbrev NativeSnapshot := PhysicalState 1 2 Unit Unit × (ℝ≥0 × ClockHistories 1)

abbrev JointSnapshot := NativeSnapshot × ℕ

/-- Actual global admitted run on the original Brownian ground; the
declared world counter is carried alongside it, rather than replacing
the physical state, native clocks, or original innovations. -/
def snapshot (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (n : ℕ) (p : Ω × ℕ) : JointSnapshot :=
  (((run 0 G hG (PortProtocol.zero G) p.1).path n,
      (n, ((run 0 G hG (PortProtocol.zero G) p.1).toFinite n).coupledHistory)),
    worldCounter p.2 n)

theorem snapshot_measurable (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (n : ℕ) : Measurable (snapshot G hG n) := by
  let S := (data 0 G hG (PortProtocol.zero G)).toPhysicalNoiseData
  have had := physicalBrownian_adapted_stopping S
  have hp : Measurable (fun ω : Ω ↦
      (run 0 G hG (PortProtocol.zero G) ω).path n) :=
    (had.1 n).mono (S.filtration.le n) le_rfl
  have hh : Measurable (fun ω : Ω ↦
      ((run 0 G hG (PortProtocol.zero G) ω).toFinite n).coupledHistory) :=
    (had.2.1 n).mono (S.filtration.le n) le_rfl
  exact ((hp.comp measurable_fst).prodMk
    (measurable_const.prodMk (hh.comp measurable_fst))).prodMk
    ((measurable_of_countable (fun z : ℕ ↦ worldCounter z n)).comp measurable_snd)

theorem snapshot_world_step (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (n : ℕ) (p : Ω × ℕ) :
    (snapshot G hG (n + 1) p).2 = Nat.succ (snapshot G hG n p).2 :=
  worldCounter_step p.2 n

/-- A deterministic entering counter gives the drifting-world witness
on the EXACT original admitted probability space, without enlargement. -/
def originalSnapshot (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (n : ℕ) (ω : Ω) : JointSnapshot := snapshot G hG n (ω, 0)

theorem originalSnapshot_measurable (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (n : ℕ) :
    Measurable (originalSnapshot G hG n) :=
  (snapshot_measurable G hG n).comp (measurable_id.prodMk measurable_const)

theorem native_original_laws_differ (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (n : ℕ) :
    G.μ.map (originalSnapshot G hG n) ≠ G.μ.map (originalSnapshot G hG (n + 1)) := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact drifting_records_different G.μ _ _ (originalSnapshot_measurable G hG n)
    (originalSnapshot_measurable G hG (n + 1)) Prod.snd measurable_snd
    (fun ω ↦ snapshot_world_step G hG n (ω, 0))

/-- Every entering joint law fails time stationarity, even allowing
arbitrary dependence between world state and the original randomness.
For a Brownian experiment choose its first marginal equal to G.μ; product
laws G.μ.prod η are included for every entering counter probability η. -/
theorem native_joint_laws_differ (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (ρ : Measure (Ω × ℕ)) [IsProbabilityMeasure ρ]
    (n : ℕ) : ρ.map (snapshot G hG n) ≠ ρ.map (snapshot G hG (n + 1)) :=
  drifting_records_different ρ _ _ (snapshot_measurable G hG n)
    (snapshot_measurable G hG (n + 1)) Prod.snd measurable_snd
    (snapshot_world_step G hG n)

/-- Any homogeneous joint kernel compatible with THIS declared world
update has no invariant probability on the complete snapshot space,
regardless of the mind's conditional dynamics. No minorization is asserted. -/
theorem native_kernel_no_invariant (κ : Kernel JointSnapshot JointSnapshot)
    (world_update : ∀ x, (κ x).map Prod.snd = Measure.dirac (Nat.succ x.2)) :
    ¬ ∃ π : Measure JointSnapshot, IsProbabilityMeasure π ∧ κ ∘ₘ π = π :=
  drifting_kernel_no_invariant κ Prod.snd measurable_snd world_update

end
end MindFormal.CompanionSocial.DriftingWorld
