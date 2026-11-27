import MindFormal.Run.A630MenuSearch.ChainRate
import MindFormal.Run.A630MenuSearch.SmoothIto
import MindFormal.Run.A630MenuSearch.ActualInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

section Reference
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The full SB1 coefficient, with the drive's world derivative and all
value kinds/horizons, the residue derivative, and both native writers. -/
def completeRate (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (du dR : ℝ) : ℝ :=
  stateFirst (driveBranch d (q i)) (driveProjection i (liftState (u i) s)) none*du+
    (∑ b, ∑ τ, stateFirst (driveBranch d (q i))
      (driveProjection i (liftState (u i) s)) (some (b,τ))*
      (d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s τ) b))+
    dR+∑ j, (mindActivity s j*assembledDrift d u q s (.inl (i,j))+
      d.activity.ν*mindRelation s i j*
        (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j-
          mindActivity s j))

theorem smooth_reference_coefficient (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (du dR : ℝ)
    (hD : ContDiff ℝ 2 (driveBranch d (q i))) :
    fderiv ℝ (smoothInput d (q i) i) (liftState (u i) s)
      (referenceVelocity d u q s du)+dR = completeRate d u q s i du dR := by
  rw [smoothInput_first hD, drive_first_full]
  let F := driveBranch d (q i)
  let z := driveProjection i (liftState (u i) s)
  have hj : (∑ j, (mindRelation s i j*(d.activity.ν*
      (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j-
        mindActivity s j))+mindActivity s j*assembledDrift d u q s (.inl (i,j)))) =
      ∑ j, (mindActivity s j*assembledDrift d u q s (.inl (i,j))+
        d.activity.ν*mindRelation s i j*
          (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j-
            mindActivity s j)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  change stateFirst F z none*du+
    (∑ b, ∑ τ, stateFirst F z (some (b,τ))*
      (d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s τ) b))+
    (∑ j, (mindRelation s i j*(d.activity.ν*
      (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j-
        mindActivity s j))+mindActivity s j*assembledDrift d u q s (.inl (i,j))))+
    dR = completeRate d u q s i du dR
  rw [hj]
  dsimp only [completeRate,F,z]
  ring

end Reference

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

/-- The smooth read is the actual raw input on a branch of fixed native
attention. The only extra data are the printed world continuity and hold;
no read identity or target conclusion is an input. -/
theorem smooth_actual_read
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω))
    {q : ℝ} (hq : ∀ᵐ ω ∂μ, ∀ t,
      E.observed.rawMode (min (min t H) (w.time ω)) ω a i = q) :
    ∀ᵐ ω ∂μ, ∀ t,
      augmentedRead a i (E.observed.member a).drift q (augmentedState E w a i t ω) =
        windowRaw E w a i t ω := by
  filter_upwards [continuousPatch_ae hc,hq] with ω he hm t
  have hs : augmentedState E w a i t ω =
      liftState (windowInput E w a i t ω) (A595Trade.windowState E w a t ω) := by
    funext c
    cases c with
    | none => exact he t
    | some c => rfl
  rw [hs]
  change smoothInput (E.observed.member a).drift q i
      (liftState (windowInput E w a i t ω) (A595Trade.windowState E w a t ω))+
    (E.observed.member a).drift.residue
      (mindTrace (A595Trade.windowState E w a t ω) i) = _
  have hh := lifted_raw_read (E.observed.member a).drift
    (E.observed.input (min (min t H) (w.time ω)) ω a)
    (E.observed.rawMode (min (min t H) (w.time ω)) ω a)
    (A595Trade.windowState E w a t ω) i
  rw [hm t] at hh
  exact hh.symm

end
end MindFormal.A630MenuSearch
