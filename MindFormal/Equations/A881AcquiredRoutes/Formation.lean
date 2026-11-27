import MindFormal.Tools.A881AcquiredRoutes.RampBank
import MindFormal.Equations.CompanionNoisePilot.Completion
set_option linter.style.header false

/-! The R1c/R9 path in the original coordinate arrays. Values start at
zero; III is verified through zero primary delivery and identity response,
not removed. This module makes no claim that an innovation-free path is
an actual stochastic realization. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
open scoped BigOperators

variable {N n : ℕ} {T : Type*}

def formationData (p : ActivityParameters) (β m ρ d : ℝ)
    (η : Fin n → ℝ) (τ : T → ℝ) (primary : Fin n → Fin N) :
    MindDriftData (Fin N) n T Unit where
  activity := p
  transform := CompanionNoisePilot.pilotTransform
  β := β
  η := η
  τ := τ
  rate _ := ρ
  drive u q _ := u + d * q
  residue _ := 0
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u b := u (primary b)
  response δ := δ
  gain _ := m

def formationState (m β ρ t₀ : ℝ) (a U : Fin N → ℝ) (t : ℝ) :
    MindState (Fin N) n T Unit :=
  Sum.elim (fun ij => rampRelation m β ρ t₀ a U t ij.1 ij.2)
    (Sum.elim (fun i => a i * ramp t₀ t)
      (Sum.elim (fun _ => 0) (fun il => a il.1 * traceRamp ρ t₀ t)))

theorem formationState_continuous (m β ρ t₀ : ℝ) (a U : Fin N → ℝ) :
    Continuous (formationState (n := n) (T := T) m β ρ t₀ a U) := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact continuous_const.mul (rampRow_continuous m β ρ t₀ a U ij.1)
  · exact continuous_const.mul (ramp_continuous t₀)
  · exact continuous_const
  · exact continuous_const.mul (traceRamp_continuous ρ t₀)

theorem formationState_zero (m β ρ t₀ : ℝ) (a U : Fin N → ℝ) :
    formationState (n := n) (T := T) m β ρ t₀ a U 0 = 0 := by
  ext c
  rcases c with ij | (i | (iba | il))
  · exact rampRelation_zero m β ρ t₀ a U ij.1 ij.2
  · simp [formationState, ramp]
  · rfl
  · simp [formationState, traceRamp_zero]

theorem formationState_physical {m β ρ t₀ : ℝ} (hρ : 0 ≤ ρ) (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (formationState (n := n) (T := T) m β ρ t₀ a U t) := by
  constructor
  · intro i
    exact mul_nonneg (ha i) (ramp_bounds ht₀ ht).1
  · intro i l
    exact mul_nonneg (ha i) (traceRamp_nonnegative hρ ht₀ ht)

/-- All rows, including diagonal entries, solve literal assembled II. -/
theorem formation_full_II (p : ActivityParameters) (β m ρ d t₀ : ℝ)
    (η : Fin n → ℝ) (τ : T → ℝ) (primary : Fin n → Fin N)
    (a U : Fin N → ℝ) (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun s => mindRelation (formationState (n := n) (T := T) m β ρ t₀ a U s) i j)
      (assembledDrift (formationData p β m ρ d η τ primary) U 0
        (formationState m β ρ t₀ a U t) (.inl (i, j))) t := by
  change HasDerivAt (fun s => rampRelation m β ρ t₀ a U s i j) _ t
  apply (rampRelation_full_II m β ρ t₀ a U i j t).congr_deriv
  simp only [assembledDrift, formationData, formationState, mindTrace, mindRelation,
    mindActivity, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero]
  ring

theorem formation_D4 (p : ActivityParameters) (β m ρ d t₀ : ℝ)
    (η : Fin n → ℝ) (τ : T → ℝ) (primary : Fin n → Fin N)
    (a U : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => mindTrace (formationState (n := n) (T := T) m β ρ t₀ a U s) i ())
      (assembledDrift (formationData p β m ρ d η τ primary) U 0
        (formationState m β ρ t₀ a U t) (.inr (.inr (.inr (i, ()))))) t := by
  apply ((traceRamp_derivative ρ t₀ t).const_mul (a i)).congr_deriv
  simp only [assembledDrift, formationData, formationState, mindTrace, mindActivity,
    Sum.elim_inl, Sum.elim_inr]
  ring

/-- Zero reference III follows from the actual residual and k(0)=0.
No hypothesis sets any actual value innovation to zero. -/
theorem formation_III_zero (p : ActivityParameters) (β m ρ d t₀ : ℝ)
    (η : Fin n → ℝ) (τ : T → ℝ) (primary : Fin n → Fin N)
    (a U : Fin N → ℝ) (hprimary : ∀ b, U (primary b) = 0)
    (i : Fin N) (b : Fin n) (h : T) (t : ℝ) :
    HasDerivAt (fun s => mindValue (formationState (n := n) (T := T) m β ρ t₀ a U s) i b h)
      (assembledDrift (formationData p β m ρ d η τ primary) U 0
        (formationState m β ρ t₀ a U t) (.inr (.inr (.inl (i, b, h))))) t := by
  simpa only [assembledDrift, assembledResidual, formationData, formationState,
    mindValue, Sum.elim_inl, Sum.elim_inr, hprimary, mul_zero, Finset.sum_const_zero,
    add_zero] using hasDerivAt_const t (0 : ℝ)

end
end MindFormal.A881AcquiredRoutes
