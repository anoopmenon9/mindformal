import MindFormal.Tools.A678NativeRoles.FinitePerformance
import MindFormal.Tools.A630EncounterLaws.ScalarReference

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The squared score is evaluated on a separately declared probe event. -/
def squaredLoss {X : Type*} (event : Set X) (forecast : ℝ) (x : X) : ℝ :=
  (forecast - event.indicator (fun _ ↦ (1 : ℝ)) x)^2

theorem squaredLoss_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {event : Set X}
    (he : MeasurableSet event) (forecast : ℝ) :
    Integrable (squaredLoss event forecast) ν := by
  have h : squaredLoss event forecast = fun x ↦
      forecast^2 + (1 - 2*forecast) * event.indicator (fun _ ↦ (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ event
    · simp [squaredLoss, hx]
      ring
    · simp [squaredLoss, hx]
  rw [h]
  exact (integrable_const _).add (((integrable_const (1 : ℝ)).indicator he).const_mul _)

theorem squaredLoss_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {event : Set X}
    (he : MeasurableSet event) (forecast : ℝ) :
    (∫ x, squaredLoss event forecast x ∂ν) =
      ν.real event * (1 - ν.real event) + (forecast - ν.real event)^2 := by
  have h : squaredLoss event forecast = fun x ↦
      forecast^2 + (1 - 2*forecast) * event.indicator (fun _ ↦ (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ event
    · simp [squaredLoss, hx]
      ring
    · simp [squaredLoss, hx]
  rw [h, integral_add (integrable_const _)
    (((integrable_const (1 : ℝ)).indicator he).const_mul _), integral_const_mul]
  have hi : (∫ x, event.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) = ν.real event := by
    simpa using integral_indicator_const (μ := ν) (1 : ℝ) he
  rw [hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem common_probe {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {event : Set X}
    (he : MeasurableSet event) (hL hC : ℝ) :
    (∫ x, squaredLoss event hL x ∂ν) - (∫ x, squaredLoss event hC x ∂ν) =
      (hL - ν.real event)^2 - (hC - ν.real event)^2 := by
  rw [squaredLoss_integral ν he, squaredLoss_integral ν he]
  ring

def payoffGap (reward cost safe forecast : ℝ) : ℝ :=
  (reward + cost)*forecast - cost - safe

theorem payoff_threshold {reward cost safe forecast : ℝ}
    (hden : 0 < reward + cost) :
    0 < payoffGap reward cost safe forecast ↔
      (cost + safe)/(reward + cost) < forecast := by
  rw [div_lt_iff₀ hden]
  unfold payoffGap
  constructor <;> intro h <;> nlinarith

def acquiredMean (ρ target initial : ℝ) (n : ℕ) : ℝ :=
  target + (initial - target)*ρ^n

theorem acquiredMean_zero (ρ target initial : ℝ) :
    acquiredMean ρ target initial 0 = initial := by simp [acquiredMean]

theorem acquiredMean_step (ρ target initial : ℝ) (n : ℕ) :
    acquiredMean ρ target initial (n+1) =
      ρ * acquiredMean ρ target initial n + (1-ρ)*target := by
  simp only [acquiredMean, pow_succ]
  ring

theorem acquiredMean_unique (ρ target initial : ℝ) (z : ℕ → ℝ)
    (hz : z 0 = initial)
    (step : ∀ n, z (n + 1) = ρ * z n + (1 - ρ) * target) :
    ∀ n, z n = acquiredMean ρ target initial n := by
  intro n
  induction n with
  | zero => simpa [acquiredMean] using hz
  | succ n ih => rw [step, ih, acquiredMean_step]

theorem acquiredMean_increment (ρ target initial : ℝ) (n : ℕ) :
    acquiredMean ρ target initial (n+1) - acquiredMean ρ target initial n =
      (1-ρ)*ρ^n*(target-initial) := by
  simp only [acquiredMean, pow_succ]
  ring

theorem acquiredMean_error (ρ target initial : ℝ) (n : ℕ) :
    |acquiredMean ρ target initial n - target| = |initial-target| * |ρ|^n := by
  simp [acquiredMean, abs_mul, abs_pow]

theorem native_scalar_retentions (P : A630EncounterLaws.ScalarReference)
    {C : Type*} [Fintype C] [Nonempty C] :
    (0 < P.rhoPlus (C := C) ∧ P.rhoPlus (C := C) < 1) ∧
    (0 < P.rhoMinus (C := C) ∧ P.rhoMinus (C := C) < 1) := P.retentions

/-- Forecast perturbations and return perturbations have different prices. -/
theorem squaredLoss_lipschitz {x y b : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : b = 0 ∨ b = 1) : |(x-b)^2-(y-b)^2| ≤ 2*|x-y| := by
  have hf : (x-b)^2-(y-b)^2 = (x-y)*(x+y-2*b) := by ring
  rw [hf, abs_mul]
  have hm : |x+y-2*b| ≤ 2 := by
    rw [abs_le]
    rcases hb with rfl | rfl <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  nlinarith [abs_nonneg (x-y)]

end
end MindFormal.A695GamesRoles
