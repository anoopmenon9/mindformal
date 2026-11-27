import MindFormal.Tools.A881NativeBudgets.RoundConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory Filter Topology

/-- The specified comparison calculation, including its continuous rounds,
preparation, exact maximum and finite-visit sum. Native realization and the
finite errors are separate conclusions in the native consumer. -/
structure RoundCalculation (ν ρ b a xₑ : ℝ) (n : ℕ) : Prop where
  one_round : ∀ l, expConv ν l (visitTarget 0 ρ b) ((n : ℝ) * ρ) =
    (b + (l - b) * Real.exp (-(ν * ρ))) * Real.exp (-((n : ℝ) - 1) * (ν * ρ))
  affine : ∀ l, roundMap (ν * ρ) b n l = roundMinimum (ν * ρ) b n +
    roundMultiplier (ν * ρ) n * (l - roundMinimum (ν * ρ) b n)
  multiplier : 0 < roundMultiplier (ν * ρ) n ∧ roundMultiplier (ν * ρ) n < 1
  limit : ∀ l, Tendsto (roundSequence (ν * ρ) b n l) atTop (𝓝 (roundMinimum (ν * ρ) b n))
  monotone : ∀ l, (l ≤ roundMinimum (ν * ρ) b n → Monotone (roundSequence (ν * ρ) b n l)) ∧
    (roundMinimum (ν * ρ) b n ≤ l → Antitone (roundSequence (ν * ρ) b n l))
  initial_wait : ∀ (R : ℝ → ℝ) wait, 0 ≤ wait →
    (∀ u ∈ Ioc 0 wait, R u = 0) → expConv ν xₑ R wait = xₑ * Real.exp (-ν * wait)
  preparation_interval : ∀ (R : ℝ → ℝ) wait, 0 ≤ wait →
    (∀ u ∈ Ioc 0 wait, R u = 0) →
    ((∀ u ∈ Icc (0 : ℝ) wait, a ≤ expConv ν xₑ R u) ↔
      a ≤ xₑ * Real.exp (-ν * wait))
  all_waits : (∀ i : Fin n, a ≤ xₑ * Real.exp (-ν * ((i : ℝ) * ρ))) ↔
    a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * (ν * ρ))
  sequence : ∀ (R : ℝ → ℝ) wait, 0 ≤ wait →
    (∀ s t, IntervalIntegrable R volume s t) → (∀ u ∈ Ioc 0 wait, R u = 0) →
    (∀ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) ((n : ℝ) * ρ),
      R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u) = visitTarget 0 ρ b u) →
    ∀ k : ℕ, expConv ν xₑ R (wait + (k : ℝ) * ((n : ℝ) * ρ)) =
      roundSequence (ν * ρ) b n (xₑ * Real.exp (-ν * wait)) k
  maintenance : ∀ (R : ℝ → ℝ) wait, 0 ≤ wait →
    (∀ s t, IntervalIntegrable R volume s t) → (∀ u ∈ Ioc 0 wait, R u = 0) →
    (∀ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) ((n : ℝ) * ρ),
      R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u) = visitTarget 0 ρ b u) →
    ((∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) ((n : ℝ) * ρ),
      a ≤ expConv ν xₑ R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u)) ↔
        a ≤ xₑ * Real.exp (-ν * wait) ∧ a ≤ roundMinimum (ν * ρ) b n)
  maximum : ∀ m : ℕ, 0 < m →
    (m ≤ roundMaximum (ν * ρ) b a xₑ ↔ a ≤ roundMinimum (ν * ρ) b m ∧
      a ≤ xₑ * Real.exp (-((m : ℝ) - 1) * (ν * ρ)))
  integer_maximum : (roundMaximum (ν * ρ) b a xₑ : ℤ) = max 0
    ⌊min (Real.log (1 + (b / a) * (Real.exp (ν * ρ) - 1)) / (ν * ρ))
      (1 + Real.log (xₑ / a) / (ν * ρ))⌋
  capped_maximum : ∀ N m : ℕ, (m ≤ N ∧ (m = 0 ∨
    (a ≤ roundMinimum (ν * ρ) b m ∧
      a ≤ xₑ * Real.exp (-((m : ℝ) - 1) * (ν * ρ))))) ↔
        m ≤ min N (roundMaximum (ν * ρ) b a xₑ)
  finite_visits : ∀ (m : ℕ) (cut height : Fin m → ℝ) D, 0 ≤ D → (∀ k, 0 ≤ cut k) →
    expConv ν xₑ (visitsTarget cut height ρ) D = xₑ * Real.exp (-ν * D) +
      ∑ k, if cut k < D then height k *
        (Real.exp (-ν * (D - min D (cut k + ρ))) - Real.exp (-ν * (D - cut k))) else 0

theorem round_calculation {ν ρ b a xₑ : ℝ} {n : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (hb : 0 < b) (ha : 0 < a) (hx : a ≤ xₑ) :
    RoundCalculation ν ρ b a xₑ n where
  one_round := expConv_one_round hν hρ hn
  affine := round_affine (mul_pos hν hρ) hn
  multiplier := round_multiplier_bounds (mul_pos hν hρ) hn
  limit := round_sequence_limit (mul_pos hν hρ) hn
  monotone := round_sequence_monotone (mul_pos hν hρ) hn
  initial_wait := fun _ _ hw hh ↦ expConv_initial_wait hν hw hh
  preparation_interval := fun _ _ hw hh ↦ initial_wait_maintenance hν hw (ha.le.trans hx) hh
  all_waits := all_initial_waits_iff hν hρ hn (ha.le.trans hx)
  sequence := fun R _ hw hi hbefore hphase ↦
    expConv_round_sequence R hν hρ hn hw hi hbefore hphase
  maintenance := fun R _ hw hi hbefore hphase ↦
    comparison_round_maintenance R hν hρ hn hw ha.le hb.le hi hbefore hphase
  maximum := fun _ hm ↦ round_maximum_iff (mul_pos hν hρ) hb ha hx hm
  integer_maximum := round_maximum_integer _ _ _ _
  capped_maximum := fun N ↦ (capped_round_maximum N (mul_pos hν hρ) hb ha hx).1
  finite_visits := fun _ cut height _ hD hc ↦ expConv_visits hν hρ.le hD cut height hc xₑ

end
end MindFormal.A881NativeBudgets
