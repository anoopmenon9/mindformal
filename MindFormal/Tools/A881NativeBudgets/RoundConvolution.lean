import MindFormal.Tools.A881NativeBudgets.Visits
import MindFormal.Tools.A881NativeBudgets.RoundMap
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory

/-- Solving the complete visit and wait produces exactly the affine map. -/
theorem expConv_one_round {ν ρ b : ℝ} {n : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (l : ℝ) :
    expConv ν l (visitTarget 0 ρ b) ((n : ℝ) * ρ) = roundMap (ν * ρ) b n l := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < (n : ℝ) * ρ := mul_pos (by positivity) hρ
  have hρD : ρ ≤ (n : ℝ) * ρ := by nlinarith
  have hi : expConv ν l (visitTarget 0 ρ b) ((n : ℝ) * ρ) =
      Real.exp (-ν * ((n : ℝ) * ρ)) * l +
        expConv ν 0 (visitTarget 0 ρ b) ((n : ℝ) * ρ) := by
    simp only [expConv]
    ring
  rw [hi, expConv_visit hν le_rfl hρ.le hD.le, ite_eq_left hD,
    zero_add, min_eq_right hρD, sub_zero]
  have he : Real.exp (-ν * ((n : ℝ) * ρ)) =
      Real.exp (-(ν * ρ)) * Real.exp (-((n : ℝ) - 1) * (ν * ρ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hw : -ν * ((n : ℝ) * ρ - ρ) = -((n : ℝ) - 1) * (ν * ρ) := by ring
  rw [he, hw]
  dsimp [roundMap]
  ring

/-- Initial waits are part of preparation, not an entering-state reset. -/
theorem expConv_initial_wait {ν xₑ wait : ℝ} {R : ℝ → ℝ}
    (hν : 0 < ν) (hw : 0 ≤ wait) (hR : ∀ u ∈ Ioc 0 wait, R u = 0) :
    expConv ν xₑ R wait = xₑ * Real.exp (-ν * wait) := by
  rw [A617Judgment.Episodes.expConv_congr_on_Ioc ν xₑ hw hR,
    A640SharedReports.expConv_constant hν]
  ring

theorem initial_wait_maintenance {ν xₑ wait a : ℝ} {R : ℝ → ℝ}
    (hν : 0 < ν) (hw : 0 ≤ wait) (hx : 0 ≤ xₑ)
    (hR : ∀ u ∈ Ioc 0 wait, R u = 0) :
    (∀ u ∈ Icc (0 : ℝ) wait, a ≤ expConv ν xₑ R u) ↔
      a ≤ xₑ * Real.exp (-ν * wait) := by
  constructor
  · intro hh
    simpa only [expConv_initial_wait hν hw hR] using hh wait ⟨hw, le_rfl⟩
  · intro hh u hu
    rw [expConv_initial_wait hν hu.1 (fun s hs ↦ hR s ⟨hs.1, hs.2.trans hu.2⟩)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hu.2])) hx)

/-- Literal periodic comparison targets give the full repeated affine
sequence, including the first wait and every subsequent complete round. -/
theorem expConv_round_sequence {ν ρ b xₑ wait : ℝ} {n : ℕ} (R : ℝ → ℝ)
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (hw : 0 ≤ wait)
    (hR : ∀ s t, IntervalIntegrable R volume s t)
    (hbefore : ∀ u ∈ Ioc 0 wait, R u = 0)
    (hphase : ∀ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) ((n : ℝ) * ρ),
      R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u) = visitTarget 0 ρ b u) :
    ∀ k : ℕ, expConv ν xₑ R (wait + (k : ℝ) * ((n : ℝ) * ρ)) =
      roundSequence (ν * ρ) b n (xₑ * Real.exp (-ν * wait)) k := by
  intro k
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, round_sequence_initial] using
      expConv_initial_wait hν hw hbefore
  | succ k ih =>
    let c := wait + (k : ℝ) * ((n : ℝ) * ρ)
    have hr := A595Carried.expConv_restart (ν := ν) (x := xₑ)
      (a := c) (t := (n : ℝ) * ρ) R (hR 0 c) (hR c (c + (n : ℝ) * ρ))
    have hp : expConv ν (expConv ν xₑ R c) (fun u ↦ R (c + u)) ((n : ℝ) * ρ) =
        expConv ν (expConv ν xₑ R c) (visitTarget 0 ρ b) ((n : ℝ) * ρ) :=
      A617Judgment.Episodes.expConv_congr_on_Ioc _ _
        (mul_nonneg (Nat.cast_nonneg n) hρ.le) (hphase k)
    rw [hp, expConv_one_round hν hρ hn, show expConv ν xₑ R c =
      roundSequence (ν * ρ) b n (xₑ * Real.exp (-ν * wait)) k from ih,
      ← round_sequence_succ (mul_pos hν hρ) hn] at hr
    convert hr using 1
    congr 1
    dsimp [c]
    push_cast
    ring

/-- Both exact source inequalities are necessary and sufficient for the
comparison's activities before all selected visits. -/
theorem comparison_previsit_maintenance {ν ρ b xₑ wait a : ℝ} {n : ℕ} (R : ℝ → ℝ)
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (hw : 0 ≤ wait)
    (hR : ∀ s t, IntervalIntegrable R volume s t)
    (hbefore : ∀ u ∈ Ioc 0 wait, R u = 0)
    (hphase : ∀ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) ((n : ℝ) * ρ),
      R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u) = visitTarget 0 ρ b u) :
    (∀ k : ℕ, a ≤ expConv ν xₑ R (wait + (k : ℝ) * ((n : ℝ) * ρ))) ↔
      a ≤ xₑ * Real.exp (-ν * wait) ∧ a ≤ roundMinimum (ν * ρ) b n := by
  simp_rw [expConv_round_sequence R hν hρ hn hw hR hbefore hphase]
  exact round_maintenance_iff (mul_pos hν hρ) hn

theorem round_minimum_le_height {τ b : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hb : 0 ≤ b) (hn : 0 < n) : roundMinimum τ b n ≤ b := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < Real.exp ((n : ℝ) * τ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))
  have he : Real.exp τ ≤ Real.exp ((n : ℝ) * τ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [roundMinimum, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left (by linarith) hb

/-- Within a visit the solution is between its initial value and the visit
target; in the subsequent wait its minimum is at the next pre-visit time. -/
theorem expConv_within_round {ν ρ b a l u : ℝ} {n : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hl : a ≤ l) (hb : a ≤ b)
    (hend : a ≤ roundMap (ν * ρ) b n l)
    (hu : u ∈ Icc (0 : ℝ) ((n : ℝ) * ρ)) :
    a ≤ expConv ν l (visitTarget 0 ρ b) u := by
  by_cases hut : u ≤ ρ
  · have hc : ∀ s ∈ Ioc (0 : ℝ) u, visitTarget 0 ρ b s = b := by
      intro s hs
      simp only [visitTarget, Page.stepJump]
      rw [ite_eq_left hs.1,
        ite_eq_right (not_lt.mpr (by linarith [hs.2] : s ≤ 0 + ρ))]
      ring
    rw [A617Judgment.Episodes.expConv_congr_on_Ioc _ _ hu.1 hc,
      A640SharedReports.expConv_constant hν]
    have he0 := (Real.exp_pos (-ν * u)).le
    have he1 : Real.exp (-ν * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hb)]
  · have hru : ρ ≤ u := (lt_of_not_ge hut).le
    have hu0 : 0 < u := hρ.trans_le hru
    have hsplit : expConv ν l (visitTarget 0 ρ b) u =
        Real.exp (-ν * u) * l + expConv ν 0 (visitTarget 0 ρ b) u := by
      simp only [expConv]
      ring
    rw [hsplit, expConv_visit hν le_rfl hρ.le hu.1,
      ite_eq_left hu0, zero_add, min_eq_right hru, sub_zero]
    have he : Real.exp (-ν * u) =
        Real.exp (-(ν * ρ)) * Real.exp (-ν * (u - ρ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hp : 0 ≤ b + (l - b) * Real.exp (-(ν * ρ)) := by
      have hq0 := (Real.exp_pos (-(ν * ρ))).le
      have hq1 : Real.exp (-(ν * ρ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [mul_nonneg hq0 (ha.trans hl),
        mul_nonneg (sub_nonneg.mpr hq1) (ha.trans hb)]
    have hm : Real.exp (-((n : ℝ) - 1) * (ν * ρ)) ≤
        Real.exp (-ν * (u - ρ)) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have hh := mul_le_mul_of_nonneg_left hm hp
    dsimp [roundMap] at hend
    nlinarith only [hend, hh]

/-- The two preparation conditions maintain every point in every round,
not just the sequence of pre-visit endpoints. -/
theorem comparison_round_maintenance {ν ρ b xₑ wait a : ℝ} {n : ℕ} (R : ℝ → ℝ)
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (hw : 0 ≤ wait)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∀ s t, IntervalIntegrable R volume s t)
    (hbefore : ∀ u ∈ Ioc 0 wait, R u = 0)
    (hphase : ∀ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) ((n : ℝ) * ρ),
      R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u) = visitTarget 0 ρ b u) :
    (∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) ((n : ℝ) * ρ),
      a ≤ expConv ν xₑ R (wait + (k : ℝ) * ((n : ℝ) * ρ) + u)) ↔
      a ≤ xₑ * Real.exp (-ν * wait) ∧ a ≤ roundMinimum (ν * ρ) b n := by
  constructor
  · intro hh
    apply (comparison_previsit_maintenance R hν hρ hn hw hR hbefore hphase).mp
    intro k
    simpa only [add_zero] using hh k 0
      ⟨le_rfl, mul_nonneg (Nat.cast_nonneg n) hρ.le⟩
  · intro hh k u hu
    have hpre := (comparison_previsit_maintenance R hν hρ hn hw hR hbefore hphase).mpr hh
    let c := wait + (k : ℝ) * ((n : ℝ) * ρ)
    have hr := A595Carried.expConv_restart (ν := ν) (x := xₑ)
      (a := c) (t := u) R (hR 0 c) (hR c (c + u))
    have hp : ∀ v ∈ Ioc (0 : ℝ) u, R (c + v) = visitTarget 0 ρ b v := by
      intro v hv
      exact hphase k v ⟨hv.1, hv.2.trans hu.2⟩
    rw [A617Judgment.Episodes.expConv_congr_on_Ioc _ _ hu.1 hp] at hr
    rw [hr]
    apply expConv_within_round hν hρ ha (hpre k)
      (hh.2.trans (round_minimum_le_height (mul_pos hν hρ) hb hn))
    · have he := expConv_round_sequence (xₑ := xₑ) R hν hρ hn hw hR hbefore hphase (k + 1)
      rw [round_sequence_succ (mul_pos hν hρ) hn,
        ← expConv_round_sequence R hν hρ hn hw hR hbefore hphase k] at he
      exact he ▸ hpre (k + 1)
    · exact hu

/-- All initial waits are paid. With equal starts the last item's wait is
the restrictive one, including n=1. -/
theorem all_initial_waits_iff {ν ρ a xₑ : ℝ} {n : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hn : 0 < n) (hx : 0 ≤ xₑ) :
    (∀ i : Fin n, a ≤ xₑ * Real.exp (-ν * ((i : ℝ) * ρ))) ↔
      a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * (ν * ρ)) := by
  constructor
  · intro hh
    have heq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    simpa only [heq, show -ν * (((n : ℝ) - 1) * ρ) =
      -((n : ℝ) - 1) * (ν * ρ) by ring] using hh ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · intro hh i
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.exp_le_exp.mpr
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hh := mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1 - (i : ℝ)) (mul_pos hν hρ).le
    nlinarith only [hh]

/-- This is a cap on the specified calculation. Attaining it still
requires a feasible native selection of that size. -/
theorem capped_round_maximum {τ b a xₑ : ℝ} (N : ℕ)
    (hτ : 0 < τ) (hb : 0 < b) (ha : 0 < a) (hx : a ≤ xₑ) :
    let K := roundMaximum τ b a xₑ
    (∀ n : ℕ, n ≤ N ∧ (n = 0 ∨
      (a ≤ roundMinimum τ b n ∧ a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * τ))) ↔
        n ≤ min N K) ∧
    (min N K ≤ N ∧ (min N K = 0 ∨
      (a ≤ roundMinimum τ b (min N K) ∧
        a ≤ xₑ * Real.exp (-(((min N K : ℕ) : ℝ) - 1) * τ)))) := by
  dsimp only
  have he (n : ℕ) : n = 0 ∨
      (a ≤ roundMinimum τ b n ∧ a ≤ xₑ * Real.exp (-((n : ℝ) - 1) * τ)) ↔
      n ≤ roundMaximum τ b a xₑ := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [or_iff_right hn, ← round_maximum_iff hτ hb ha hx (Nat.pos_of_ne_zero hn)]
  refine ⟨fun n ↦ by rw [he n, Nat.le_min], ?_⟩
  exact ⟨Nat.min_le_left _ _, (he _).mpr (Nat.min_le_right _ _)⟩

end
end MindFormal.A881NativeBudgets
