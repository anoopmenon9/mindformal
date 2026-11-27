import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

/-- 05.26's periodic previsit activity for a round of length period. -/
def periodicTrough (ν ρ period off att : ℝ) : ℝ :=
  off + (att - off) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * period) - 1)

/-- 05.26's last initial wait for N equally spaced visits. -/
def initialWait (ν Δ off start : ℝ) (N : ℕ) : ℝ :=
  off + (start - off) * Real.exp (-ν * ((N : ℝ) - 1) * Δ)

/-- 05.26 (HW9). Natural floor is exactly max(0, integer floor).
This formula is meaningful under off < need and the theorem's positive rates. -/
def supportedCount (ν ρ Δ off att start need : ℝ) : ℕ :=
  ⌊min (Real.log (1 + (att - off) / (need - off) * (Real.exp (ν * ρ) - 1)) / (ν * Δ))
    (1 + Real.log ((start - off) / (need - off)) / (ν * Δ))⌋₊

/-- 05.15's zero-unattended-target reference count, using visit spacing Δ. -/
def zeroFloorCount (ν ρ Δ att start need : ℝ) : ℕ :=
  ⌊min (Real.log (1 + att / need * (Real.exp (ν * ρ) - 1)) / (ν * Δ))
    (1 + Real.log (start / need) / (ν * Δ))⌋₊

/-- 05.26: solving I through the attended pulse and following unattended gap
gives this affine return map. These are fixed reference targets, not assigned
native attention events; a schedule must be separately certified. -/
theorem pulse_gap_return (ν ρ period off att pre : ℝ) :
    referenceActivity ν off (referenceActivity ν att pre ρ) (period - ρ) =
      off + (pre - off + (att - off) * (Real.exp (ν * ρ) - 1)) /
        Real.exp (ν * period) := by
  have hp : -ν * ρ = -(ν * ρ) := by ring
  have hg : -ν * (period - ρ) = ν * ρ - ν * period := by ring
  simp only [referenceActivity, hp, hg, Real.exp_neg, Real.exp_sub]
  field_simp
  ring

/-- 05.26: for positive round duration and rate, the pulse/gap map is an
affine contraction toward the printed periodic trough. No trough formula is
assumed in the recurrence. -/
theorem return_about_trough {ν period : ℝ} (hν : 0 < ν) (hp : 0 < period)
    (ρ off att pre : ℝ) :
    referenceActivity ν off (referenceActivity ν att pre ρ) (period - ρ) =
      periodicTrough ν ρ period off att +
        (pre - periodicTrough ν ρ period off att) / Real.exp (ν * period) := by
  have he : Real.exp (ν * period) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hp)))
  rw [pulse_gap_return]
  dsimp [periodicTrough]
  field_simp
  ring

/-- Previsit activity after n iterations of an affine return map. -/
def roundActivity (trough first ratio : ℝ) (n : ℕ) : ℝ :=
  trough + (first - trough) * ratio ^ n

/-- 05.26: with 0 ≤ ratio < 1, all repeated previsit activities meet need
iff both the first previsit and the limiting trough do. This proves necessity
as well as sufficiency; it is the reference recurrence, without stochastic transfer. -/
theorem all_rounds_iff {trough first ratio need : ℝ}
    (h0 : 0 ≤ ratio) (h1 : ratio < 1) :
    (∀ n, need ≤ roundActivity trough first ratio n) ↔ need ≤ first ∧ need ≤ trough := by
  constructor
  · intro h
    refine ⟨by simpa [roundActivity] using h 0, ?_⟩
    have hlim : Tendsto (roundActivity trough first ratio) atTop (𝓝 trough) := by
      change Tendsto (fun n : ℕ ↦ trough + (first - trough) * ratio ^ n) atTop (𝓝 trough)
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall h)
  · rintro ⟨hf, hl⟩ n
    have hp0 : 0 ≤ ratio ^ n := pow_nonneg h0 n
    have hp1 : ratio ^ n ≤ 1 := pow_le_one₀ h0 h1.le
    dsimp [roundActivity]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) hp0,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp1)]

/-- 05.26: clearing positive denominators turns a trough requirement into
an upper bound on the round's exponential. This is pure algebra. -/
theorem trough_algebra {off att need pulse round : ℝ}
    (hneed : off < need) (hround : 1 < round) :
    need ≤ off + (att - off) * (pulse - 1) / (round - 1) ↔
      round ≤ 1 + (att - off) / (need - off) * (pulse - 1) := by
  have hgap : 0 < need - off := sub_pos.mpr hneed
  have hr : 0 < round - 1 := sub_pos.mpr hround
  have hid : (need - off) * ((att - off) / (need - off) * (pulse - 1)) =
      (att - off) * (pulse - 1) := by field_simp
  constructor
  · intro h
    have hm := (le_div_iff₀ hr).1 (show need - off ≤
      (att - off) * (pulse - 1) / (round - 1) by linarith)
    apply (mul_le_mul_iff_right₀ hgap).1
    nlinarith
  · intro h
    have hm := (mul_le_mul_iff_right₀ hgap).2 h
    have hdiv : need - off ≤ (att - off) * (pulse - 1) / (round - 1) := by
      apply (le_div_iff₀ hr).2
      nlinarith
    linarith

/-- 05.26: the periodic-trough inequality is exactly the first logarithmic
count bound when rate, pulse, spacing and count are positive, off < need, and
att ≥ off. This does not certify that the complete mind supplies those targets. -/
theorem trough_iff_log {ν ρ Δ off att need : ℝ} {N : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hN : 0 < N)
    (ho : off < need) (ha : off ≤ att) :
    need ≤ periodicTrough ν ρ ((N : ℝ) * Δ) off att ↔
      (N : ℝ) ≤ Real.log (1 + (att - off) / (need - off) *
        (Real.exp (ν * ρ) - 1)) / (ν * Δ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 1 < Real.exp (ν * ((N : ℝ) * Δ)) :=
    Real.one_lt_exp_iff.mpr (mul_pos hν (mul_pos hN' hΔ))
  have hr : 0 < 1 + (att - off) / (need - off) * (Real.exp (ν * ρ) - 1) := by
    have hq := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr ho).le
    have hp := (Real.one_lt_exp_iff.mpr (mul_pos hν hρ)).le
    nlinarith
  rw [periodicTrough, trough_algebra ho he, ← Real.le_log_iff_exp_le hr,
    le_div_iff₀ (mul_pos hν hΔ)]
  ring_nf

/-- 05.26: the initial-wait inequality is exactly the second logarithmic
count bound for positive rate and spacing and off < need ≤ start. -/
theorem wait_iff_log {ν Δ off start need : ℝ} (N : ℕ)
    (hν : 0 < ν) (hΔ : 0 < Δ) (ho : off < need) (hs : need ≤ start) :
    need ≤ initialWait ν Δ off start N ↔
      (N : ℝ) ≤ 1 + Real.log ((start - off) / (need - off)) / (ν * Δ) := by
  have hd : 0 < need - off := sub_pos.mpr ho
  have hn : 0 < start - off := by linarith
  have he := Real.exp_pos (ν * ((N : ℝ) - 1) * Δ)
  have hneg : -ν * ((N : ℝ) - 1) * Δ = -(ν * ((N : ℝ) - 1) * Δ) := by ring
  have halg : need ≤ initialWait ν Δ off start N ↔
      Real.exp (ν * ((N : ℝ) - 1) * Δ) ≤ (start - off) / (need - off) := by
    simp only [initialWait, hneg, Real.exp_neg, ← div_eq_mul_inv]
    constructor
    · intro h
      apply (le_div_iff₀ hd).2
      have hm := (le_div_iff₀ he).1 (show need - off ≤
        (start - off) / Real.exp (ν * ((N : ℝ) - 1) * Δ) by linarith)
      nlinarith
    · intro h
      have hm := (le_div_iff₀ hd).1 h
      have hdiv := (le_div_iff₀ he).2 (show (need - off) *
        Real.exp (ν * ((N : ℝ) - 1) * Δ) ≤ start - off by nlinarith)
      linarith
  rw [halg, ← Real.le_log_iff_exp_le (div_pos hn hd)]
  constructor
  · intro h
    have hdiv : (N : ℝ) - 1 ≤ Real.log ((start - off) / (need - off)) / (ν * Δ) := by
      apply (le_div_iff₀ (mul_pos hν hΔ)).2
      nlinarith
    linarith
  · intro h
    have hm := (le_div_iff₀ (mul_pos hν hΔ)).1 (show (N : ℝ) - 1 ≤
      Real.log ((start - off) / (need - off)) / (ν * Δ) by linarith)
    nlinarith

/-- 05.26 (HW9): a positive integer N is at most the displayed floor count
iff both its periodic trough and last initial wait meet the required level.
Assumptions: positive rate/pulse/spacing, off < need ≤ start, att ≥ off.
Together with the proved return recurrence this is the reference resource count;
it is weaker than the full Claim: native scheduling, acquisition survival, learning
constructions, and the noisy finite-horizon transfer are not formalized here. -/
theorem supportedCount_iff {ν ρ Δ off att start need : ℝ} {N : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hN : 0 < N)
    (ho : off < need) (ha : off ≤ att) (hs : need ≤ start) :
    N ≤ supportedCount ν ρ Δ off att start need ↔
      need ≤ periodicTrough ν ρ ((N : ℝ) * Δ) off att ∧
      need ≤ initialWait ν Δ off start N := by
  rw [supportedCount, Nat.le_floor_iff' (Nat.ne_zero_of_lt hN), le_min_iff,
    ← trough_iff_log hν hρ hΔ hN ho ha, ← wait_iff_log N hν hΔ ho hs]

/-- 05.26 reduces exactly to 05.15 when the unattended target is zero.
This is equality of the two closed-form counts (spacing Δ = inverse visit rate). -/
theorem supportedCount_zero (ν ρ Δ att start need : ℝ) :
    supportedCount ν ρ Δ 0 att start need = zeroFloorCount ν ρ Δ att start need := by
  simp [supportedCount, zeroFloorCount]

/-- 05.26.
For positive rate, visit length, visit spacing and integer N, with unattended target below
need, attended target no lower than the unattended target, and start at least need, N fits the
floor count exactly when every iterate of the displayed last-item previsit recurrence meets
need. This connects 05.26's logarithms to reference rounds without constructing a native
schedule. -/
theorem supportedCount_iff_all_rounds {ν ρ Δ off att start need : ℝ} {N : ℕ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hN : 0 < N)
    (ho : off < need) (ha : off ≤ att) (hs : need ≤ start) :
    N ≤ supportedCount ν ρ Δ off att start need ↔
      ∀ k, need ≤ roundActivity (periodicTrough ν ρ ((N : ℝ) * Δ) off att)
        (initialWait ν Δ off start N) (1 / Real.exp (ν * ((N : ℝ) * Δ))) k := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 1 < Real.exp (ν * ((N : ℝ) * Δ)) :=
    Real.one_lt_exp_iff.mpr (mul_pos hν (mul_pos hN' hΔ))
  rw [all_rounds_iff (by positivity) ((div_lt_one (Real.exp_pos _)).2 he),
    supportedCount_iff hν hρ hΔ hN ho ha hs, and_comm]

/-- 05.26: for a fixed original finite set and arbitrary activity paths,
extending the tested interval cannot increase the count never lost since encoding.
This pathwise statement includes noisy paths and makes no resource-count claim. -/
theorem neverLost_antitone {C : Type*} [Fintype C] (x : C → ℝ → ℝ) (need : ℝ)
    {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    (Finset.univ.filter fun i ↦ ∀ t, 0 ≤ t → t ≤ H₂ → need ≤ x i t).card ≤
      (Finset.univ.filter fun i ↦ ∀ t, 0 ≤ t → t ≤ H₁ → need ≤ x i t).card := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun t ht htH ↦ hi t ht (htH.trans hH)

end
end MindFormal
