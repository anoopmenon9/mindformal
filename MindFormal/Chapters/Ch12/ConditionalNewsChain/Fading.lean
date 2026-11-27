import MindFormal.Chapters.Ch12.ConditionalNewsChain.ChainResponse
import MindFormal.Chapters.Ch12.ConditionalNewsChain.FullNews
set_option linter.style.header false

/-! Unreplenished direct decay, stable whole-profile fading, and the
separate strict margin tests. No trace or learned relation is reset. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem zero_target_reference {ν d : ℝ} {x : ℝ → ℝ} (hν : 0 < ν) (hd : 0 ≤ d)
    (hx : ∀ t ∈ Icc 0 d, HasDerivAt x (ν * (0 - x t)) t) :
    x d = x 0 * Real.exp (-ν * d) := by
  have he := solve_decay (Ω := ν) (b := 0) hν.ne' hd (fun t ht ↦ by
    convert! hx t ht using 1
    ring)
  simpa only [zero_div, zero_mul, add_zero] using he

theorem zero_target_physical {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {d b : ℝ} (hd : 0 ≤ d)
    (hzero : ∀ t ∈ Icc 0 d, G.target i t = 0)
    (hnoise : ∀ t ∈ Icc 0 d, |G.driver t.toNNReal (.inr (.inl i))| ≤ b) :
    G.targetConv i d = mindActivity (G.state 0) i * Real.exp (-G.data.activity.ν * d) ∧
      |mindActivity (G.state d) i -
        mindActivity (G.state 0) i * Real.exp (-G.data.activity.ν * d)| ≤ 2 * b := by
  have hz : (∫ t in (0 : ℝ)..d, Real.exp (G.data.activity.ν * t) * G.target i t) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..d, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hd] at ht
        change Real.exp (G.data.activity.ν * t) * G.target i t = 0
        rw [hzero t ht, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have href : G.targetConv i d =
      mindActivity (G.state 0) i * Real.exp (-G.data.activity.ν * d) := by
    rw [PhysicalGlobalData.targetConv, expConv, hz]
    ring
  exact ⟨href, by simpa only [href] using
    G.activity_near_targetConv i hnoise d ⟨hd, le_rfl⟩⟩

def fadingAmplitude {m : ℕ} (P : HeldParameters m) (U L : ℝ) : ℝ :=
  U / (P.poolStar * (1 - P.χ)) * (1 - Real.exp (-P.ν * (1 - P.χ) * L))

theorem fadingAmplitude_pos {m : ℕ} (P : HeldParameters m) {U L : ℝ}
    (hU : 0 < U) (hL : 0 < L) : 0 < fadingAmplitude P U L := by
  have hk : 0 < P.ν * (1 - P.χ) := mul_pos P.rate_pos (sub_pos.mpr P.stable)
  have he : Real.exp (-P.ν * (1 - P.χ) * L) < 1 :=
    (Real.exp_lt_one_iff).mpr (by nlinarith)
  exact mul_pos (div_pos hU (mul_pos P.poolStar_pos (sub_pos.mpr P.stable)))
    (sub_pos.mpr he)

theorem chain_fades {m : ℕ} (P : HeldParameters m) (U L : ℝ)
    (hU : 0 < U) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d, D < d → ∀ (a : Fin m) (x y : ℝ → Fin m → ℝ),
      HeldChain P U L d a x y → ‖fun i ↦ y d i - P.S / (m : ℝ)‖ < ε := by
  let k := P.ν * (1 - P.χ)
  let C := fadingAmplitude P U L
  let D := max 0 (Real.log (C / ε) / k)
  have hk : 0 < k := mul_pos P.rate_pos (sub_pos.mpr P.stable)
  refine ⟨D, le_max_left _ _, ?_⟩
  intro d hd a x y F
  have hb := decay_below (fadingAmplitude_pos P hU hL) hk hε
    ((le_max_right (0 : ℝ) _).trans_lt hd)
  have hb' : profileBound P U L d < ε := by
    simpa only [profileBound, fadingAmplitude, k, neg_mul] using hb
  exact (chain_response P U L d a x y F).maximum_norm.trans_lt hb'

/-- The exact logarithmic sufficient delay, with a separate nonshrinking
allowance. A positive remaining margin, not elapsed time alone, is needed. -/
theorem chain_margin_delay {m : ℕ} (P : HeldParameters m) (U L d μ Lox allowance : ℝ)
    (hU : 0 < U) (hL : 0 < L) (hLox : 0 < Lox) (hroom : allowance < μ)
    (hd : Real.log (fadingAmplitude P U L / ((μ - allowance) / Lox)) /
      (P.ν * (1 - P.χ)) < d)
    (a : Fin m) (x y : ℝ → Fin m → ℝ) (F : HeldChain P U L d a x y) :
    Lox * ‖fun i ↦ y d i - P.S / (m : ℝ)‖ + allowance < μ := by
  have hε : 0 < (μ - allowance) / Lox := div_pos (sub_pos.mpr hroom) hLox
  have hb := decay_below (fadingAmplitude_pos P hU hL)
    (mul_pos P.rate_pos (sub_pos.mpr P.stable)) hε hd
  have hb' : profileBound P U L d < (μ - allowance) / Lox := by
    simpa only [profileBound, fadingAmplitude, neg_mul,
      HeldParameters.χ, HeldParameters.poolStar] using hb
  have hn := (chain_response P U L d a x y F).maximum_norm.trans_lt hb'
  have hmul := (mul_lt_mul_iff_right₀ hLox).mpr hn
  have he : Lox * ((μ - allowance) / Lox) = μ - allowance := by field_simp
  rw [he] at hmul
  nlinarith

/-- Apply throughout a held read if the reference score gap is uniform.
The allowance can contain the complete native writing/pulse/stream/noise
bill; the hypothesis does not silently shrink that bill with delay. -/
theorem protected_score {K : Type*} (reference actual : K → ℝ) (winner : K)
    (μ perturbation allowance : ℝ)
    (hmargin : ∀ i, i ≠ winner → μ ≤ reference winner - reference i)
    (hchange : ∀ i, i ≠ winner →
      |(actual winner - actual i) - (reference winner - reference i)| ≤
        perturbation + allowance)
    (hsmall : perturbation + allowance < μ) :
    ∀ i, i ≠ winner → actual i < actual winner := by
  intro i hi
  have hg := hmargin i hi
  have he := (abs_le.mp (hchange i hi)).1
  linarith

end
end MindFormal.ConditionalNewsChain
