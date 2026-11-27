import MindFormal.Chapters.Ch15.CostlyRefusal
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false

namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The reference's constant and contrast eigenmode solution (1.1).
The two value kinds supply separate rates to this same function. -/
def acquiredBank (tau amplitude coefficient attenuation rate average delivery H : ℝ) : ℝ :=
  tau / amplitude * (1 - Real.exp (-rate * H)) * average +
    tau * coefficient / amplitude * (1 - Real.exp (-attenuation * rate * H)) *
      (delivery - average)

def contrastGain (tau amplitude coefficient attenuation rate H : ℝ) : ℝ :=
  tau * coefficient / amplitude * (1 - Real.exp (-attenuation * rate * H))

/-- Verification of the two eigenmodes; no native expectation is identified
with this averaged reference. -/
theorem acquired_bank_ode (tau amplitude coefficient attenuation rate average delivery H : ℝ) :
    acquiredBank tau amplitude coefficient attenuation rate average delivery 0 = 0 ∧
    HasDerivAt (acquiredBank tau amplitude coefficient attenuation rate average delivery)
      (rate * (tau / amplitude * average -
        tau / amplitude * (1 - Real.exp (-rate * H)) * average) +
        attenuation * rate * (tau * coefficient / amplitude * (delivery - average) -
          contrastGain tau amplitude coefficient attenuation rate H * (delivery - average))) H := by
  constructor
  · simp [acquiredBank]
  · have ep := (((hasDerivAt_id H).const_mul (-rate)).exp)
    have em := (((hasDerivAt_id H).const_mul (-attenuation * rate)).exp)
    have hp := (((hasDerivAt_const H 1).sub ep).const_mul (tau / amplitude)).mul_const average
    have hm := (((hasDerivAt_const H 1).sub em).const_mul
      (tau * coefficient / amplitude)).mul_const (delivery - average)
    unfold acquiredBank contrastGain
    convert hp.add hm using 1
    · funext t
      dsimp
    · dsimp
      ring_nf

/-- Constant - mode cancellation in the finite curriculum, for each unequal rate. -/
theorem acquired_bank_contrast (tau amplitude coefficient attenuation rate average di dj H : ℝ) :
    acquiredBank tau amplitude coefficient attenuation rate average di H -
      acquiredBank tau amplitude coefficient attenuation rate average dj H =
        contrastGain tau amplitude coefficient attenuation rate H * (di - dj) := by
  unfold acquiredBank contrastGain
  ring

/-- (1.2): the residual is defined by the actual activity and both complete
bank deviations from the computed reference, rather than supplied as a score. -/
theorem learned_contrast {N : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N 2 T Λ) (a : T) (i j : Fin N)
    (tau amplitude coefficient attenuation rp rm avgp avgm gp gm dip djp dim djm H : ℝ)
    {Ex Evp Evm : ℝ} (hgp : 0 ≤ gp) (hgm : 0 ≤ gm)
    (hx : |G.x H i - G.x H j| ≤ Ex)
    (hp : ∀ k ∈ ({i,j} : Set (Fin N)), |G.v H k 0 a -
      acquiredBank tau amplitude coefficient attenuation rp avgp
        (if k = i then dip else djp) H| ≤ Evp)
    (hm : ∀ k ∈ ({i,j} : Set (Fin N)), |G.v H k 1 a -
      acquiredBank tau amplitude coefficient attenuation rm avgm
        (if k = i then dim else djm) H| ≤ Evm) (hne : i ≠ j) :
    let leading := gp * contrastGain tau amplitude coefficient attenuation rp H * (dip - djp) -
      gm * contrastGain tau amplitude coefficient attenuation rm H * (dim - djm)
    let actual := G.x H i - G.x H j + gp * (G.v H i 0 a - G.v H j 0 a) -
      gm * (G.v H i 1 a - G.v H j 1 a)
    |actual - leading| ≤ Ex + 2 * gp * Evp + 2 * gm * Evm := by
  classical
  have hpi := hp i (by simp)
  have hpj := hp j (by simp)
  have hmi := hm i (by simp)
  have hmj := hm j (by simp)
  simp only [ite_true, ite_eq_right hne.symm] at hpi hpj hmi hmj
  have hpc := acquired_bank_contrast tau amplitude coefficient attenuation rp avgp dip djp H
  have hmc := acquired_bank_contrast tau amplitude coefficient attenuation rm avgm dim djm H
  dsimp only
  rw [abs_le] at hx hpi hpj hmi hmj ⊢
  constructor <;> nlinarith

/-- (1.3) on the entire declared tested span, including proper subspaces. -/
theorem monetary_calibration_iff {V : Set (ℝ × ℝ)} (ap am scale wp wm : ℝ) :
    (∀ v ∈ V, ap * v.1 - am * v.2 = scale * (wp * v.1 - wm * v.2)) ↔
      ∀ v ∈ V, (ap - scale * wp) * v.1 + (-am + scale * wm) * v.2 = 0 := by
  constructor <;> intro h v hv
  · linear_combination h v hv
  · linear_combination h v hv

/-- A full two - dimensional span forces the two separate calibrations. -/
theorem two_dimensional_calibration (ap am scale wp wm : ℝ) :
    (∀ x y, ap * x - am * y = scale * (wp * x - wm * y)) ↔
      ap = scale * wp ∧ am = scale * wm := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0, by have hh := h 0 1; nlinarith⟩
  · rintro ⟨rfl,rfl⟩ x y
    ring

/-- The actual saving from the retained original offer, before averaging. -/
theorem retained_quote_saving (price quote : ℝ) : price - min price quote = max (price - quote) 0
  := by
  rcases le_total price quote with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

def searchSaving {Q : Type*} [Fintype Q] (prob quote : Q → ℝ) (price : ℝ) : ℝ :=
  ∑ q, prob q * max (price - quote q) 0

/-- (1.4), including the positive - part sum and the strict search / stop tests. -/
theorem learned_search_score {Q : Type*} [Fintype Q]
    (prob quote : Q → ℝ) (price cost scale : ℝ) (hscale : 0 < scale) :
    (∑ q, prob q * (price - min price (quote q))) = searchSaving prob quote price ∧
    (0 < scale * (searchSaving prob quote price - cost) ↔ cost < searchSaving prob quote price) ∧
    (scale * (searchSaving prob quote price - cost) < 0 ↔ searchSaving prob quote price < cost)
      := by
  refine ⟨?_, by constructor <;> intro h <;> nlinarith, ?_⟩
  · simp only [retained_quote_saving, searchSaving]
  · constructor <;> intro h <;> nlinarith

/-- (1.5) uses the received conditional redemption statistic in both directions. -/
theorem learned_trade_scores (mean price scale baseline : ℝ) :
    (baseline + scale * mean - scale * price) - baseline = scale * (mean - price) ∧
    (baseline + scale * price - scale * mean) - baseline = -scale * (mean - price) := by
  constructor <;> ring

/-- (1.6) tests both contingent clues from one table, with strict inequalities. -/
theorem two_clue_criterion (mean : Bool → ℝ) (price : ℝ) {scale : ℝ} (hs : 0 < scale) :
    ((∀ clue, 0 < scale * (mean clue - price)) ↔ price < min (mean false) (mean true)) ∧
    ((∀ clue, 0 < -scale * (mean clue - price)) ↔ max (mean false) (mean true) < price) := by
  constructor
  · rw [lt_min_iff]
    constructor
    · intro h
      constructor <;> nlinarith [h false, h true]
    · intro h clue
      cases clue <;> nlinarith [h.1, h.2]
  · rw [max_lt_iff]
    constructor
    · intro h
      constructor <;> nlinarith [h false, h true]
    · intro h clue
      cases clue <;> nlinarith [h.1, h.2]

/-- Thin margins preserve the exact signed residual; sufficiently adverse
residual reverses the decision, and a strict gap dominates the complete bill. -/
theorem residual_decision (leading residual allowance : ℝ) (he : |residual| ≤ allowance) :
    |(leading + residual) - leading| ≤ allowance ∧
    (allowance < |leading| → (0 < leading + residual ↔ 0 < leading) ∧
      (leading + residual < 0 ↔ leading < 0)) ∧
    (residual < -leading → leading + residual < 0) ∧
    (-leading < residual → 0 < leading + residual) := by
  have he' : |(leading + residual) - leading| ≤ allowance := by simpa using he
  exact ⟨he', fun h ↦ margin_sign he' h, by intro h; linarith, by intro h; linarith⟩

end
end MindFormal.MarketLearning
