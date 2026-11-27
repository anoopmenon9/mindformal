import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-! The scalar algebra of 19.29 parts 5 and 8: the complete II row balance
(MT1.20) and its degenerate rows, the balanced entry's directions in own
drive and in a presence, the share change (MT1.9), the held-target
envelopes (MT1.11) and crossing time (MT1.12). No mind object appears. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Finset

variable {C : Type*} [Fintype C]

/-- The complete II bracket of row `i`, column `j`: presence `c j`, drive `e`,
receiver activity `xi`, the row `w`, all activities `x`. -/
def rowBracket (β e xi : ℝ) (c x w : C → ℝ) (j : C) : ℝ :=
  (1 - β) * c j * (e - ∑ l, w l * x l) + β * xi * (c j - w j)

/-- MT1.20's balanced entry `C_j((1-β)e_i+βx_i)/((1-β)S+βx_i)`. -/
def balancedEntry (β e xi cj S : ℝ) : ℝ := cj * ((1 - β) * e + β * xi) / ((1 - β) * S + β * xi)

/-- MT1.20: at positive receiver activity every bracket of the row vanishes
exactly at the balanced entries, `S = ∑ C_j x_j`. -/
theorem row_balance {β e xi : ℝ} (c x w : C → ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hxi : 0 < xi)
    (hS : 0 ≤ ∑ l, c l * x l) :
    (∀ j, rowBracket β e xi c x w j = 0) ↔
      ∀ j, w j = balancedEntry β e xi (c j) (∑ l, c l * x l) := by
  set S := ∑ l, c l * x l
  have hD : 0 < (1 - β) * S + β * xi := by nlinarith
  constructor
  · intro h
    set κ := ((1 - β) * (e - ∑ l, w l * x l) + β * xi) / (β * xi)
    have hβx : 0 < β * xi := mul_pos hβ hxi
    have hw : ∀ j, w j = c j * κ := by
      intro j
      have := h j
      simp only [rowBracket] at this
      simp only [κ]
      field_simp
      linarith
    have hsum : ∑ l, w l * x l = S * κ := by
      simp only [hw, S, sum_mul]
      exact sum_congr rfl fun l _ ↦ by ring
    have hκ : κ * ((1 - β) * S + β * xi) = (1 - β) * e + β * xi := by
      have hdef : κ * (β * xi) = (1 - β) * (e - ∑ l, w l * x l) + β * xi :=
        div_mul_cancel₀ _ hβx.ne'
      rw [hsum] at hdef
      linarith
    intro j
    rw [hw j, balancedEntry, mul_div_assoc]
    exact congrArg (c j * ·) ((eq_div_iff hD.ne').mpr hκ)
  · intro h j
    have hsum : ∑ l, w l * x l = S * (((1 - β) * e + β * xi) / ((1 - β) * S + β * xi)) := by
      simp only [S, sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [h l, balancedEntry]; ring
    simp only [rowBracket, hsum, h j, balancedEntry]
    field_simp
    ring

/-- MT1.20's undivided degeneracies at `x_i = 0`: with some positive presence
the row balances exactly when the prediction meets the drive; with all
presences zero every row has zero bracket. -/
theorem row_balance_zero {β e : ℝ} (c x w : C → ℝ) (hβ1 : β < 1) :
    ((∃ j, c j ≠ 0) → ((∀ j, rowBracket β e 0 c x w j = 0) ↔ ∑ l, w l * x l = e)) ∧
      ((∀ j, c j = 0) → ∀ j, rowBracket β e 0 c x w j = 0) := by
  refine ⟨fun ⟨j₀, hj₀⟩ ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩, fun h j ↦ ?_⟩
  · have := h j₀
    simp only [rowBracket, mul_zero, zero_mul, add_zero] at this
    have h1 : (1 - β) * c j₀ ≠ 0 := mul_ne_zero (by linarith) hj₀
    have := (mul_eq_zero.mp this).resolve_left h1
    linarith
  · simp [rowBracket, h]
  · simp [rowBracket, h j]

/-- MT1.20's direction in own drive: with positive presence the balanced
entry is strictly increasing in the receiver's drive, slope `C_j(1-β)/D`. -/
theorem balanced_own_drive {β xi cj S : ℝ} (hβ1 : β < 1) (hc : 0 < cj)
    (hD : 0 < (1 - β) * S + β * xi) :
    StrictMono (fun e ↦ balancedEntry β e xi cj S) ∧
      ∀ e, HasDerivAt (fun e ↦ balancedEntry β e xi cj S) (cj * (1 - β) / ((1 - β) * S + β * xi)) e := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e ↦ ?_⟩
  · simp only [balancedEntry]
    apply div_lt_div_of_pos_right _ hD
    apply mul_lt_mul_of_pos_left _ hc
    nlinarith
  · have := (((hasDerivAt_id e).const_mul (1 - β)).add_const (β * xi)).const_mul cj |>.div_const
      ((1 - β) * S + β * xi)
    convert this using 1
    · funext e; simp [balancedEntry]
    · ring

/-- The balanced entry as a function of one presence `c = C_k` with the other
arguments fixed: `S = S₀ + c x_k`. -/
def presenceEntry (β e xi S₀ xk cj : ℝ) (own : Bool) (c : ℝ) : ℝ :=
  (if own then c else cj) * ((1 - β) * e + β * xi) / ((1 - β) * (S₀ + c * xk) + β * xi)

/-- MT1.20's direction in its own presence: increasing `C_k` raises the
`k` entry when its numerator factor `(1-β)e_i+βx_i` is positive. -/
theorem presence_denominator {β xi S₀ xk c : ℝ} (hβ1 : β < 1) (hβ : 0 < β) (hxi : 0 < xi)
    (hS₀ : 0 ≤ S₀) (hxk : 0 ≤ xk) (hc : 0 ≤ c) : 0 < (1 - β) * (S₀ + c * xk) + β * xi := by
  have h1 : 0 ≤ (1 - β) * (S₀ + c * xk) :=
    mul_nonneg (by linarith) (add_nonneg hS₀ (mul_nonneg hc hxk))
  have h2 : 0 < β * xi := mul_pos hβ hxi
  linarith

theorem balanced_own_presence {β e xi S₀ xk : ℝ} (hβ1 : β < 1) (hβ : 0 < β) (hxi : 0 < xi)
    (hS₀ : 0 ≤ S₀) (hxk : 0 ≤ xk) (hN : 0 < (1 - β) * e + β * xi) (cj : ℝ) :
    StrictMonoOn (presenceEntry β e xi S₀ xk cj true) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ h
  simp only [presenceEntry, ite_true]
  have hc₁' : (0 : ℝ) ≤ c₁ := hc₁
  have hD₁ := presence_denominator hβ1 hβ hxi hS₀ hxk hc₁'
  have hD₂ := presence_denominator hβ1 hβ hxi hS₀ hxk (le_of_lt (lt_of_le_of_lt hc₁' h))
  rw [div_lt_div_iff₀ hD₁ hD₂]
  have hk : 0 < (1 - β) * S₀ + β * xi := by nlinarith
  nlinarith [mul_pos hN hk]

/-- MT1.20's cross direction: increasing presence `C_k` strictly lowers every
other entry `j ≠ k` with positive presence `C_j`, positive numerator factor
and positive sender activity `x_k`. -/
theorem balanced_other_presence {β e xi S₀ xk cj : ℝ} (hβ1 : β < 1) (hβ : 0 < β) (hxi : 0 < xi)
    (hS₀ : 0 ≤ S₀) (hxk : 0 < xk) (hN : 0 < (1 - β) * e + β * xi) (hcj : 0 < cj) :
    StrictAntiOn (presenceEntry β e xi S₀ xk cj false) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ h
  simp only [presenceEntry, Bool.false_eq_true, ite_false]
  have hc₁' : (0 : ℝ) ≤ c₁ := hc₁
  have hD₁ := presence_denominator hβ1 hβ hxi hS₀ hxk.le hc₁'
  have hD₂ := presence_denominator hβ1 hβ hxi hS₀ hxk.le (le_of_lt (lt_of_le_of_lt hc₁' h))
  rw [div_lt_div_iff₀ hD₂ hD₁]
  have hcN := mul_pos hcj hN
  have : (1 - β) * (S₀ + c₁ * xk) + β * xi < (1 - β) * (S₀ + c₂ * xk) + β * xi := by
    have : c₁ * xk < c₂ * xk := mul_lt_mul_of_pos_right h hxk
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left this hcN]

/-- MT1.9: the exact change of a normalized share. -/
theorem share_change (z dz P dP : ℝ) (hP : P ≠ 0) (hP' : P + dP ≠ 0) :
    (z + dz) / (P + dP) - z / P = (P * dz - z * dP) / (P * (P + dP)) := by
  field_simp
  ring

/-- MT1.9 for an increase `Δ ≥ 0` of one transformed input in a positive pool:
its own share rises, strictly exactly when `Δ > 0` (the rest of the pool is
positive), and an unchanged competitor's share falls, strictly when it is
positive and `Δ > 0`. Clipped targets follow weakly; the own target rises
strictly when its new share exceeds `g`; a competitor's target falls strictly
exactly when its old share exceeded `g`, and otherwise clipping keeps it at
zero. -/
theorem focus_shares {zi zj P Δ g : ℝ} (hzi : 0 ≤ zi) (hzj : 0 ≤ zj) (hrest : zi < P)
    (hΔ : 0 ≤ Δ) :
    (zi / P ≤ (zi + Δ) / (P + Δ) ∧ (zi / P < (zi + Δ) / (P + Δ) ↔ 0 < Δ)) ∧
      (max (zi / P - g) 0 ≤ max ((zi + Δ) / (P + Δ) - g) 0) ∧
      (0 < Δ → g < (zi + Δ) / (P + Δ) → max (zi / P - g) 0 < max ((zi + Δ) / (P + Δ) - g) 0) ∧
      (zj / (P + Δ) ≤ zj / P ∧ (0 < zj → 0 < Δ → zj / (P + Δ) < zj / P)) ∧
      (max (zj / (P + Δ) - g) 0 ≤ max (zj / P - g) 0) ∧
      (0 < zj → 0 < Δ → g < zj / P → max (zj / (P + Δ) - g) 0 < max (zj / P - g) 0) ∧
      (zj / P ≤ g → max (zj / (P + Δ) - g) 0 = max (zj / P - g) 0) := by
  have hP : 0 < P := lt_of_le_of_lt hzi hrest
  have hPΔ : 0 < P + Δ := by linarith
  have hown : (zi + Δ) / (P + Δ) - zi / P = Δ * (P - zi) / (P * (P + Δ)) := by
    rw [share_change zi Δ P Δ hP.ne' hPΔ.ne']; ring
  have hown_le : zi / P ≤ (zi + Δ) / (P + Δ) := by
    have : 0 ≤ Δ * (P - zi) / (P * (P + Δ)) :=
      div_nonneg (mul_nonneg hΔ (by linarith)) (by positivity)
    linarith
  have hown_lt : zi / P < (zi + Δ) / (P + Δ) ↔ 0 < Δ := by
    constructor
    · intro h
      rcases hΔ.lt_or_eq with h' | h'
      · exact h'
      · subst h'; simp at h
    · intro h
      have : 0 < Δ * (P - zi) / (P * (P + Δ)) :=
        div_pos (mul_pos h (by linarith)) (by positivity)
      linarith
  have hcomp : zj / (P + Δ) ≤ zj / P := div_le_div_of_nonneg_left hzj hP (by linarith)
  have hcomp_lt : 0 < zj → 0 < Δ → zj / (P + Δ) < zj / P := fun h h' ↦
    div_lt_div_of_pos_left h hP (by linarith)
  refine ⟨⟨hown_le, hown_lt⟩, max_le_max (by linarith) le_rfl, fun hd hg ↦ ?_, ⟨hcomp, hcomp_lt⟩,
    max_le_max (by linarith) le_rfl, fun h h' hg ↦ ?_, fun hg ↦ ?_⟩
  · have := hown_lt.mpr hd
    rw [max_eq_left (by linarith : 0 ≤ (zi + Δ) / (P + Δ) - g)]
    exact max_lt (by linarith) (by linarith)
  · have := hcomp_lt h h'
    rw [max_eq_left (by linarith : 0 ≤ zj / P - g)]
    exact max_lt (by linarith) (by linarith)
  · rw [max_eq_right (by linarith : zj / P - g ≤ 0), max_eq_right (by linarith)]

/-- MT1.11: with a held target band `[T⁻, T⁺]` and entering activity in
`[x⁻, x⁺]`, the zero-innovation reference of Equation I stays within the
explicit exponential envelopes on the whole segment. -/
theorem held_envelope {ν Tlo Thi xlo xhi h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (x T : ℝ → ℝ) (hx : ∀ t ∈ Set.Icc 0 h, HasDerivAt x (ν * (T t - x t)) t)
    (hT : ∀ t ∈ Set.Icc 0 h, Tlo ≤ T t ∧ T t ≤ Thi) (hx0 : xlo ≤ x 0 ∧ x 0 ≤ xhi) :
    Tlo + (xlo - Tlo) * Real.exp (-ν * h) ≤ x h ∧ x h ≤ Thi + (xhi - Thi) * Real.exp (-ν * h) := by
  have hcont : ContinuousOn x (Set.Icc 0 h) := fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  set g₁ : ℝ → ℝ := fun t ↦ (x t - Tlo) * Real.exp (ν * t)
  set g₂ : ℝ → ℝ := fun t ↦ (Thi - x t) * Real.exp (ν * t)
  have hd₁ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g₁ (ν * (T t - Tlo) * Real.exp (ν * t)) t := by
    intro t ht
    have := ((hx t ht).sub_const Tlo).mul (((hasDerivAt_id t).const_mul ν).exp)
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  have hd₂ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g₂ (ν * (Thi - T t) * Real.exp (ν * t)) t := by
    intro t ht
    have := ((hx t ht).const_sub Thi).mul (((hasDerivAt_id t).const_mul ν).exp)
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  have hm₁ : MonotoneOn g₁ (Set.Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    · exact fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd₁ t (interior_subset ht)).deriv]
      have := (hT t (interior_subset ht)).1
      exact mul_nonneg (mul_nonneg hν.le (by linarith)) (Real.exp_pos _).le
  have hm₂ : MonotoneOn g₂ (Set.Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    · exact fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd₂ t (interior_subset ht)).deriv]
      have := (hT t (interior_subset ht)).2
      exact mul_nonneg (mul_nonneg hν.le (by linarith)) (Real.exp_pos _).le
  have h0 : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh⟩
  have hh' : h ∈ Set.Icc 0 h := ⟨hh, le_rfl⟩
  have e1 := hm₁ h0 hh' hh
  have e2 := hm₂ h0 hh' hh
  simp only [g₁, g₂, mul_zero, Real.exp_zero, mul_one] at e1 e2
  have hE : 0 < Real.exp (ν * h) := Real.exp_pos _
  have hE' : Real.exp (-ν * h) * Real.exp (ν * h) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hEm : 0 < Real.exp (-ν * h) := Real.exp_pos _
  constructor
  · have : x 0 - Tlo ≤ (x h - Tlo) * Real.exp (ν * h) := e1
    have h2 : (x 0 - Tlo) * Real.exp (-ν * h) ≤ x h - Tlo := by
      calc (x 0 - Tlo) * Real.exp (-ν * h) ≤ (x h - Tlo) * Real.exp (ν * h) * Real.exp (-ν * h) :=
            mul_le_mul_of_nonneg_right this hEm.le
        _ = x h - Tlo := by rw [mul_assoc, mul_comm (Real.exp _), hE', mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hx0.1 hEm.le]
  · have : Thi - x 0 ≤ (Thi - x h) * Real.exp (ν * h) := e2
    have h2 : (Thi - x 0) * Real.exp (-ν * h) ≤ Thi - x h := by
      calc (Thi - x 0) * Real.exp (-ν * h) ≤ (Thi - x h) * Real.exp (ν * h) * Real.exp (-ν * h) :=
            mul_le_mul_of_nonneg_right this hEm.le
        _ = Thi - x h := by rw [mul_assoc, mul_comm (Real.exp _), hE', mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hx0.2 hEm.le]

/-- MT1.11's lower envelope after a response time `H - d`. -/
def lowerEnvelope (ν Tlo xlo H d : ℝ) : ℝ := Tlo + (xlo - Tlo) * Real.exp (-ν * (H - d))

/-- A longer latency leaves less response time: at fixed entering state and
target, the response time `H - d` falls and the certified lower envelope at
the deadline weakly falls, strictly when the entering bound lies below the
target. -/
theorem latency_envelope {ν Tlo xlo H d₁ d₂ : ℝ} (hν : 0 < ν) (hd : d₁ < d₂) :
    H - d₂ < H - d₁ ∧
      (xlo ≤ Tlo → lowerEnvelope ν Tlo xlo H d₂ ≤ lowerEnvelope ν Tlo xlo H d₁) ∧
      (xlo < Tlo → lowerEnvelope ν Tlo xlo H d₂ < lowerEnvelope ν Tlo xlo H d₁) := by
  have he : Real.exp (-ν * (H - d₁)) < Real.exp (-ν * (H - d₂)) := by
    apply Real.exp_lt_exp.mpr; nlinarith
  refine ⟨by linarith, fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [lowerEnvelope]
  · nlinarith
  · nlinarith

/-- MT1.12: the held-target crossing time; the reference from `x < b < T`
reaches `b` exactly then, and a crossing deadline met at latency `d₂` is met
at every shorter latency. -/
theorem held_crossing {ν T x b : ℝ} (hν : 0 < ν) (hxb : x < b) (hbT : b < T) :
    let t := ν⁻¹ * Real.log ((T - x) / (T - b))
    0 < t ∧ T + (x - T) * Real.exp (-ν * t) = b ∧
      ∀ d₁ d₂ deadline : ℝ, d₁ ≤ d₂ → d₂ + t < deadline → d₁ + t < deadline := by
  intro t
  have hTb : 0 < T - b := by linarith
  have hTx : 0 < T - x := by linarith
  have hr : 1 < (T - x) / (T - b) := by rw [one_lt_div hTb]; linarith
  refine ⟨mul_pos (inv_pos.mpr hν) (Real.log_pos hr), ?_, fun d₁ d₂ _ h12 h ↦ by linarith⟩
  have : -ν * t = -Real.log ((T - x) / (T - b)) := by
    simp only [t]; field_simp
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

end
end MindFormal.A705SharedDescriptions
