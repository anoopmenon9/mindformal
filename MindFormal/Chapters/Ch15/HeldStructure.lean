import MindFormal.Chapters.Ch15.HeldExposure
import MindFormal.Chapters.Ch07.ActRace
import MindFormal.Equations.PhysicalExtensions
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The separately rated complete forecast residual in TX1.7. -/
def heldSurprise (eta : Fin n → ℝ) (tau : T → ℝ) (S : ℝ)
    (shortfall : T → Fin n → ℝ) (t : ℝ) (a : T) (b : Fin n) : ℝ :=
  shortfall a b / tau a * Real.exp (-(eta b * S / tau a) * t)

def ownershipGainClock (I : EquationInstance N n T Λ J) (S : ℝ)
    (shortfall : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, I.gain (fun a b ↦ |heldSurprise I.η I.τ S shortfall s a b|)

theorem ownership_gain_clock_deriv {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (S : ℝ) (shortfall : T → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (ownershipGainClock I S shortfall)
      (I.gain (fun a b ↦ |heldSurprise I.η I.τ S shortfall t a b|)) t := by
  have hp := positiveMatrix_properties (J := T) (K := Fin n)
  have hM := (locallyLipschitz_retract A.regular.gain hp.1 hp.2.2.1 hp.2.1).continuous
  have hc : Continuous (fun s : ℝ ↦
      I.gain (fun a b ↦ |heldSurprise I.η I.τ S shortfall s a b|)) := by
    have hr : Continuous (fun s : ℝ ↦
        fun a b ↦ |heldSurprise I.η I.τ S shortfall s a b|) := by
      unfold heldSurprise
      fun_prop
    convert hM.comp hr using 1
    funext s
    exact congrArg I.gain (hp.2.2.2 _ (fun a b ↦ abs_nonneg _)).symm
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- TX1.7's complete row, retaining arbitrary other rows and their drives. -/
def heldRelationRow (p x W0 : Fin N → ℝ) (beta xi ei : ℝ)
    (clock : ℝ → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  let S := ∑ l, p l * x l
  let d := beta * xi + (1 - beta) * S
  let PW := fun j ↦ p j * (∑ l, x l * W0 l) / S
  Real.exp (-(beta * xi) * clock t) * (W0 j - PW j) +
    Real.exp (-d * clock t) * PW j +
      ((1 - beta) * ei + beta * xi) / d * (1 - Real.exp (-d * clock t)) * p j

/-- The row is a constructed solution of full II with its computed nonconstant
gain clock. No row derivative or clock derivative is supplied. -/
theorem ownership_relation_solution {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (p x W0 : Fin N → ℝ) (xi ei : ℝ)
    (shortfall : T → Fin n → ℝ) (t : ℝ)
    (hS : 0 < ∑ l, p l * x l)
    (hd : 0 < I.β * xi + (1 - I.β) * ∑ l, p l * x l) :
    let Z := ownershipGainClock I (∑ l, p l * x l) shortfall
    let W := heldRelationRow p x W0 I.β xi ei Z
    W 0 = W0 ∧ ∀ j, HasDerivAt (fun s ↦ W s j)
      (I.gain (fun a b ↦ |heldSurprise I.η I.τ (∑ l, p l * x l) shortfall t a b|) *
        (((1 - I.β) * ei + I.β * xi) * p j -
          ((1 - I.β) * p j * ∑ l, x l * W t l + I.β * xi * W t j))) t := by
  have h := held_row_solution p x W0 (β := I.β) (xi := xi) (ei := ei)
    (ownershipGainClock I (∑ l, p l * x l) shortfall) hS hd
      (ownership_gain_clock_deriv A _ shortfall t)
  exact ⟨h.1 (by simp [ownershipGainClock]), h.2⟩

/-- All four cue-block entries of TX2.4 are evaluated from the complete row
solution, at any realized value of the explicitly computed gain clock. -/
theorem ownership_four_rows (good money : Fin N) (hne : good ≠ money)
    (W0 : Fin N → Fin N → ℝ) (clock : ℝ → ℝ)
    {beta chi e diag off t : ℝ} (hc : 0 < chi) (hb : 0 < beta) (hb1 : beta < 1)
    (hgg : W0 good good = diag) (hgm : W0 good money = off)
    (hmg : W0 money good = off) (hmm : W0 money money = diag) :
    let p : Fin N → ℝ := fun j ↦ if j = good then chi else 0
    let Wg := heldRelationRow p p (W0 good) beta chi e clock t
    let Wm := heldRelationRow p p (W0 money) beta 0 0 clock t
    let winf := ((1 - beta) * e + beta * chi) / ((1 - beta) * chi + beta)
    Wg good = winf + (diag - winf) *
      Real.exp (-((1 - beta) * chi ^ 2 + beta * chi) * clock t) ∧
    Wg money = off * Real.exp (-beta * chi * clock t) ∧
    Wm good = off * Real.exp (-(1 - beta) * chi ^ 2 * clock t) ∧ Wm money = diag := by
  classical
  have hd : (1 - beta) * chi + beta ≠ 0 :=
    (add_pos (mul_pos (sub_pos.mpr hb1) hc) hb).ne'
  dsimp only
  simp only [heldRelationRow, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hgg, hmg,
    ite_eq_right hne.symm, hgm, hmm, mul_zero, zero_div, add_zero,
    zero_add, sub_zero, neg_zero, Real.exp_zero, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : beta * chi + (1 - beta) * (chi * chi) =
        ((1 - beta) * chi ^ 2 + beta * chi) := by ring
    rw [he]
    field_simp
    ring
  · ring_nf
  · field_simp
    ring_nf
  · simp

/-- Exact active-branch algebra at the complete pool. The other positive-raw
rows remain in `pool`; no two-row truncation of its normalization is made. -/
theorem complete_query_read (pool e gP wgg wgm wmg wmm xg xm : ℝ)
    (hdet : (pool - wgg) * (pool - wmm) - wgm * wmg ≠ 0)
    (hg : (pool - wgg) * xg - wgm * xm = e - gP)
    (hm : -wmg * xg + (pool - wmm) * xm = e - gP) :
    xg = (e - gP) * (pool - wmm + wgm) /
      ((pool - wgg) * (pool - wmm) - wgm * wmg) ∧
    xm = (e - gP) * (pool - wgg + wmg) /
      ((pool - wgg) * (pool - wmm) - wgm * wmg) ∧
    xg - xm = (e - gP) * (wgg - wmm + wgm - wmg) /
      ((pool - wgg) * (pool - wmm) - wgm * wmg) := by
  have h1 : xg * ((pool - wgg) * (pool - wmm) - wgm * wmg) =
      (e - gP) * (pool - wmm + wgm) := by
    linear_combination (pool - wmm) * hg + wgm * hm
  have h2 : xm * ((pool - wgg) * (pool - wmm) - wgm * wmg) =
      (e - gP) * (pool - wgg + wmg) := by
    linear_combination wmg * hg + (pool - wgg) * hm
  refine ⟨(eq_div_iff hdet).mpr h1, (eq_div_iff hdet).mpr h2, ?_⟩
  apply (eq_div_iff hdet).mpr
  linear_combination h1 - h2

/-- Derive the active equations from I itself, at the complete positive-part
pool. The query holds its computed bank; only its two activities are positive.
The formula is valid at every admissible stable root, without selecting a
different root or dropping an inactive positive-raw row from normalization. -/
theorem complete_pool_ownership_query (W : Fin N → Fin N → ℝ)
    (drive x : Fin N → ℝ) (good money : Fin N) (hne : good ≠ money)
    {sigma g : ℝ} (hsigma : 0 < sigma) (hg : 0 < g)
    (hdrive : drive money = drive good)
    (hgood : 0 < x good) (hmoney : 0 < x money)
    (inactive : ∀ j, j ≠ good → j ≠ money → x j = 0)
    (query : ∀ i, x i = normalizedTarget sigma g
      (fun j ↦ max (drive j + ∑ k, W j k * x k) 0) i)
    (hdet : let P := pool sigma (fun j ↦ max (drive j + ∑ k, W j k * x k) 0)
      (P - W good good) * (P - W money money) - W good money * W money good ≠ 0) :
    let P := pool sigma (fun j ↦ max (drive j + ∑ k, W j k * x k) 0)
    x good - x money = (drive good - g * P) *
      (W good good - W money money + W good money - W money good) /
        ((P - W good good) * (P - W money money) - W good money * W money good) := by
  classical
  let raw := fun i ↦ drive i + ∑ j, W i j * x j
  let inputs := fun i ↦ max (raw i) 0
  let P := pool sigma inputs
  have hP : 0 < P := pool_pos sigma inputs hsigma fun _ ↦ le_max_right _ _
  have hrow (i : Fin N) : (∑ j, W i j * x j) = W i good * x good + W i money * x money := by
    calc
      _ = ∑ j, ((if j = good then W i good * x good else 0) +
          (if j = money then W i money * x money else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = good
        · subst j; simp [hne]
        by_cases hm : j = money
        · subst j; simp [hne.symm]
        simp [hj, hm, inactive j hj hm]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have active (i : Fin N) (hi : 0 < x i) : P * x i = raw i - g * P := by
    have hq := query i
    change x i = max (inputs i / P - g) 0 at hq
    have hv : 0 < inputs i / P - g := by
      have hm : 0 < max (inputs i / P - g) 0 := hq ▸ hi
      exact (lt_max_iff.mp hm).resolve_right (lt_irrefl 0)
    rw [max_eq_left hv.le] at hq
    have hr : 0 < raw i := by
      by_contra hn
      have hz : inputs i = 0 := max_eq_right (le_of_not_gt hn)
      rw [hz, zero_div] at hv
      linarith
    change x i = max (raw i) 0 / P - g at hq
    rw [max_eq_left hr.le] at hq
    field_simp at hq
    nlinarith
  have h1 := active good hgood
  have h2 := active money hmoney
  dsimp only [raw] at h1 h2
  rw [hrow good] at h1
  rw [hrow money, hdrive] at h2
  exact (complete_query_read P (drive good) (g * P)
    (W good good) (W good money) (W money good) (W money money) (x good) (x money)
      hdet (by linarith) (by linarith)).2.2

end
end MindFormal.Transactions
