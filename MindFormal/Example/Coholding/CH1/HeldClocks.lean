import MindFormal.Example.Coholding.CH1.RowBalance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
set_option linter.style.header false

/-! Complete held-row and TD comparison solutions for CH1 section 4.
These are conditional writer comparisons; the full native construction is separate. -/

namespace MindFormal.CoholdingCH1
noncomputable section
open Set

/-- Complete-row zero-start profile, parametrized by accumulated actual gain. -/
def heldLink (limit damping dose : ℝ) : ℝ :=
  limit * (1 - Real.exp (-damping * dose))

def helpDose (limit damping cutoff : ℝ) : ℝ :=
  Real.log (limit / (limit - cutoff)) / damping

def fixedHelpTime (limit damping cutoff gain : ℝ) : ℝ :=
  helpDose limit damping cutoff / gain

theorem heldLink_strictMono {limit damping : ℝ} (hL : 0 < limit) (hd : 0 < damping) :
    StrictMono (heldLink limit damping) := by
  intro a b hab
  have he := Real.exp_lt_exp.mpr (show -damping * b < -damping * a by nlinarith)
  dsimp [heldLink]
  nlinarith

theorem helpDose_pos {limit damping cutoff : ℝ}
    (hχ : 0 < cutoff) (hχL : cutoff < limit) (hd : 0 < damping) :
    0 < helpDose limit damping cutoff := by
  have hden : 0 < limit - cutoff := sub_pos.mpr hχL
  have hratio : 1 < limit / (limit - cutoff) := (one_lt_div hden).mpr (by linarith)
  exact div_pos (Real.log_pos hratio) hd

theorem heldLink_helpDose {limit damping cutoff : ℝ}
    (hχ : 0 < cutoff) (hχL : cutoff < limit) (hd : 0 < damping) :
    heldLink limit damping (helpDose limit damping cutoff) = cutoff := by
  have hden : 0 < limit - cutoff := sub_pos.mpr hχL
  have hL : 0 < limit := lt_trans hχ hχL
  have he : -damping * helpDose limit damping cutoff =
      -Real.log (limit / (limit - cutoff)) := by
    dsimp [helpDose]
    field_simp
  rw [heldLink, he, Real.exp_neg, Real.exp_log (div_pos hL hden)]
  field_simp
  ring

/-- Strict help starts after equality with the cost cutoff. This is a dose
comparison; it makes no assertion comparing unrestricted histories. -/
theorem heldLink_cutoff_iff {limit damping cutoff : ℝ}
    (hχ : 0 < cutoff) (hχL : cutoff < limit) (hd : 0 < damping) (dose : ℝ) :
    (heldLink limit damping dose < cutoff ↔ dose < helpDose limit damping cutoff) ∧
    (heldLink limit damping dose = cutoff ↔ dose = helpDose limit damping cutoff) ∧
    (cutoff < heldLink limit damping dose ↔ helpDose limit damping cutoff < dose) := by
  have hm := heldLink_strictMono (lt_trans hχ hχL) hd
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heldLink_helpDose hχ hχL hd] using
      (hm.lt_iff_lt (a := dose) (b := helpDose limit damping cutoff))
  · simpa only [heldLink_helpDose hχ hχL hd] using
      (hm.injective.eq_iff (a := dose) (b := helpDose limit damping cutoff))
  · simpa only [heldLink_helpDose hχ hχL hd] using
      (hm.lt_iff_lt (a := helpDose limit damping cutoff) (b := dose))

/-- The equilibrium boundary itself is reached only at infinite dose. -/
theorem heldLink_no_finite_help {limit damping cutoff : ℝ} (hL : 0 < limit)
    (hχ : limit ≤ cutoff) (dose : ℝ) : heldLink limit damping dose < cutoff := by
  have hp := mul_pos hL (Real.exp_pos (-damping * dose))
  dsimp [heldLink]
  nlinarith

theorem fixedHelpTime_exact {limit damping cutoff gain : ℝ}
    (hχ : 0 < cutoff) (hχL : cutoff < limit) (hd : 0 < damping) (hM : 0 < gain) :
    0 < fixedHelpTime limit damping cutoff gain ∧
    ∀ t : ℝ,
      (heldLink limit damping (gain * t) < cutoff ↔
        t < fixedHelpTime limit damping cutoff gain) ∧
      (heldLink limit damping (gain * t) = cutoff ↔
        t = fixedHelpTime limit damping cutoff gain) ∧
      (cutoff < heldLink limit damping (gain * t) ↔
        fixedHelpTime limit damping cutoff gain < t) := by
  refine ⟨div_pos (helpDose_pos hχ hχL hd) hM, fun t => ?_⟩
  rcases heldLink_cutoff_iff hχ hχL hd (gain * t) with ⟨h₁, h₂, h₃⟩
  dsimp [fixedHelpTime]
  constructor
  · rw [h₁, lt_div_iff₀ hM, mul_comm t gain]
  constructor
  · rw [h₂, eq_div_iff hM.ne']
    exact mul_comm gain t ▸ Iff.rfl
  · rw [h₃, div_lt_iff₀ hM, mul_comm]

/-- An integrating-factor uniqueness statement on the actual finite window.
It requires the differential equation and primitive, never a proposed solution. -/
theorem interval_right_derivative {H t d : ℝ} {f : ℝ → ℝ}
    (h : HasDerivWithinAt f d (Icc 0 H) t) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt f d (Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  have hnh : Iic H ∈ nhds t := Iic_mem_nhds ht.2
  apply Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (Filter.mem_inf_of_left hnh))
  intro z hz
  exact ⟨ht.1.trans hz.1, hz.2⟩

theorem scalar_decay_zero {H rate : ℝ} {m D z : ℝ → ℝ}
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D (m t) (Icc 0 H) t)
    (hz : ∀ t ∈ Icc 0 H, HasDerivWithinAt z (-rate * m t * z t) (Icc 0 H) t)
    (hz0 : z 0 = 0) : ∀ t ∈ Icc 0 H, z t = 0 := by
  let f := fun t => z t * Real.exp (rate * D t)
  have hf : ∀ t ∈ Icc 0 H, HasDerivWithinAt f 0 (Icc 0 H) t := by
    intro t ht
    have h := (hz t ht).mul ((hD t ht).const_mul rate).exp
    convert h using 1
    ring
  have hc : ContinuousOn f (Icc 0 H) := fun t ht => (hf t ht).continuousWithinAt
  intro t ht
  have he := constant_of_has_deriv_right_zero hc
    (fun s hs => interval_right_derivative (hf s ⟨hs.1, hs.2.le⟩) hs) t ht
  have he0 : f 0 = 0 := by simp [f, hz0]
  rw [he0] at he
  exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (Real.exp_pos _))

theorem scalar_forcing_solution {H a rate : ℝ} {m D w : ℝ → ℝ}
    (hr : rate ≠ 0) (hD0 : D 0 = 0) (hw0 : w 0 = 0)
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D (m t) (Icc 0 H) t)
    (hw : ∀ t ∈ Icc 0 H, HasDerivWithinAt w (m t * (a - rate * w t)) (Icc 0 H) t) :
    ∀ t ∈ Icc 0 H, w t = heldLink (a / rate) rate (D t) := by
  let p := fun t => heldLink (a / rate) rate (D t)
  have hp : ∀ t ∈ Icc 0 H, HasDerivWithinAt p
      (m t * (a - rate * p t)) (Icc 0 H) t := by
    intro t ht
    have hh := ((((hD t ht).const_mul (-rate)).exp).const_sub 1).const_mul (a / rate)
    convert hh using 1
    all_goals simp only [p, heldLink]
    all_goals field_simp [hr]
    all_goals ring
  have he := scalar_decay_zero (rate := rate) hD
    (z := fun t => w t - p t) (fun t ht => by
      convert (hw t ht).sub (hp t ht) using 1; ring)
    (by simp [p, heldLink, hD0, hw0])
  intro t ht
  exact sub_eq_zero.mp (he t ht)

/-- The actual two-writer held row; the pool contains every competitor. -/
def heldRowRhs {C : Type*} [Fintype C] (β receiver input : ℝ)
    (presence activity row : C → ℝ) (j : C) : ℝ :=
  presence j * ((1 - β) * (input - ∑ k, row k * activity k) + β * receiver) -
    β * receiver * row j

/-- With the ENTIRE incoming row initially zero, the full competing-row ODE
uniquely has its simultaneous-balance vector times a common gain-dose profile.
Activities, receiver drive and presences are held on this finite window; the
gain is free to move and all competitors and both writers remain present. -/
theorem full_held_row_solution {C : Type*} [Fintype C]
    {β receiver input H : ℝ} {presence activity : C → ℝ}
    {m D : ℝ → ℝ} {w : ℝ → C → ℝ}
    (hd : rowDamping β receiver presence activity ≠ 0)
    (hD0 : D 0 = 0) (hw0 : ∀ j, w 0 j = 0)
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D (m t) (Icc 0 H) t)
    (hw : ∀ j t, t ∈ Icc 0 H → HasDerivWithinAt (fun s => w s j)
      (m t * heldRowRhs β receiver input presence activity (w t) j) (Icc 0 H) t) :
    ∀ t ∈ Icc 0 H, ∀ j,
      w t j = heldLink (rowBalance β receiver input presence activity j)
        (rowDamping β receiver presence activity) (D t) := by
  let P := ∑ j, presence j * activity j
  let A := (1 - β) * input + β * receiver
  let d := rowDamping β receiver presence activity
  have hd' : d ≠ 0 := hd
  let S := fun t => ∑ j, w t j * activity j
  have hS0 : S 0 = 0 := by simp [S, hw0]
  have hSderiv : ∀ t ∈ Icc 0 H,
      HasDerivWithinAt S (m t * (A * P - d * S t)) (Icc 0 H) t := by
    intro t ht
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun j _ => (hw j t ht).mul_const (activity j))
    convert hs using 1
    change m t * (A * P - d * S t) =
      ∑ j, (m t * heldRowRhs β receiver input presence activity (w t) j) * activity j
    symm
    calc
      _ = ∑ j, ((m t * ((1 - β) * (input - S t) + β * receiver)) *
          (presence j * activity j) - (m t * β * receiver) * (w t j * activity j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [heldRowRhs, S]
        ring
      _ = m t * (A * P - d * S t) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp [A, P, d, rowDamping, S]
        ring
  have hS := scalar_forcing_solution hd hD0 hS0 hD hSderiv
  intro t ht j
  let p := fun s => heldLink (rowBalance β receiver input presence activity j) d (D s)
  have hp : ∀ s ∈ Icc 0 H, HasDerivWithinAt p
      (m s * (presence j * ((1 - β) * (input - S s) + β * receiver) -
        β * receiver * p s)) (Icc 0 H) s := by
    intro s hs
    have hh := ((((hD s hs).const_mul (-d)).exp).const_sub 1).const_mul
      (rowBalance β receiver input presence activity j)
    have hcalc : m s * (presence j * ((1 - β) * (input - S s) + β * receiver) -
        β * receiver * p s) =
        rowBalance β receiver input presence activity j *
          -(Real.exp (-d * D s) * (-d * m s)) := by
      rw [hS s hs]
      dsimp [p, heldLink, rowBalance]
      change m s * (presence j * ((1 - β) *
        (input - A * P / d * (1 - Real.exp (-d * D s))) + β * receiver) -
        β * receiver * (presence j * A / d * (1 - Real.exp (-d * D s)))) =
        (presence j * A / d) * -(Real.exp (-d * D s) * (-d * m s))
      field_simp [hd']
      dsimp [A, d, rowDamping, P]
      ring
    rw [hcalc]
    exact hh
  have he := scalar_decay_zero (rate := β * receiver) hD
    (z := fun s => w s j - p s) (fun s hs => by
      convert (hw j s hs).sub (hp s hs) using 1
      dsimp [heldRowRhs, S]
      ring)
    (by simp [p, heldLink, hD0, hw0])
  exact sub_eq_zero.mp (he t ht)

theorem heldRowRhs_assembled {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (Sum.inl (i, j)) =
      d.gain (fun a b => |assembledResidual d u s a b|) *
        heldRowRhs d.β (mindActivity s i) (d.drive (u i) (q i) (mindValue s i))
          (fun k => d.presence (mindTrace s k)) (mindActivity s) (mindRelation s i) j := by
  classical
  rw [relation_forcing_loss]
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (fun k => mindRelation s i k * mindActivity s k) (Finset.mem_univ j)
  dsimp [heldRowRhs]
  rw [← hs]
  ring

/-- Original equation II, with its actual D3 gain on the original residuals,
implies the held-row profile. Every holding condition is explicit. This does
not assert that unrestricted native histories have constant drive or activity. -/
theorem original_held_row_solution {C : Type*} [Fintype C] {n : ℕ}
    {T Λ : Type*} [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : ℝ → C → ℝ) (s : ℝ → MindState C n T Λ) (i : C)
    (presence activity : C → ℝ) (input H : ℝ) (D : ℝ → ℝ)
    (hd : rowDamping d.β (activity i) presence activity ≠ 0)
    (hD0 : D 0 = 0) (hw0 : ∀ j, mindRelation (s 0) i j = 0)
    (hactivity : ∀ t ∈ Icc 0 H, mindActivity (s t) = activity)
    (hpresence : ∀ t ∈ Icc 0 H, ∀ k, d.presence (mindTrace (s t) k) = presence k)
    (hinput : ∀ t ∈ Icc 0 H, d.drive (u t i) (q t i) (mindValue (s t) i) = input)
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D
      (d.gain (fun a b => |assembledResidual d (u t) (s t) a b|)) (Icc 0 H) t)
    (hw : ∀ j t, t ∈ Icc 0 H → HasDerivWithinAt (fun z => mindRelation (s z) i j)
      (assembledDrift d (u t) (q t) (s t) (Sum.inl (i, j))) (Icc 0 H) t) :
    ∀ t ∈ Icc 0 H, ∀ j, mindRelation (s t) i j =
      heldLink (rowBalance d.β (activity i) input presence activity j)
        (rowDamping d.β (activity i) presence activity) (D t) := by
  apply full_held_row_solution hd hD0 hw0 hD
  intro j t ht
  have hh := hw j t ht
  rw [heldRowRhs_assembled, hactivity t ht, hinput t ht] at hh
  have hp : (fun k => d.presence (mindTrace (s t) k)) = presence :=
    funext (hpresence t ht)
  rw [hp] at hh
  exact hh

theorem scalar_decay_solution {H rate : ℝ} {m D z : ℝ → ℝ}
    (hD0 : D 0 = 0)
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D (m t) (Icc 0 H) t)
    (hz : ∀ t ∈ Icc 0 H, HasDerivWithinAt z (-rate * m t * z t) (Icc 0 H) t) :
    ∀ t ∈ Icc 0 H, z t = z 0 * Real.exp (-rate * D t) := by
  let p := fun t => z 0 * Real.exp (-rate * D t)
  have hp : ∀ t ∈ Icc 0 H, HasDerivWithinAt p
      (-rate * m t * p t) (Icc 0 H) t := by
    intro t ht
    convert (((hD t ht).const_mul (-rate)).exp).const_mul (z 0) using 1
    dsimp [p]
    ring
  have he := scalar_decay_zero hD (z := fun t => z t - p t)
    (fun t ht => by
      convert (hz t ht).sub (hp t ht) using 1
      ring)
    (by simp [p, hD0])
  intro t ht
  exact sub_eq_zero.mp (he t ht)

/-- Complete one-element equation III under the source's conditional held
activity/delivery and identity-response assumptions. All contents enter the
prediction and decay rate; the residual trajectory is derived from III. -/
theorem held_delivery_solution {C : Type*} [Fintype C]
    {η τ reward H : ℝ} {c : C → ℝ} {v : ℝ → C → ℝ}
    (hγ : η / τ * (∑ k, (c k) ^ 2) ≠ 0)
    (hv : ∀ i t, t ∈ Icc 0 H → HasDerivWithinAt (fun z => v z i)
      (η * c i * (reward - (∑ k, c k * v t k) / τ)) (Icc 0 H) t) :
    (∀ t ∈ Icc 0 H,
      reward - (∑ k, c k * v t k) / τ =
        (reward - (∑ k, c k * v 0 k) / τ) *
          Real.exp (-(η / τ * ∑ k, (c k) ^ 2) * t)) ∧
    (∀ t ∈ Icc 0 H, ∀ i,
      v t i = v 0 i +
        η * c i * (reward - (∑ k, c k * v 0 k) / τ) /
          (η / τ * ∑ k, (c k) ^ 2) *
            (1 - Real.exp (-(η / τ * ∑ k, (c k) ^ 2) * t))) := by
  let γ := η / τ * ∑ k, (c k) ^ 2
  have hγ' : γ ≠ 0 := hγ
  let δ := fun t => reward - (∑ k, c k * v t k) / τ
  have hδ : ∀ t ∈ Icc 0 H, HasDerivWithinAt δ (-γ * 1 * δ t) (Icc 0 H) t := by
    intro t ht
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun k _ => (hv k t ht).const_mul (c k))
    have he : (∑ k, c k * (η * c k * δ t)) = (η * δ t) * ∑ k, (c k) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    convert (hs.div_const τ).const_sub reward using 1
    change -γ * 1 * δ t = -((∑ k, c k * (η * c k * δ t)) / τ)
    rw [he]
    dsimp [γ]
    ring
  have hprim : ∀ t ∈ Icc 0 H, HasDerivWithinAt (fun z : ℝ => z) 1 (Icc 0 H) t :=
    fun t _ => (hasDerivAt_id t).hasDerivWithinAt
  have hres := scalar_decay_solution (by simp) hprim hδ
  refine ⟨hres, ?_⟩
  intro t ht i
  let p := fun z => v 0 i + η * c i * δ 0 / γ * (1 - Real.exp (-γ * z))
  have hp : ∀ z ∈ Icc 0 H,
      HasDerivWithinAt p (η * c i * (δ 0 * Real.exp (-γ * z))) (Icc 0 H) z := by
    intro z _
    have hh := (((((hasDerivAt_id z).const_mul (-γ)).exp).const_sub 1).const_mul
      (η * c i * δ 0 / γ)).const_add (v 0 i)
    convert hh.hasDerivWithinAt using 1
    all_goals simp only [p, id_eq]
    all_goals field_simp [hγ']
  have hv' : ∀ z ∈ Icc 0 H, HasDerivWithinAt (fun z => v z i)
      (η * c i * (δ 0 * Real.exp (-γ * z))) (Icc 0 H) z := by
    intro z hz
    have hh := hv i z hz
    change HasDerivWithinAt (fun z => v z i) (η * c i * δ z) (Icc 0 H) z at hh
    rw [hres z hz] at hh
    exact hh
  exact eq_of_has_deriv_right_eq
    (fun z hz => interval_right_derivative (hv' z ⟨hz.1, hz.2.le⟩) hz)
    (fun z hz => interval_right_derivative (hp z ⟨hz.1, hz.2.le⟩) hz)
    (fun z hz => (hv' z hz).continuousWithinAt)
    (fun z hz => (hp z hz).continuousWithinAt)
    (by simp [p]) t ht

end
end MindFormal.CoholdingCH1

