/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.ScoreCorridor
import MindFormal.Tools.A946ScalarBridge.DampedWeighted

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The sharp native frozen-bank bridge with the decaying kernel retained.
The enclosure, every writer and every input/focus discrepancy are the same
as in the exponential certificate; none is replaced by a successful tube. -/
theorem frozen_damped_corridor (G : PhysicalGlobalData N n T Λ)
    {t1 H X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ht1H : t1 ≤ H) (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, G.data.rate l ≤ lam) (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (hU : ∀ s ∈ Icc 0 t1, G.input s ∈ Ureg)
    (hKW : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift G.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift G.data u q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hξx : ∀ s ∈ Icc 0 t1, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖx)
    (hξW : ∀ s ∈ Icc 0 t1, ∀ i j, |G.driver s.toNNReal (.inl (i, j))| ≤ ϖW)
    (hξv : ∀ s ∈ Icc 0 t1, ∀ i b τ, |G.driver s.toNNReal (.inr (.inr (.inl (i, b, τ))))| ≤ ϖv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc 0 t1, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc 0 t1, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧ max (xb0 i) (1 - G.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (G.heldTarget ub qb xb i) volume 0 t1)
    (hxb : ∀ t ∈ Icc 0 t1, ∀ i, xb t i = expConv G.data.activity.ν (xb0 i)
      (G.heldTarget ub qb xb i) t)
    (hd0 : ∀ i, |mindActivity (G.state 0) i - xb0 i| ≤ d0)
    (hLD : ∀ w ∈ Icc 0 t1, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue (G.state 0) ℓ b τ| ≤ ρv) →
      |G.data.drive (G.input w ℓ) (G.pulse w ℓ) v -
        G.data.drive (ub w ℓ) (qb w ℓ) (mindValue (G.state 0) ℓ)| ≤
        Lu * |G.input w ℓ - ub w ℓ| + Lq * |G.pulse w ℓ - qb w ℓ| +
          Lv * ‖v - mindValue (G.state 0) ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |G.data.residue r - G.data.residue (mindTrace (G.state 0) ℓ)| ≤
        LR * ‖r - mindTrace (G.state 0) ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox (G.state 0) X Xr ρW ρv s →
      InCorridorBox (G.state 0) X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |G.data.transform.ψ (corridorRaw G.data u q s ℓ) -
        G.data.transform.ψ (corridorRaw G.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw G.data u q s ℓ - corridorRaw G.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : IntervalIntegrable (fun w ↦ ‖G.input w - ub w‖) volume 0 t1)
    (hqi : IntervalIntegrable (fun w ↦ ‖G.pulse w - qb w‖) volume 0 t1)
    (hΔu : ∀ t ∈ Icc 0 t1, G.data.activity.ν * ∫ w in (0 : ℝ)..t,
      Real.exp (-G.data.activity.ν * (t - w)) * ‖G.input w - ub w‖ ≤ Δu)
    (hΔq : ∀ t ∈ Icc 0 t1, G.data.activity.ν * ∫ w in (0 : ℝ)..t,
      Real.exp (-G.data.activity.ν * (t - w)) * ‖G.pulse w - qb w‖ ≤ Δq) :
    let ν := G.data.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / G.data.activity.σ
    let Lstar := Lψ / G.data.activity.σ * ∑ ℓ, ∑ j, |mindRelation (G.state 0) ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    ∀ t ∈ Icc 0 t1, ∀ i,
      |mindActivity (G.state t) i - xb t i| ≤
        (d0 + 2 * ϖx + εT) * dampedAmplification ν Lstar H := by
  intro ν εW εv εr LT Lstar εT t ht i
  have hν : 0 < ν := G.data.activity.ν_pos
  set σ := G.data.activity.σ with hσdef
  set g := G.data.activity.g with hgdef
  have hσ : 0 < σ := G.data.activity.σ_pos
  have ht1 : 0 ≤ t1 := ht.1.trans ht.2
  have hH : 0 ≤ H := ht1.trans ht1H
  have hbox := G.box_closure ht1H hXr hr0 hlam hKW0 hKv0 hU hKW hKv hξx hξW hξv hcW hcv hcx
  set s0 := G.state 0 with hs0
  set Nc : ℝ := (Fintype.card (Fin N) : ℝ) with hNc
  have hNc0 : 0 ≤ Nc := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by
    have := hcx i
    have := le_max_right (mindActivity s0 i) (1 - g)
    have := G.data.activity.g_lt_one
    linarith
  have hKWH : 0 ≤ KW * H := mul_nonneg hKW0 hH
  have hKvH : 0 ≤ Kv * H := mul_nonneg hKv0 hH
  have hρW : 0 ≤ ρW := by linarith
  have hρv : 0 ≤ ρv := by linarith
  have hεW : 0 ≤ εW := by positivity
  have hεv : 0 ≤ εv := by positivity
  have hεr : 0 ≤ εr := le_min (hX0.trans hXr) (mul_nonneg (mul_nonneg hlam0 (hX0.trans hXr)) hH)
  set C0 : ℝ := Lv * εv + LR * εr + Nc * X * εW with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hLT0 : 0 ≤ LT := by positivity
  have hLstar0 : 0 ≤ Lstar := by positivity
  set Tb : Fin N → ℝ → ℝ := G.heldTarget ub qb xb with hTbdef
  let xs : ℝ → Fin N → ℝ := fun w j ↦ mindActivity (G.state w) j
  have hxs_c : Continuous xs := continuous_pi fun j ↦ (continuous_apply _).comp G.state.continuous
  -- the held activities stay in [0,X]
  have hxbb : ∀ w ∈ Icc 0 t1, ∀ k, 0 ≤ xb w k ∧ xb w k ≤ X := by
    intro w hw k
    rw [hxb w hw k]
    have hsub : uIcc 0 w ⊆ uIcc 0 t1 := by
      rw [uIcc_of_le hw.1, uIcc_of_le ht1]; exact Icc_subset_Icc le_rfl hw.2
    have hb := expConv_bounds (M := 1 - g) hν hw.1 (hxb0 k).1 ((hTbi k).mono_set hsub)
      (fun w' _ ↦ (assembledTarget_bounds G.data (ub w') (qb w') _ k).1)
      (fun w' _ ↦ (assembledTarget_bounds G.data (ub w') (qb w') _ k).2.le)
    exact ⟨hb.1, hb.2.trans (hxb0 k).2⟩
  -- the pointwise target discrepancy
  have hbound (w : ℝ) (hw : w ∈ Icc 0 t1) (k : Fin N) :
      |G.target k w - Tb k w| ≤ LT * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
        Lstar * ‖xs w - xb w‖ := by
    obtain ⟨hbx, -, hWb, hvb, hrb⟩ := hbox w hw
    have hwH : w ≤ H := hw.2.trans ht1H
    have hWε (ℓ j : Fin N) : |mindRelation (G.state w) ℓ j - mindRelation s0 ℓ j| ≤ εW :=
      (hWb ℓ j).trans (by have := mul_le_mul_of_nonneg_left hwH hKW0; linarith)
    have hvε (ℓ : Fin N) (b : Fin n) (τ : T) :
        |mindValue (G.state w) ℓ b τ - mindValue s0 ℓ b τ| ≤ εv :=
      (hvb ℓ b τ).trans (by have := mul_le_mul_of_nonneg_left hwH hKv0; linarith)
    have hrε (ℓ : Fin N) (l : Λ) : |mindTrace (G.state w) ℓ l - mindTrace s0 ℓ l| ≤ εr :=
      (hrb ℓ l).trans (min_le_min le_rfl
        (mul_le_mul_of_nonneg_left hwH (mul_nonneg hlam0 (hX0.trans hXr))))
    have hheld : InCorridorBox s0 X Xr ρW ρv (heldState s0 (xb w)) :=
      ⟨fun j ↦ hxbb w hw j, fun j l ↦ ⟨(G.realPath 0).property.2 j l, hr0 j l⟩,
        fun ℓ j ↦ by
          change |mindRelation s0 ℓ j - mindRelation s0 ℓ j| ≤ ρW
          simp [hρW],
        fun ℓ b τ ↦ by
          change |mindValue s0 ℓ b τ - mindValue s0 ℓ b τ| ≤ ρv
          simp [hρv]⟩
    have hφ (j : Fin N) : |mindActivity (G.state w) j - xb w j| ≤ ‖xs w - xb w‖ := by
      have := norm_le_pi_norm (xs w - xb w) j
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have hraw (ℓ : Fin N) :
        |corridorRaw G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          corridorRaw G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ| ≤
        Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
      have hu1 : |G.input w ℓ - ub w ℓ| ≤ ‖G.input w - ub w‖ := by
        have := norm_le_pi_norm (G.input w - ub w) ℓ
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have hq1 : |G.pulse w ℓ - qb w ℓ| ≤ ‖G.pulse w - qb w‖ := by
        have := norm_le_pi_norm (G.pulse w - qb w) ℓ
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have hvn : ‖mindValue (G.state w) ℓ - mindValue s0 ℓ‖ ≤ εv := by
        refine (pi_norm_le_iff_of_nonneg hεv).mpr fun b ↦ ?_
        refine (pi_norm_le_iff_of_nonneg hεv).mpr fun τ ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
        exact hvε ℓ b τ
      have hrn : ‖mindTrace (G.state w) ℓ - mindTrace s0 ℓ‖ ≤ εr := by
        refine (pi_norm_le_iff_of_nonneg hεr).mpr fun l ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hrε ℓ l
      have hD := hLD w hw ℓ (mindValue (G.state w) ℓ)
        (fun b τ ↦ (hvε ℓ b τ).trans (by linarith))
      have hR := hLR ℓ (mindTrace (G.state w) ℓ) (fun l ↦ ⟨(G.realPath w).property.2 ℓ l,
        (hbx.2.1 ℓ l).2⟩)
      have hdiff := corridorRaw_diff G.data (G.state w) s0 (G.input w) (ub w) (G.pulse w) (qb w)
        (xb w) ℓ (X := X) (εW := εW) (εv := εv) (εr := εr)
        (hD.trans (by gcongr))
        (hR.trans (mul_le_mul_of_nonneg_left hrn hLR0))
        (fun j ↦ hbx.1 j) (fun j ↦ hWε ℓ j)
      have hsumφ : ∑ j, |mindRelation s0 ℓ j| * |mindActivity (G.state w) j - xb w j| ≤
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hφ j) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hu1 hLu0
      have := mul_le_mul_of_nonneg_left hq1 hLq0
      linarith
    have hJ (ℓ : Fin N) :
        |assembledInputs G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ| ≤
        Lψ * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) :=
      (hLψ _ _ _ _ _ _ hbx hheld (G.input_nonneg w) (hU w hw) (hub w hw).1 (hub w hw).2
        (G.pulse_mem w) (hqb w hw) ℓ).trans (mul_le_mul_of_nonneg_left (hraw ℓ) hLψ0)
    have hT := normalizedTarget_lipschitz (g := g) hσ
      (assembledInputs G.data (G.input w) (G.pulse w) (G.state w))
      (assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)))
      (fun _ ↦ G.data.transform.nonneg _) (fun _ ↦ G.data.transform.nonneg _) k
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Fin N))) ↦ hJ ℓ
    have hrw : ∑ ℓ : Fin N, Lψ * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
        (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) =
        Lψ * Nc * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lψ * (∑ ℓ, ∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
      set A := Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0
      rw [Finset.sum_congr rfl (fun ℓ _ ↦ mul_add Lψ A _), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hrw] at hsum
    change |G.target k w - Tb k w| ≤ _
    refine hT.trans ?_
    have h1σ : 0 ≤ 1 / σ := by positivity
    calc 1 / σ * ∑ ℓ, |assembledInputs G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ|
        ≤ 1 / σ * (Lψ * Nc * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lψ * (∑ ℓ, ∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) :=
          mul_le_mul_of_nonneg_left hsum h1σ
      _ = LT * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lstar * ‖xs w - xb w‖ := by
        have hLT : LT = Nc * Lψ / σ := rfl
        have hLs : Lstar = Lψ / σ * ∑ ℓ, ∑ j, |mindRelation s0 ℓ j| := rfl
        rw [hLT, hLs]
        field_simp
  -- the comparison's activities are continuous on [0,t1]
  have hxbc : ContinuousOn xb (Icc 0 t1) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    have hac := (expConv_integral (ν := ν) (x₀ := xb0 k) ht1 (hTbi k)).1
    have hc := hac.continuousOn
    rw [uIcc_of_le ht1] at hc
    exact hc.congr fun w hw ↦ hxb w hw k
  set φ : ℝ → ℝ := fun w ↦ ‖xs w - xb w‖ with hφdef
  have hφc : ContinuousOn φ (Icc 0 t1) := ((hxs_c.continuousOn).sub hxbc).norm
  have hφ0 (w : ℝ) : 0 ≤ φ w := norm_nonneg _
  have hΔu0 : 0 ≤ Δu := by simpa using hΔu 0 ⟨le_rfl, ht1⟩
  have hΔq0 : 0 ≤ Δq := by simpa using hΔq 0 ⟨le_rfl, ht1⟩
  have hd00 : 0 ≤ d0 := (abs_nonneg _).trans (hd0 i)
  have hεTe : εT = LT * Lu * Δu + LT * Lq * Δq + LT * C0 * (1 - Real.exp (-ν * H)) := by
    change LT * (C0 * (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq) = _
    ring
  have hεT : 0 ≤ εT := by
    have h1 : Real.exp (-ν * H) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg hν.le hH; linarith)
    have h2 : 0 ≤ 1 - Real.exp (-ν * H) := by linarith
    rw [hεTe]
    have := mul_nonneg (mul_nonneg hLT0 hLu0) hΔu0
    have := mul_nonneg (mul_nonneg hLT0 hLq0) hΔq0
    have := mul_nonneg (mul_nonneg hLT0 hC00) h2
    linarith
  -- the integral inequality for the discrepancy
  have hineq (t' : ℝ) (ht' : t' ∈ Icc 0 t1) :
      φ t' ≤ (d0 + 2 * ϖx + εT) + ν * Lstar *
        ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * φ w := by
    have hsub : uIcc 0 t' ⊆ uIcc 0 t1 := by
      rw [uIcc_of_le ht'.1, uIcc_of_le ht1]; exact Icc_subset_Icc le_rfl ht'.2
    have hIcc : Icc 0 t' ⊆ Icc 0 t1 := Icc_subset_Icc le_rfl ht'.2
    have hφi : IntervalIntegrable φ volume 0 t' :=
      (hφc.mono hIcc).intervalIntegrable_of_Icc ht'.1
    have hφint0 : 0 ≤ ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * φ w :=
      intervalIntegral.integral_nonneg ht'.1 fun w _ ↦ mul_nonneg (Real.exp_pos _).le (hφ0 w)
    have hR0 : 0 ≤ (d0 + 2 * ϖx + εT) + ν * Lstar *
        ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * φ w := by
      have h1 : 0 ≤ ν * Lstar * ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * φ w :=
        mul_nonneg (mul_nonneg hν.le hLstar0) hφint0
      linarith
    change ‖xs t' - xb t'‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg hR0).mpr fun k ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hRP5 := G.activity_near_targetConv k (fun s hs ↦ hξx s hs k) t' ht'
    have hTk := (G.target_integrable k ht1).mono_set hsub
    have hTbk : IntervalIntegrable (Tb k) volume 0 t' := (hTbi k).mono_set hsub
    have hgap := expConv_sub_le hν ht'.1 hTk hTbk (hd0 k)
    have hxbk : expConv ν (xb0 k) (Tb k) t' = xb t' k := (hxb t' ht' k).symm
    rw [hxbk] at hgap
    have hwb := expConv_weighted_retained (f := fun w ↦ G.target k w - Tb k w)
      (a := fun w ↦ ‖G.input w - ub w‖) (b := fun w ↦ ‖G.pulse w - qb w‖) (φ := φ)
      (Ca := LT * Lu) (Cb := LT * Lq) (C0 := LT * C0) (Cφ := Lstar) hν ht'.1
      (ht'.2.trans ht1H) (mul_nonneg hLT0 hLu0) (mul_nonneg hLT0 hLq0) (mul_nonneg hLT0 hC00)
      hLstar0 (hTk.sub hTbk) (hui.mono_set hsub) (hqi.mono_set hsub) hφi (fun w _ ↦ hφ0 w)
      (fun w hw ↦ by
        have hb := hbound w (hIcc hw) k
        change |G.target k w - Tb k w| ≤ _
        linarith)
      (hΔu t' ht') (hΔq t' ht')
    have hm : |mindActivity (G.state t') k - G.targetConv k t'| ≤ 2 * ϖx := hRP5
    unfold PhysicalGlobalData.targetConv at hm
    have h1 := abs_sub_le (mindActivity (G.state t') k)
      (expConv ν (mindActivity s0 k) (G.target k) t') (xb t' k)
    rw [hεTe]
    change |xs t' k - xb t' k| ≤ _
    change |mindActivity (G.state t') k - xb t' k| ≤ _
    linarith
  -- Grönwall on the clamped discrepancy
  set π : ℝ → ℝ := fun w ↦ max 0 (min w t1) with hπ
  have hπc : Continuous π := by fun_prop
  have hπmem (w : ℝ) : π w ∈ Icc 0 t1 := ⟨le_max_left _ _, max_le ht1 (min_le_right _ _)⟩
  have hπid (w : ℝ) (hw : w ∈ Icc 0 t1) : π w = w := by
    simp only [hπ, min_eq_left hw.2, max_eq_right hw.1]
  set ψ : ℝ → ℝ := fun w ↦ φ (π w) with hψ
  have hψc : Continuous ψ := hφc.comp_continuous hπc hπmem
  have hψle : ∀ t' ∈ Icc 0 t1,
      ψ t' ≤ (d0 + 2 * ϖx + εT) + ν * Lstar *
        ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * ψ w := by
    intro t' ht'
    have hint : (∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * ψ w) =
        ∫ w in (0 : ℝ)..t', Real.exp (-ν * (t' - w)) * φ w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le ht'.1] at hw
      simp only [hψ, hπid w ⟨hw.1, hw.2.trans ht'.2⟩]
    rw [hint]
    simp only [hψ, hπid t' ht']
    exact hineq t' ht'
  have hgr := damped_kernel_bound hν hLstar0 ψ hψc hψle t ht
  have hit : |mindActivity (G.state t) i - xb t i| ≤ φ t := by
    have := norm_le_pi_norm (xs t - xb t) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hψt : ψ t = φ t := by simp only [hψ, hπid t ht]
  have hexp : dampedAmplification ν Lstar t ≤ dampedAmplification ν Lstar H :=
    dampedAmplification_mono hν.le hLstar0 (ht.2.trans ht1H)
  have hA : 0 ≤ d0 + 2 * ϖx + εT := by linarith
  calc |mindActivity (G.state t) i - xb t i| ≤ φ t := hit
    _ = ψ t := hψt.symm
    _ ≤ (d0 + 2 * ϖx + εT) * dampedAmplification ν Lstar t := hgr
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hA


end
end MindFormal.A946ScalarBridge
