/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.CoverBlock
import MindFormal.Tools.A1624ActivityCover.Comparison
import MindFormal.Tools.A1624ActivityCover.Plan

set_option linter.style.header false

namespace MindFormal.A1624ActivityCover

noncomputable section

open Set MeasureTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

private theorem native_upper_signed (P : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t δ : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (y v : ℝ → ℝ) (hy : Continuous y) (hv : Continuous v)
    (hy0 : ∀ u ∈ Icc 0 (t - a), 0 ≤ y u)
    (hreg : ∃ k : C(HorizonTime (t - a), ℝ), Monotone k ∧
      ∀ u : HorizonTime (t - a), y u = y 0 +
        (∫ r in (0 : ℝ)..(u : ℝ), P.data.activity.ν * (1 - P.data.activity.g - y r)) +
          (v u - v 0) + k u)
    (hstart : mindActivity (P.state a) i - y 0 ≤ δ)
    (hdriver : ∀ r ∈ Icc a t, -δ ≤
      (P.driver r.toNNReal (.inr (.inl i)) - P.driver a.toNNReal (.inr (.inl i))) -
        (v (r - a) - v 0)) :
    mindActivity (P.state t) i - y (t - a) ≤ δ +
      ((P.driver t.toNNReal (.inr (.inl i)) - P.driver a.toNNReal (.inr (.inl i))) -
        (v (t - a) - v 0)) := by
  let H : ℝ≥0 := ⟨t, ha.trans hat⟩
  let c : HorizonTime (H : ℝ) := ⟨a, ha, hat⟩
  have hD : 0 ≤ t - a := sub_nonneg.mpr hat
  let x : C(HorizonTime (t - a), ℝ) := shiftPath c (pathCoordinate ((P.toFinite H).response
    (P.toFinite H).coupledHistory) (.inr (.inl i)))
  let w := shiftPath c (pathCoordinate (P.toFinite H).driver (.inr (.inl i)))
  let Y : C(HorizonTime (t - a), ℝ) := ⟨fun u ↦ y u, hy.comp continuous_subtype_val⟩
  let V : C(HorizonTime (t - a), ℝ) := ⟨fun u ↦ v u, hv.comp continuous_subtype_val⟩
  let f : ℝ → ℝ := fun r ↦ P.data.activity.ν * (P.target i (a + r) - x.IccExtend hD r)
  let g : ℝ → ℝ := fun r ↦ P.data.activity.ν * (1 - P.data.activity.g - y r)
  let o : HorizonTime (t - a) := ⟨0, le_rfl, hD⟩
  let z : HorizonTime (t - a) := ⟨t - a, hD, le_rfl⟩
  have hx (u : HorizonTime (t - a)) : x u = mindActivity (P.state (a + u)) i :=
    P.shift_activity H c i u
  have hw (u : HorizonTime (t - a)) : w u = P.driver (a + u).toNNReal (.inr (.inl i)) :=
    P.shift_driver H c i u
  have hxo : x o = mindActivity (P.state a) i := by simpa [o] using hx o
  have hwo : w o = P.driver a.toNNReal (.inr (.inl i)) := by simpa [o] using hw o
  have hsum : a + (t - a) = t := by ring
  have hxz : x z = mindActivity (P.state t) i := by simpa only [z, hsum] using hx z
  have hwz : w z = P.driver t.toNNReal (.inr (.inl i)) := by simpa only [z, hsum] using hw z
  have hbase : ScalarDynamics hD x w f := P.activity_window_dynamics H c i
  have hg : Continuous g := continuous_const.mul (continuous_const.sub hy)
  have hc := scalar_dissipative_upper_signed hD x Y w V f g hbase
    (hg.intervalIntegrable _ _) (fun u ↦ hy0 u u.2) hreg z
    (show x o - y 0 ≤ δ by rwa [hxo]) (by
      intro u _
      change -δ ≤ (w u - w o) - (v u - v 0)
      rw [hw u, hwo]
      have hu : a + (u : ℝ) - a = u := by ring
      simpa only [hu] using hdriver (a + u) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩)
    (by
      intro u _ hu
      change P.data.activity.ν * (P.target i (a + u) - x.IccExtend hD u) ≤
        P.data.activity.ν * (1 - P.data.activity.g - y u)
      rw [show x.IccExtend hD u = x u from Set.IccExtend_val hD x u]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (P.target_bounds i (a + u)).2.le hu) P.data.activity.ν_pos.le)
  change x z - y (t - a) ≤ δ + ((w z - w o) - (v (t - a) - v 0)) at hc
  rwa [hxz, hwz, hwo] at hc

/-- The cover control changes by exactly its signed constant slope inside
each stage, including the two endpoints. -/
theorem coverPlan_step {ν ρ b u : ℝ} (hD : 0 ≤ ramp ν + ρ)
    (stage item : Fin N) (hu : u ∈ Icc 0 (ramp ν + ρ)) :
    coverPath ν ρ b N item ((stage : ℕ) * (ramp ν + ρ) + u) -
      coverPath ν ρ b N item ((stage : ℕ) * (ramp ν + ρ)) =
      (if item = stage then ν * b else -(ν * b)) * u := by
  have h := planPath_step (ν := ν) hD stage.isLt (fun _ ↦ b) (fun k ↦ coverDir k item)
    hu.1 hu.2
  change _ - _ = ν * b * coverDir (stage : ℕ) item * u at h
  have hsign : coverDir (stage : ℕ) item = if item = stage then 1 else -1 := by
    simp only [coverDir, Fin.ext_iff]
  unfold coverPath
  rw [h, hsign]
  split_ifs <;> ring

/-- The continuous plan has one global Lipschitz bound at its slope size. -/
theorem coverPlan_lipschitz {ν ρ b : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (i : Fin N) : LipschitzWith (Real.toNNReal (ν * b)) (coverPath ν ρ b N i) := by
  apply planPath_lipschitz_of_slope_bound (add_nonneg (ramp_pos hν).le hρ.le)
  intro k _
  rw [Real.coe_toNNReal _ (mul_nonneg hν.le hb), abs_mul,
    abs_of_nonneg (mul_nonneg hν.le hb)]
  simp only [coverDir]
  split_ifs <;> simp

/-- On a full activity tube, the whole block includes a native selection
of each item. Only the original activity equation and the native focus
clock are used by the comparison. -/
theorem cover_pathwise (P : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    {Jb s h b : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hY : ∀ z, P.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Jb)
    (hstart : ∀ i, mindActivity (P.state s) i ≤ b)
    (hbT : 2 * (1 - P.data.activity.g) < b)
    (hbar : 4 / 3 * (4 * h + max P.reads.awarenessBar
      (max (P.reads.attentionBar + Jb) (4 * h + 2 * Jb))) < b)
    (htube : ∀ i, ∀ r ∈ Icc s (s + N * (ramp P.data.activity.ν + P.pause true)),
      |P.driver r.toNNReal (.inr (.inl i)) - P.driver s.toNNReal (.inr (.inl i)) -
        coverPath P.data.activity.ν (P.pause true) b N i (r - s)| ≤ h) :
    ∀ j : Fin N, ∃ k t, P.event true k = some (t, j) ∧
      t ∈ Icc s (s + N * (ramp P.data.activity.ν + P.pause true)) := by
  set ν := P.data.activity.ν
  set ρ := P.pause true
  set Tp := 1 - P.data.activity.g
  set D := ramp ν + ρ
  set M := Tp + b
  have hν : 0 < ν := P.data.activity.ν_pos
  have hρ := P.pause_pos true
  have hD : 0 < D := add_pos (ramp_pos hν) hρ
  have hTp : 0 < Tp := sub_pos.mpr P.data.activity.g_lt_one
  have hb : 0 < b := by linarith
  let c (i : Fin N) := coverPath ν ρ b N i
  have hc0 (i : Fin N) : c i 0 = 0 :=
    planPath_zero hD.le N (fun _ ↦ b) (fun k ↦ coverDir k i)
  let ε (i : Fin N) (r : ℝ) :=
    P.driver r.toNNReal (.inr (.inl i)) - P.driver s.toNNReal (.inr (.inl i)) - c i (r - s)
  have hε (i : Fin N) (r : ℝ) (hr : r ∈ Icc s (s + N * D)) : |ε i r| ≤ h :=
    htube i r hr
  have hcap (i : Fin N) (t : ℝ) (ht : t ∈ Icc s (s + N * D)) :
      mindActivity (P.state t) i - M ≤ h + ε i t := by
    have hl := coverPlan_lipschitz hν hρ hb.le i
    refine native_upper_signed P i hs ht.1 (fun _ ↦ M) (c i)
      continuous_const hl.continuous (fun _ _ ↦ by dsimp [M]; positivity) ?_ ?_ ?_
      |>.trans_eq (by rw [hc0, sub_zero])
    · let k : C(HorizonTime (t - s), ℝ) :=
        ⟨fun u ↦ ν * b * (u : ℝ) - c i u,
          ((continuous_const.mul continuous_id : Continuous (fun r : ℝ ↦ ν * b * r)).sub
            hl.continuous).comp continuous_subtype_val⟩
      refine ⟨k, fun u v huv ↦ ?_, fun u ↦ ?_⟩
      · have hl' := hl.dist_le_mul (v : ℝ) (u : ℝ)
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hν.le hb.le),
          abs_of_nonneg (sub_nonneg.mpr (show (u : ℝ) ≤ (v : ℝ) from huv))] at hl'
        have h := (le_abs_self (c i v - c i u)).trans hl'
        change ν * b * u - c i u ≤ ν * b * v - c i v
        linarith
      · have he : ν * (1 - P.data.activity.g - M) = -(ν * b) := by
          change ν * (Tp - (Tp + b)) = _
          ring
        change M = M + (∫ r in (0 : ℝ)..(u : ℝ), ν * (1 - P.data.activity.g - M)) +
          (c i u - c i 0) + (ν * b * (u : ℝ) - c i u)
        rw [he, intervalIntegral.integral_const, hc0]
        simp only [smul_eq_mul, sub_zero]
        ring
    · dsimp [M]
      linarith [hstart i]
    · intro r hr
      have he := (abs_le.mp (hε i r ⟨hr.1, hr.2.trans ht.2⟩)).1
      simpa only [ε, hc0, sub_zero] using he
  intro j
  let a : ℝ := s + (j : ℕ) * D
  have hsa : s ≤ a := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hD.le)
  have ha0 : 0 ≤ a := hs.trans hsa
  have hfit : a + D ≤ s + N * D := by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    dsimp only [a]
    nlinarith [mul_le_mul_of_nonneg_right hj hD.le]
  have hstage (i : Fin N) (r : ℝ) (hr : r ∈ Icc a (a + D)) :
      c i (r - s) - c i (a - s) =
        (if i = j then ν * b else -(ν * b)) * (r - a) := by
    have he := coverPlan_step hD.le j i (u := r - a)
      ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩ (ν := ν) (ρ := ρ) (b := b)
    have he1 : (j : ℕ) * D + (r - a) = r - s := by dsimp [a]; ring
    have he2 : (j : ℕ) * D = a - s := by dsimp [a]; ring
    change c i ((j : ℕ) * D + (r - a)) - c i ((j : ℕ) * D) = _ at he
    rw [he1, he2] at he
    exact he
  have hwin : ∀ t ∈ Icc (a + ramp ν) (a + ramp ν + ρ),
      NativeWinner (focusGuard P t) (focusScore P t) j := by
    intro t ht
    have hσ := ramp_pos hν
    have hat : a ≤ t := by linarith [ht.1]
    have htD : t ≤ a + D := by simpa only [D, add_assoc] using ht.2
    have hta : a ∈ Icc s (s + N * D) := ⟨hsa, (le_add_of_nonneg_right hD.le).trans hfit⟩
    have ht' : t ∈ Icc s (s + N * D) := ⟨hsa.trans hat, htD.trans hfit⟩
    have hdiff (i : Fin N) (r : ℝ) (hr : r ∈ Icc a t) :
        (P.driver r.toNNReal (.inr (.inl i)) - P.driver a.toNNReal (.inr (.inl i))) -
          (if i = j then ν * b else -(ν * b)) * (r - a) = ε i r - ε i a := by
      rw [← hstage i r ⟨hr.1, hr.2.trans htD⟩]
      dsimp only [ε]
      ring
    have he : Real.exp (-ν * (t - a)) ≤ 1 / 4 := by
      rw [← exp_ramp hν]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hlow := (slope_window P j ha0 hat (c := ν * b) (δ := 2 * h)
      (by positivity) (by
        intro r hr
        rw [show ν * b = (if j = j then ν * b else -(ν * b)) by simp, hdiff j r hr]
        exact (abs_sub _ _).trans (by
          have hx := hε j r ⟨hsa.trans hr.1, hr.2.trans ht'.2⟩
          linarith [hε j a hta]))).1 (by positivity)
    have hdivide : ν * b / ν = b := by field_simp [hν.ne']
    change referenceActivity ν (ν * b / ν) (mindActivity (P.state a) j) (t - a) -
      2 * (2 * h) ≤ mindActivity (P.state t) j at hlow
    rw [hdivide] at hlow
    have hxj : 3 / 4 * b - 4 * h ≤ mindActivity (P.state t) j := by
      unfold referenceActivity at hlow
      have hn : 0 ≤ mindActivity (P.state a) j := (P.realPath a).property.1 j
      have hprod := mul_le_mul_of_nonneg_left he hb.le
      nlinarith [mul_nonneg hn (Real.exp_pos (-ν * (t - a))).le]
    have hxl (i : Fin N) (hi : i ≠ j) : mindActivity (P.state t) i ≤ 4 * h := by
      let y (u : ℝ) := max (referenceActivity ν (Tp - b) M u) 0
      let v (u : ℝ) := -(ν * b) * u
      have hy : Continuous y := (reference_continuous _ _ _).max continuous_const
      have hv : Continuous v := continuous_const.mul continuous_id
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hy0 : y 0 = M := by simp [y, referenceActivity_zero, max_eq_left hM]
      have hK : Tp + (-(ν * b)) / ν = Tp - b := by rw [neg_div, hdivide]; ring
      have hreg := cap_upper (H := t - a) (ν := ν) (c := -(ν * b)) (Tp := Tp)
        (sub_nonneg.mpr hat) hν hM
      rw [hK] at hreg
      have hupper := native_upper_signed P i ha0 hat (δ := h + ε i a)
        y v hy hv (fun u _ ↦ le_max_right _ _) (by
          simpa only [capPath, linePath, ContinuousMap.coe_mk, y, v, Tp] using hreg)
        (by rw [hy0]; exact hcap i a hta) (by
          intro r hr
          have hn := (abs_le.mp (hε i r ⟨hsa.trans hr.1, hr.2.trans ht'.2⟩)).1
          have hd := hdiff i r hr
          simp only [hi, ite_false] at hd
          simp only [v, mul_zero, sub_zero]
          linarith)
      have hd := hdiff i t ⟨hat, le_rfl⟩
      simp only [hi, ite_false] at hd
      simp only [v, mul_zero, sub_zero] at hupper
      have hyend : y (t - a) = 0 := by
        apply max_eq_right
        unfold referenceActivity
        have hm : M - (Tp - b) = 2 * b := by dsimp [M]; ring
        rw [hm]
        have hprod := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * b)
        linarith
      linarith [hupper, (abs_le.mp (hε i t ht')).2]
    have hα := le_max_left P.reads.awarenessBar
      (max (P.reads.attentionBar + Jb) (4 * h + 2 * Jb))
    have hι := (le_max_left (P.reads.attentionBar + Jb) (4 * h + 2 * Jb)).trans
      (le_max_right P.reads.awarenessBar _)
    have hJ := (le_max_right (P.reads.attentionBar + Jb) (4 * h + 2 * Jb)).trans
      (le_max_right P.reads.awarenessBar _)
    have hFj := (abs_le.mp (hF (mindValue (P.state t) j))).1
    have haw : P.reads.awarenessBar < mindActivity (P.state t) j := by linarith
    have hat : P.reads.attentionBar <
        mindActivity (P.state t) j + F (mindValue (P.state t) j) := by linarith
    apply dominant_wins P F hY t j haw.le hat.le
    intro i hi
    have hgap : 3 / 4 * b - 8 * h - 2 * Jb ≤
        (mindActivity (P.state t) j + F (mindValue (P.state t) j)) -
          (mindActivity (P.state t) i + F (mindValue (P.state t) i)) := by
      linarith [hxl i hi, (abs_le.mp (hF (mindValue (P.state t) i))).2]
    linarith
  obtain ⟨k, t, he, ht⟩ := plateau_select P (by linarith [ramp_pos hν]) hwin
  exact ⟨k, t, he, ⟨by linarith [ht.1, ramp_pos hν], by linarith [ht.2, hfit]⟩⟩

end
end MindFormal.A1624ActivityCover
