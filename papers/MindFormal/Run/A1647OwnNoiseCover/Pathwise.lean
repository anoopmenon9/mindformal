/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.Control
import MindFormal.Run.A1647OwnNoiseCover.Dynamics
import MindFormal.Run.A1647OwnNoiseCover.NativeCover
import MindFormal.Run.A1624ActivityCover.Pathwise

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory GroupsWorld A1043LongRunAttention
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) {G : Fin N → ℝ} {W : Fin N → ℝ≥0 → Ω → ℝ}

/-- The signed ramp controls produce native IV wins on the closed plateaux.
The proof compares the actual reflected activity and takes the winner from
the original finite prefix, with the inherited release. -/
theorem cover_pathwise (floor : FloorOnly E) (clocks : CarriedClocks E)
    (Dnoise : ActivityNoise E G W) (F : (Fin n → T → ℝ) → ℝ)
    {Jb h b : ℝ} (hh : 0 < h)
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Jb)
    (hbT : 2 * (1 - (mind E).activity.g) < b)
    (hbar : 4 / 3 * (4 * h + max (mind E).reads.awarenessBar
      (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))) < b) :
    ∀ᵐ ω ∂μ, ∀ start : ℝ≥0, (∀ i, act E i start ω ≤ b) →
      (∀ i, ∀ r ∈ Icc (start : ℝ) ((start : ℝ) + (blockLen E : ℝ)),
        |(G i * W i r.toNNReal ω - G i * W i start ω) -
          coverPath (mind E).activity.ν ((mind E).pause true) b N i (r - start)| ≤ h) →
      ω ∈ coveredWithin E (fun _ ↦ start) (blockLen E) := by
  filter_upwards [activity_dynamics E floor Dnoise, clocks.release_le, E.observed.physical,
    ae_all_iff.mpr fun i ↦ (Dnoise.brownian.brownian i).cont]
    with ω hd hc hphys hW start hstart htube
  let s : ℝ := start
  have hs : 0 ≤ s := start.coe_nonneg
  let x (i : Fin N) (t : ℝ) := act E i t.toNNReal ω
  let w (i : Fin N) (t : ℝ) := G i * W i t.toNNReal ω
  have hw (i : Fin N) : Continuous (fun r ↦ G i * W i r ω) := (hW i).const_mul _
  have hT (i : Fin N) (r : ℝ) := actTarget_bounds E i r.toNNReal ω
  set ν := (mind E).activity.ν
  set ρ := (mind E).pause true
  set Tp := 1 - (mind E).activity.g
  set D := ramp ν + ρ
  set M := Tp + b
  have hL : (blockLen E : ℝ) = (N : ℝ) * D := by
    simp only [blockLen, NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  have hxstart (i : Fin N) : x i s ≤ b := by simpa only [x, s, Real.toNNReal_coe] using hstart i
  have hν : 0 < ν := (mind E).activity.ν_pos
  have hρ := E.observed.pause_positive () true
  have hD : 0 < D := add_pos (ramp_pos hν) hρ
  have hTp : 0 < Tp := sub_pos.mpr (mind E).activity.g_lt_one
  have hb : 0 < b := by linarith
  let c (i : Fin N) := coverPath ν ρ b N i
  have hc0 (i : Fin N) : c i 0 = 0 :=
    planPath_zero hD.le N (fun _ ↦ b) (fun k ↦ coverDir k i)
  let ε (i : Fin N) (r : ℝ) :=
    w i r - w i s - c i (r - s)
  have hε (i : Fin N) (r : ℝ) (hr : r ∈ Icc s (s + N * D)) : |ε i r| ≤ h := by
    simpa only [ε, w, c, s, Real.toNNReal_coe] using htube i r (by rw [hL]; exact hr)
  have hcap (i : Fin N) (t : ℝ) (ht : t ∈ Icc s (s + N * D)) :
      x i t - M ≤ h + ε i t := by
    have hl := A1624ActivityCover.coverPlan_lipschitz hν hρ hb.le i
    refine activity_upper_signed (hat := ht.1) hν (hd i (hw i) s t hs ht.1)
      (fun r _ ↦ (hT i r).2.le) (fun _ ↦ M) (c i)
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
      · have he : ν * (1 - (mind E).activity.g - M) = -(ν * b) := by
          change ν * (Tp - (Tp + b)) = _
          ring
        change M = M + (∫ r in (0 : ℝ)..(u : ℝ), ν * (1 - (mind E).activity.g - M)) +
          (c i u - c i 0) + (ν * b * (u : ℝ) - c i u)
        rw [he, intervalIntegral.integral_const, hc0]
        simp only [smul_eq_mul, sub_zero]
        ring
    · dsimp [M]
      linarith [hxstart i]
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
    have he := A1624ActivityCover.coverPlan_step hD.le j i (u := r - a)
      ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩ (ν := ν) (ρ := ρ) (b := b)
    have he1 : (j : ℕ) * D + (r - a) = r - s := by dsimp [a]; ring
    have he2 : (j : ℕ) * D = a - s := by dsimp [a]; ring
    change c i ((j : ℕ) * D + (r - a)) - c i ((j : ℕ) * D) = _ at he
    rw [he1, he2] at he
    exact he
  have hwin : ∀ t ∈ Icc (a + ramp ν) (a + ramp ν + ρ),
      focusWinner E ω t j := by
    intro t ht
    have hσ := ramp_pos hν
    have hat : a ≤ t := by linarith [ht.1]
    have htD : t ≤ a + D := by simpa only [D, add_assoc] using ht.2
    have hta : a ∈ Icc s (s + N * D) := ⟨hsa, (le_add_of_nonneg_right hD.le).trans hfit⟩
    have ht' : t ∈ Icc s (s + N * D) := ⟨hsa.trans hat, htD.trans hfit⟩
    have hdiff (i : Fin N) (r : ℝ) (hr : r ∈ Icc a t) :
        (w i r - w i a) -
          (if i = j then ν * b else -(ν * b)) * (r - a) = ε i r - ε i a := by
      rw [← hstage i r ⟨hr.1, hr.2.trans htD⟩]
      dsimp only [ε]
      ring
    have he : Real.exp (-ν * (t - a)) ≤ 1 / 4 := by
      rw [← exp_ramp hν]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hlow := activity_slope_lower (hat := hat) hν (hd j (hw j) a t ha0 hat)
      (fun r _ ↦ (hT j r).1) (c := ν * b) (δ := 2 * h)
      (by positivity) (by positivity) (by
        intro r hr
        rw [show ν * b = (if j = j then ν * b else -(ν * b)) by simp, hdiff j r hr]
        exact (abs_sub _ _).trans (by
          have hx := hε j r ⟨hsa.trans hr.1, hr.2.trans ht'.2⟩
          linarith [hε j a hta]))
    have hdivide : ν * b / ν = b := by field_simp [hν.ne']
    change referenceActivity ν (ν * b / ν) (x j a) (t - a) -
      2 * (2 * h) ≤ x j t at hlow
    rw [hdivide] at hlow
    have hxj : 3 / 4 * b - 4 * h ≤ x j t := by
      unfold referenceActivity at hlow
      have hn : 0 ≤ x j a := (hphys () a.toNNReal).1 j
      have hprod := mul_le_mul_of_nonneg_left he hb.le
      nlinarith [mul_nonneg hn (Real.exp_pos (-ν * (t - a))).le]
    have hxl (i : Fin N) (hi : i ≠ j) : x i t ≤ 4 * h := by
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
      have hupper := activity_upper_signed (hat := hat) hν (hd i (hw i) a t ha0 hat)
        (fun r _ ↦ (hT i r).2.le) (δ := h + ε i a)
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
    have hα := le_max_left (mind E).reads.awarenessBar
      (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))
    have hι := (le_max_left ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb)).trans
      (le_max_right (mind E).reads.awarenessBar _)
    have hJ := (le_max_right ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb)).trans
      (le_max_right (mind E).reads.awarenessBar _)
    have hFj := (abs_le.mp (hF (mindValue (E.observed.path () t.toNNReal ω) j))).1
    have haw : (mind E).reads.awarenessBar < x j t := by linarith
    have hat : (mind E).reads.attentionBar <
        x j t + F (mindValue (E.observed.path () t.toNNReal ω) j) := by linarith
    apply strict_winner E F ω t j (hphys () t.toNNReal) hY haw.le hat.le
    intro i hi
    have hgap : 3 / 4 * b - 8 * h - 2 * Jb ≤
        (x j t + F (mindValue (E.observed.path () t.toNNReal ω) j)) -
          (x i t + F (mindValue (E.observed.path () t.toNNReal ω) i)) := by
      linarith [hxl i hi, (abs_le.mp (hF (mindValue (E.observed.path () t.toNNReal ω) i))).2]
    linarith
  have hplateau : a + ramp ν + ρ ≤ ((start + blockLen E : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, hL]
    dsimp only [D] at hfit
    dsimp only [s] at hfit
    linarith
  obtain ⟨k, t, he, ht⟩ :=
    plateau_select E ω (by linarith [ramp_pos hν]) hplateau (hc true) hwin
  refine ⟨k, congrArg Prod.snd he, ?_⟩
  rw [show (focusSlot E (start + blockLen E) k ω).1 = t from congrArg Prod.fst he, hL]
  exact ⟨by linarith [ht.1, ramp_pos hν], by linarith [ht.2, hfit]⟩

end
end MindFormal.A1647OwnNoiseCover
