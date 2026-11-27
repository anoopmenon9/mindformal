import MindFormal.Example.A705SupportPrograms.ReturnOutcome

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The pathwise small-noise analysis of the deterministic reply. On one
realization with continuous zero-start ground paths, every small enough noise level
whose run uses those paths acts first at a native crossing `τ` near `t*`, is aware
by one exactly when `τ < t*`, and the sign of the projected linear response `Z`
decides the side of `t*` once the noise is small. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The size factor `e^{L T0}`. -/
def eL : ℝ := Real.exp (loc.L * loc.T0)

theorem eL_pos : 0 < eL := Real.exp_pos _

theorem exp_le_eL (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : Real.exp (loc.L * t) ≤ eL :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 loc.hL)

/-- The quadratic remainder constant. -/
def Qc (W : ℝ) : ℝ := loc.K * (W * eL) ^ 2 * loc.T0 * eL

theorem Qc_nonneg (W : ℝ) : 0 ≤ Qc W := by
  unfold Qc; have := loc.hK; have := loc.hT0; have := eL_pos; positivity

theorem rem_eq (χ W : ℝ) : loc.K * (χ * W * eL) ^ 2 * loc.T0 * eL = χ ^ 2 * Qc W := by
  unfold Qc; ring

/-- The pathwise small-noise package. -/
theorem small_noise (ω : Ω) (hc : ∀ k, Continuous fun t ↦ G.brownian k t ω)
    (h0 : ∀ k, G.brownian k 0 ω = 0) :
    ∃ W : ℝ, 0 ≤ W ∧ ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ (hχ : 0 < χ), χ < χ0 →
      (expR G hG χ hχ).own.data.toPhysicalNoiseData.Good ω →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c,
        ((expR G hG χ hχ).supportHistory ω).driver t.toNNReal c = χ * groundPath G ω t c) →
      ∃ τ ∈ Ioo 0 C.δ,
        (∀ H : ℝ≥0, τ ≤ H →
          ((((expR G hG χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1)) ∧
        scoreL (((expR G hG χ hχ).supportHistory ω).state τ) = C.a ∧
        (∀ s ∈ Ico 0 τ, scoreL (((expR G hG χ hχ).supportHistory ω).state s) < C.a) ∧
        |τ - C.tstar| ≤ 10 * (‖scoreL‖ * (χ * W * eL)) ∧
        (ω ∈ hit (expR G hG χ hχ) ↔ τ < C.tstar) ∧
        ∀ t ∈ Icc 0 loc.T0,
          ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t‖ ≤ χ * W * eL ∧
          ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t - χ • linSol (wpath G ω) t‖ ≤
            χ ^ 2 * Qc W := by
  have hwc := wpath_continuous G hc
  have hw0 := wpath_zero G h0
  obtain ⟨W1, hW1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hwc.continuousOn
  set W := max W1 0 with hWdef
  have hW0 : 0 ≤ W := le_max_right _ _
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖wpath G ω t‖ ≤ W := (hW1 t ht).trans (le_max_left _ _)
  have hT := loc.hT01
  have hwin (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : ‖wpath G ω t‖ ≤ W := hW t ⟨ht.1, by linarith [ht.2]⟩
  have hgp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : Coord) : |groundPath G ω t c| ≤ W := by
    have h1 : wpath G ω t = groundPath G ω t := by
      unfold wpath; rw [min_eq_left ht.2, max_eq_right ht.1]
    rw [← h1, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (wpath G ω t) c).trans (hW t ht)
  have he := eL_pos
  have hgap : 0 < Obar C.δ - C.a := sub_pos.mpr Obar_delta_gap
  have hr := loc.hr
  set χ0 := min (min ((loc.r / 2) / (W * eL + 1)) ((Obar C.δ - C.a) / (‖scoreL‖ * (W * eL) + 1)))
    (1 / (1000 * (W + 1))) with hχ0
  have hχ0p : 0 < χ0 := by
    have h1 : 0 < W * eL + 1 := by positivity
    have h2 : 0 < ‖scoreL‖ * (W * eL) + 1 := by positivity
    have h3 : 0 < 1000 * (W + 1) := by positivity
    exact lt_min (lt_min (div_pos (by linarith) h1) (div_pos hgap h2)) (div_pos one_pos h3)
  refine ⟨W, hW0, χ0, hχ0p, fun χ hχ hlt hgood hdrv ↦ ?_⟩
  have hlt1 : χ < (loc.r / 2) / (W * eL + 1) := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : χ < (Obar C.δ - C.a) / (‖scoreL‖ * (W * eL) + 1) :=
    hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt3 : χ < 1 / (1000 * (W + 1)) := hlt.trans_le (min_le_right _ _)
  have hsmall : χ * W * eL < loc.r / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hlt1
    nlinarith
  have hε : ‖scoreL‖ * (χ * W * eL) < Obar C.δ - C.a := by
    rw [lt_div_iff₀ (by positivity)] at hlt2
    have := norm_nonneg scoreL
    nlinarith
  have hdsmall : χ * W ≤ 1 / 1000 := by
    rw [lt_div_iff₀ (by positivity)] at hlt3
    nlinarith
  let R := (expR G hG χ hχ).supportHistory ω
  have hvar := variation G hG χ hχ ω hgood hdrv hwc hw0 hW0 hwin hsmall
  have hvar' (t : ℝ) (ht : t ∈ Icc 0 loc.T0) :
      ‖R.state t - ybar t‖ ≤ χ * W * eL ∧ ‖R.state t - ybar t - χ • linSol (wpath G ω) t‖ ≤ χ ^ 2 * Qc W := by
    obtain ⟨h1, h2⟩ := hvar t ht
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left (exp_le_eL t ht) (by positivity)), ?_⟩
    rw [← rem_eq]; exact h2
  have hclose (t : ℝ) (ht : t ∈ Icc 0 C.δ) : ‖R.state t - ybar t‖ ≤ χ * W * eL :=
    (hvar' t ⟨ht.1, ht.2.trans C.hδT⟩).1
  obtain ⟨τ, hτ, hτa, hbefore, hdist⟩ := first_crossing (x := fun t ↦ R.state t) R.state.continuous
    (actual_start χ hχ C.a (3 / 10) G hG _ ω) hε hclose
  have hev (H : ℝ≥0) (hH : τ ≤ H) := actual_first_act G hG χ hχ ω H hτ hH hτa hbefore
  have hτq : τ < 1 / 4 := by linarith [hτ.2, C.hδT, loc.hT01]
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : Coord) : |R.driver t.toNNReal c| ≤ 1 / 1000 := by
    rw [hdrv t ht.1 ht.2 c, abs_mul, abs_of_pos hχ]
    exact (mul_le_mul_of_nonneg_left (hgp t ht c) hχ.le).trans hdsmall
  have hbox := box_pathwise (E := expR G hG χ hχ)
    (box χ hχ C.a (3 / 10) (by norm_num) G hG (fun _ ↦ discontinuousSelect C.tstar)
      (fun _ ↦ discontinuousSelect_measurable C.tstar) (fun _ ↦ false) measurable_const)
    hgood (mem_univ ω) (fun s hs c ↦ by
      have h := hn s ⟨s.coe_nonneg, by exact_mod_cast hs⟩ c
      rw [Real.toNNReal_coe] at h
      exact h)
  have hhit := hit_iff_early G hG χ hχ ω hgood hτq hev (fun t ht ↦ hbox t ht) hn
  exact ⟨τ, hτ, hev, hτa, hbefore, hdist, hhit, hvar'⟩

/-- A positive projected response makes small-noise acts early. -/
theorem early_of_pos (ω : Ω) (W : ℝ) (hZ : 0 < Zres G ω) :
    ∃ χ1 : ℝ, 0 < χ1 ∧ ∀ χ (hχ : 0 < χ), χ < χ1 → ∀ τ : ℝ,
      scoreL (((expR G hG χ hχ).supportHistory ω).state τ) = C.a →
      (∀ s ∈ Ico 0 τ, scoreL (((expR G hG χ hχ).supportHistory ω).state s) < C.a) →
      (‖((expR G hG χ hχ).supportHistory ω).state C.tstar - ybar C.tstar -
        χ • linSol (wpath G ω) C.tstar‖ ≤ χ ^ 2 * Qc W) →
      τ < C.tstar := by
  have hQ := Qc_nonneg W
  refine ⟨Zres G ω / (‖scoreL‖ * Qc W + 1), div_pos hZ (by positivity), fun χ hχ hlt τ hτa hbefore hrem ↦ ?_⟩
  set x := ((expR G hG χ hχ).supportHistory ω).state C.tstar
  have hs : scoreL x - C.a = χ * Zres G ω + scoreL (x - ybar C.tstar - χ • linSol (wpath G ω) C.tstar) := by
    have h1 : scoreL (ybar C.tstar) = C.a := C.hcross
    rw [map_sub, map_sub, map_smul, smul_eq_mul, h1]; unfold Zres; ring
  have hb := (scoreL.le_opNorm (x - ybar C.tstar - χ • linSol (wpath G ω) C.tstar)).trans
    (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))
  have hlt' : χ * (‖scoreL‖ * Qc W + 1) < Zres G ω := by
    rwa [lt_div_iff₀ (by positivity)] at hlt
  have hpos : (C.a : ℝ) < scoreL x := by
    have := neg_abs_le (scoreL (x - ybar C.tstar - χ • linSol (wpath G ω) C.tstar))
    rw [← Real.norm_eq_abs] at this
    have hn := norm_nonneg scoreL
    nlinarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with h | h
  · subst h; exact (ne_of_gt hpos) hτa
  · have := hbefore C.tstar ⟨C.ht0.le, h⟩; linarith

/-- A negative projected response makes small-noise acts late. -/
theorem late_of_neg (ω : Ω) (hc : ∀ k, Continuous fun t ↦ G.brownian k t ω)
    (h0 : ∀ k, G.brownian k 0 ω = 0) (W : ℝ) (hW : 0 ≤ W) (hZ : Zres G ω < 0) :
    ∃ χ1 : ℝ, 0 < χ1 ∧ ∀ χ (hχ : 0 < χ), χ < χ1 → ∀ τ : ℝ, 0 ≤ τ →
      scoreL (((expR G hG χ hχ).supportHistory ω).state τ) = C.a →
      (∀ t ∈ Icc 0 loc.T0,
        ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t‖ ≤ χ * W * eL ∧
        ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t - χ • linSol (wpath G ω) t‖ ≤ χ ^ 2 * Qc W) →
      C.tstar < τ := by
  have hQ := Qc_nonneg W
  have hzc := (linSol_spec (wpath G ω) (wpath_continuous G hc) (wpath_zero G h0)).1
  have hcont : ContinuousAt (fun s ↦ scoreL (linSol (wpath G ω) s)) C.tstar :=
    (scoreL.continuous.comp hzc).continuousAt
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hcont (-(Zres G ω) / 2) (by linarith)
  have hnear' (s : ℝ) (hs : |s - C.tstar| < η) : scoreL (linSol (wpath G ω) s) < Zres G ω / 2 := by
    have := hnear (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    unfold Zres at hZ this ⊢
    linarith [(abs_lt.mp this).2]
  set m := ‖scoreL‖ * W * eL + 1
  have hm : 0 < m := by have := eL_pos; positivity
  set q := ‖scoreL‖ * Qc W + 1
  have hq : 0 < q := by positivity
  refine ⟨min (η / 40 / m) (-(Zres G ω) / 2 / q), lt_min (by positivity) (by
      apply div_pos _ hq; linarith), fun χ hχ hlt τ hτ0 hτa hbd ↦ ?_⟩
  have hlt1 : χ * m < η / 40 := by
    have := hlt.trans_le (min_le_left _ _); rwa [lt_div_iff₀ hm] at this
  have hlt2 : χ * q < -(Zres G ω) / 2 := by
    have := hlt.trans_le (min_le_right _ _); rwa [lt_div_iff₀ hq] at this
  have hT : C.tstar ≤ loc.T0 := (C.htδ.trans_le C.hδT).le
  have hts : C.tstar ∈ Icc 0 C.δ := ⟨C.ht0.le, C.htδ.le⟩
  -- every time up to `t*` has score strictly below the threshold
  have hbelow (s : ℝ) (hs : s ∈ Icc 0 C.tstar) :
      scoreL (((expR G hG χ hχ).supportHistory ω).state s) < C.a := by
    set x := ((expR G hG χ hχ).supportHistory ω).state s
    have hsI : s ∈ Icc 0 loc.T0 := ⟨hs.1, hs.2.trans hT⟩
    have hsδ : s ∈ Icc 0 C.δ := ⟨hs.1, hs.2.trans C.htδ.le⟩
    have hmono := C.hmono s hsδ C.tstar hts hs.2
    rw [C.hcross] at hmono
    obtain ⟨hb1, hb2⟩ := hbd s hsI
    have hO : scoreL (ybar s) = Obar s := rfl
    by_cases hfar : s ≤ C.tstar - η / 2
    · have h1 := (scoreL.le_opNorm (x - ybar s)).trans (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))
      have h2 : scoreL x = Obar s + scoreL (x - ybar s) := by rw [map_sub, hO]; ring
      have h3 := le_abs_self (scoreL (x - ybar s))
      rw [← Real.norm_eq_abs] at h3
      have : ‖scoreL‖ * (χ * W * eL) ≤ χ * m := by
        have := norm_nonneg scoreL; have := eL_pos; nlinarith
      nlinarith
    · push Not at hfar
      have hns : |s - C.tstar| < η := by
        rw [abs_lt]; constructor <;> linarith [hs.2]
      have hz := hnear' s hns
      have h1 := (scoreL.le_opNorm (x - ybar s - χ • linSol (wpath G ω) s)).trans
        (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _))
      have h2 : scoreL x = Obar s + χ * scoreL (linSol (wpath G ω) s) +
          scoreL (x - ybar s - χ • linSol (wpath G ω) s) := by
        rw [map_sub, map_sub, map_smul, smul_eq_mul, hO]; ring
      have h3 := le_abs_self (scoreL (x - ybar s - χ • linSol (wpath G ω) s))
      rw [← Real.norm_eq_abs] at h3
      have h4 : χ * scoreL (linSol (wpath G ω) s) ≤ χ * (Zres G ω / 2) :=
        mul_le_mul_of_nonneg_left hz.le hχ.le
      have h5 : ‖scoreL‖ * (χ ^ 2 * Qc W) ≤ χ * (χ * q) := by
        have := norm_nonneg scoreL; nlinarith
      have h6 : χ * (χ * q) < χ * (-(Zres G ω) / 2) := mul_lt_mul_of_pos_left hlt2 hχ
      have h7 : 0 ≤ (C.tstar - s) / 10 := div_nonneg (by linarith [hs.2]) (by norm_num)
      have h8 : χ * (Zres G ω / 2) + χ * (-(Zres G ω) / 2) = 0 := by ring
      linarith
  by_contra hle
  push Not at hle
  have := hbelow τ ⟨hτ0, hle⟩
  linarith

end
end MindFormal.A705SupportPrograms.Return
