import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
import Mathlib.Tactic
set_option linter.style.header false

/-! Deterministic block integration by parts for ST11. The innovation
path is only continuous. Damping and forcing need only be integrable on
the block, including at endogenous switches. All integrals below are
ordinary path integrals. Adapted stochastic identification is separate. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

def forwardFactor (d : ℝ → ℝ) (t : ℝ) := Real.exp (∫ s in (0 : ℝ)..t, d s)

theorem forwardFactor_ac (T : ℝ≥0) (d : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T) :
    AbsolutelyContinuousOnInterval (forwardFactor d) 0 T :=
  OwnNoiseToolkit.integratedLossFactor_ac T d hd

theorem forwardFactor_ae_deriv (T : ℝ≥0) (d : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T) :
    ∀ᵐ s, s ∈ uIcc (0 : ℝ) T →
      HasDerivAt (forwardFactor d) (d s * forwardFactor d s) s :=
  OwnNoiseToolkit.integratedLossFactor_ae_deriv T d hd

theorem forwardFactor_integral (T : ℝ≥0) (d : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T) :
    (∫ s in (0 : ℝ)..(T : ℝ), d s * forwardFactor d s) = forwardFactor d T - 1 := by
  have he := forwardFactor_ae_deriv T d hd
  have hf : forwardFactor d 0 = 1 := by simp [forwardFactor]
  calc
    _ = ∫ s in (0 : ℝ)..(T : ℝ), deriv (forwardFactor d) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [he] with s hs hst
      exact (hs (uIoc_subset_uIcc hst)).deriv.symm
    _ = _ := by rw [(forwardFactor_ac T d hd).integral_deriv_eq_sub, hf]

/-- Adaptation is unnecessary for this path identity. In particular the
future damping factor is never presented as an Itô integrand. The equation
uses the original continuous innovation, centered at the block's left end. -/
theorem block_variation (T : ℝ≥0) (d b Z N : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T)
    (hb : IntervalIntegrable b volume 0 T) (hZ : Continuous Z) (hN : Continuous N)
    (heq : ∀ t ∈ Icc (0 : ℝ) T,
      Z t = Z 0 + (∫ s in (0 : ℝ)..t, b s - d s * Z s) + (N t - N 0)) :
    forwardFactor d T * Z T = Z 0 +
      (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * b s) +
      forwardFactor d T * (N T - N 0) -
      ∫ s in (0 : ℝ)..(T : ℝ),
        forwardFactor d s * d s * (N s - N 0) := by
  let β := fun s ↦ b s - d s * Z s
  have hβ : IntervalIntegrable β volume 0 T := hb.sub (hd.mul_continuousOn hZ.continuousOn)
  let F := fun t ↦ Z 0 + ∫ s in (0 : ℝ)..t, β s
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    ((LipschitzWith.const (Z 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hβ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hFder : ∀ᵐ s, s ∈ uIcc (0 : ℝ) T → HasDerivAt F (β s) s := by
    filter_upwards [hβ.ae_hasDerivAt_integral] with s hs hst
    exact (hs hst 0 (by simp)).const_add _
  have hD := forwardFactor_ac T d hd
  have hDder := forwardFactor_ae_deriv T d hd
  have hp := hD.integral_deriv_mul_eq_sub hF
  have hprod : (∫ s in (0 : ℝ)..(T : ℝ),
      deriv (forwardFactor d) s * F s + forwardFactor d s * deriv F s) =
      ∫ s in (0 : ℝ)..(T : ℝ),
        forwardFactor d s * b s - forwardFactor d s * d s * (N s - N 0) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hDder, hFder] with s hsD hsF hst
    have hs : s ∈ Icc (0 : ℝ) T := uIcc_of_le T.coe_nonneg ▸ uIoc_subset_uIcc hst
    rw [(hsD (uIoc_subset_uIcc hst)).deriv, (hsF (uIoc_subset_uIcc hst)).deriv]
    have he := heq s hs
    change Z s = F s + (N s - N 0) at he
    dsimp only [β]
    rw [he]
    ring
  have hDb : IntervalIntegrable (fun s ↦ forwardFactor d s * b s) volume 0 T :=
    hb.continuousOn_mul hD.continuousOn
  have hDN : IntervalIntegrable
      (fun s ↦ forwardFactor d s * d s * (N s - N 0)) volume 0 T := by
    simpa only [Pi.sub_apply, mul_comm (forwardFactor d _)] using
      (hd.mul_continuousOn hD.continuousOn).mul_continuousOn
        (hN.sub continuous_const).continuousOn
  rw [hprod, intervalIntegral.integral_sub hDb hDN] at hp
  have hF0 : F 0 = Z 0 := by simp [F]
  have hD0 : forwardFactor d 0 = 1 := by simp [forwardFactor]
  have hFT := heq T ⟨T.coe_nonneg, le_rfl⟩
  change Z T = F T + (N T - N 0) at hFT
  rw [hF0, hD0, one_mul] at hp
  rw [hFT, mul_add]
  linarith

theorem forwardFactor_order (T : ℝ≥0) (d : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T)
    (hd0 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ d s) :
    ∀ t ∈ Icc (0 : ℝ) T, 1 ≤ forwardFactor d t ∧ forwardFactor d t ≤ forwardFactor d T := by
  intro t ht
  have hit : IntervalIntegrable d volume 0 t := hd.mono_set (by
    rw [uIcc_of_le T.coe_nonneg, uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2)
  have hn : 0 ≤ ∫ s in (0 : ℝ)..t, d s :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs ↦ hd0 s
    ⟨hs.1, hs.2.trans ht.2⟩)
  have hm : (∫ s in (0 : ℝ)..t, d s) ≤ ∫ s in (0 : ℝ)..(T : ℝ), d s := by
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hd0 s ⟨hs.1.le, hs.2⟩) hd
  exact ⟨Real.one_le_exp_iff.mpr hn, Real.exp_le_exp.mpr hm⟩

/-- The forcing and raw-innovation estimate on one block. All constants
are deterministic bounds on that block. Future randomness never enters
the integration operator. A later conditional argument supplies the
contraction of the first term, without coefficient/noise independence. -/
theorem block_bound (T : ℝ≥0) (d b Z N : ℝ → ℝ)
    (hd : IntervalIntegrable d volume 0 T)
    (hb : IntervalIntegrable b volume 0 T) (hZ : Continuous Z) (hN : Continuous N)
    (heq : ∀ t ∈ Icc (0 : ℝ) T,
      Z t = Z 0 + (∫ s in (0 : ℝ)..t, b s - d s * Z s) + (N t - N 0))
    {b0 b1 K : ℝ} (hb0 : 0 ≤ b0) (hK : 0 ≤ K)
    (hd0 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ d s)
    (hbsize : ∀ s ∈ Icc (0 : ℝ) T, |b s| ≤ b0 + b1 * d s)
    (hNsize : ∀ s ∈ Icc (0 : ℝ) T, |N s - N 0| ≤ K) :
    |Z T| ≤ |Z 0| / forwardFactor d T + b0 * T +
      b1 * (1 - 1 / forwardFactor d T) + 2 * K := by
  have hD := forwardFactor_ac T d hd
  have hDd : IntervalIntegrable (fun s ↦ forwardFactor d s * d s) volume 0 T :=
    hd.continuousOn_mul hD.continuousOn
  have hbI : IntervalIntegrable (fun s ↦ forwardFactor d s * b s) volume 0 T :=
    hb.continuousOn_mul hD.continuousOn
  have hNcent : Continuous (fun s ↦ N s - N 0) := hN.sub continuous_const
  have hNI : IntervalIntegrable
      (fun s ↦ forwardFactor d s * d s * (N s - N 0)) volume 0 T :=
    hDd.mul_continuousOn hNcent.continuousOn
  have hsplit : (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * b s) -
      (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * d s * (N s - N 0)) =
      ∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s *
        (b s - d s * (N s - N 0)) := by
    rw [← intervalIntegral.integral_sub hbI hNI]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hmajor : IntervalIntegrable
      (fun s ↦ b0 * forwardFactor d T + (b1 + K) * (forwardFactor d s * d s))
      volume 0 T := intervalIntegrable_const.add (hDd.const_mul _)
  have hforce : |∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s *
      (b s - d s * (N s - N 0))| ≤
      b0 * forwardFactor d T * T + (b1 + K) * (forwardFactor d T - 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le T.coe_nonneg
      (f := fun s ↦ forwardFactor d s * (b s - d s * (N s - N 0)))
      (g := fun s ↦ b0 * forwardFactor d T +
        (b1 + K) * (forwardFactor d s * d s))
      (Eventually.of_forall fun s hs ↦ ?_) hmajor
    · rw [intervalIntegral.integral_add intervalIntegrable_const (hDd.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h
      have hi : (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * d s) =
          forwardFactor d T - 1 := by
        simpa only [mul_comm] using forwardFactor_integral T d hd
      rw [hi] at h
      simpa only [Real.norm_eq_abs, sub_zero, smul_eq_mul, mul_comm (T : ℝ)] using h
    · have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      have hDs : 0 ≤ forwardFactor d s := (Real.exp_pos _).le
      have hDt := (forwardFactor_order T d hd hd0 s hs').2
      have hbs := hbsize s hs'
      have hNs := hNsize s hs'
      have hds := hd0 s hs'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hDs]
      have ha := abs_sub (b s) (d s * (N s - N 0))
      rw [abs_mul, abs_of_nonneg hds] at ha
      have hc : |b s - d s * (N s - N 0)| ≤ b0 + (b1 + K) * d s := by
        nlinarith [mul_le_mul_of_nonneg_left hNs hds]
      calc
        _ ≤ forwardFactor d s * (b0 + (b1 + K) * d s) :=
          mul_le_mul_of_nonneg_left hc hDs
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hDt hb0]
  have he := block_variation T d b Z N hd hb hZ hN heq
  rw [show Z 0 + (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * b s) +
      forwardFactor d T * (N T - N 0) -
        (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * d s * (N s - N 0)) =
      Z 0 + ((∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * b s) -
        (∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * d s * (N s - N 0))) +
          forwardFactor d T * (N T - N 0) by ring, hsplit] at he
  have htri := (abs_add_le
      (Z 0 + ∫ s in (0 : ℝ)..(T : ℝ), forwardFactor d s * (b s - d s * (N s - N 0)))
      (forwardFactor d T * (N T - N 0))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hDpos : 0 < forwardFactor d T := Real.exp_pos _
  rw [← he, abs_mul, abs_of_pos hDpos, abs_mul,
    abs_of_pos hDpos] at htri
  have hterm := mul_le_mul_of_nonneg_left (hNsize T ⟨T.coe_nonneg, le_rfl⟩)
    (Real.exp_pos (∫ s in (0 : ℝ)..(T : ℝ), d s)).le
  change forwardFactor d T * |N T - N 0| ≤ forwardFactor d T * K at hterm
  apply (mul_le_mul_iff_left₀ hDpos).mp
  have hrewrite :
      (|Z 0| / forwardFactor d T + b0 * T +
        b1 * (1 - 1 / forwardFactor d T) + 2 * K) * forwardFactor d T =
      |Z 0| + (b0 * T + 2 * K) * forwardFactor d T +
        b1 * (forwardFactor d T - 1) := by
    field_simp
    ring
  rw [hrewrite]
  nlinarith

end
end MindFormal.A617Settling
