import MindFormal.Tools.ReflectedContraction

set_option linter.style.header false

/-!
Finite-vector comparison for the persistent-paper construction. A consumer
supplies the actual moving row operator, its diagonal clearance, and the
integrable forcing after subtracting the cumulative innovation. The comparison
keeps every off-diagonal entry. No row enclosure or successful command is an
input to the comparison.
-/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
/-- The full absolute row sum bounds the operator in the maximum norm. -/
theorem row_operator_bound (A : I → I → ℝ) (z : I → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hrow : ∀ i, (∑ j, |A i j|) ≤ B) :
    ‖fun i ↦ ∑ j, A i j * z j‖ ≤ B * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg z))).mpr
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg z)

/-- A diagonally dominant incoming-row operator contracts the maximum norm
under a sufficiently short Euler step. The off-diagonal signs are unrestricted. -/
theorem row_step_contraction (A : I → I → ℝ) (z : I → ℝ) {d h : ℝ}
    (hh : 0 ≤ h) (hstep : ∀ i, h * A i i ≤ 1)
    (hdiag : ∀ i, d ≤ A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) :
    ‖fun i ↦ z i - h * ∑ j, A i j * z j‖ ≤ (1 - h * d) * ‖z‖ := by
  have hsum (i : I) : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfac : 0 ≤ 1 - h * d := by
    let i : I := Classical.choice inferInstance
    have hda : d ≤ A i i := by linarith [hdiag i, hsum i]
    nlinarith [mul_le_mul_of_nonneg_left hda hh, hstep i]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hfac (norm_nonneg z))).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hsplit : z i - h * ∑ j, A i j * z j =
      (1 - h * A i i) * z i - h * ∑ j ∈ Finset.univ.erase i, A i j * z j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have hz (j : I) : |z j| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
  have hoff : |∑ j ∈ Finset.univ.erase i, A i j * z j| ≤
      (∑ j ∈ Finset.univ.erase i, |A i j|) * ‖z‖ := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j * z j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hsplit]
  calc
    _ ≤ |(1 - h * A i i) * z i| + |h * ∑ j ∈ Finset.univ.erase i, A i j * z j| :=
      abs_sub _ _
    _ = (1 - h * A i i) * |z i| + h * |∑ j ∈ Finset.univ.erase i, A i j * z j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hstep i)), abs_of_nonneg hh]
    _ ≤ (1 - h * A i i) * ‖z‖ +
        h * ((∑ j ∈ Finset.univ.erase i, |A i j|) * ‖z‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (hz i) (sub_nonneg.mpr (hstep i)))
        (mul_le_mul_of_nonneg_left hoff hh)
    _ ≤ (1 - h * d) * ‖z‖ := by
      have hm := mul_le_mul_of_nonneg_left (hdiag i) (mul_nonneg hh (norm_nonneg z))
      nlinarith

omit [DecidableEq I] [Nonempty I] in
/-- A finite row's infinitesimal contraction controls the derivative of its
norm wherever both derivatives exist. The integrable forcing is charged once. -/
theorem row_norm_deriv_le {z : ℝ → I → ℝ} {v : I → ℝ} {t d F : ℝ}
    (hz : HasDerivAt z v t) (hn : DifferentiableAt ℝ (fun s ↦ ‖z s‖) t)
    (hstep : ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ‖z t + h • v‖ ≤ (1 - h * d) * ‖z t‖ + h * F) :
    deriv (fun s ↦ ‖z s‖) t ≤ -d * ‖z t‖ + F := by
  obtain ⟨h₀, hh₀, hstep⟩ := hstep
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlo := (hasDerivAt_iff_isLittleO.mp hz).def hε
  have hev : ∀ᶠ s in 𝓝[>] t,
      slope (fun r ↦ ‖z r‖) t s ≤ -d * ‖z t‖ + F + ε := by
    filter_upwards [nhdsWithin_le_nhds hlo,
      Ioo_mem_nhdsGT (show t < t + h₀ by linarith)] with s hs hsI
    have hh : 0 < s - t := by linarith [hsI.1]
    have hr : ‖z s - z t - (s - t) • v‖ ≤ ε * (s - t) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hh] using hs
    have he := hstep (s - t) ⟨hh, by linarith [hsI.2]⟩
    have hsum : z s = (z t + (s - t) • v) + (z s - z t - (s - t) • v) := by abel
    have hb : ‖z s‖ ≤ (1 - (s - t) * d) * ‖z t‖ + (s - t) * F + ε * (s - t) := by
      calc
        _ ≤ ‖z t + (s - t) • v‖ + ‖z s - z t - (s - t) • v‖ := by
          nth_rw 1 [hsum]
          exact norm_add_le _ _
        _ ≤ _ := add_le_add he hr
    rw [slope_def_field, div_le_iff₀ hh]
    nlinarith
  exact le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt).mono_left
    (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun s hs ↦ ne_of_gt hs))) hev

/-- Complete comparison for a time-dependent finite row. A consumer supplies
its integral equation, an integrable bounded drift, a bounded source, and the
actual diagonal clearance. The conclusion is derived for the whole vector;
no bound on the row itself is assumed. -/
theorem row_integral_comparison {H δ d F M : ℝ} (hH : 0 ≤ H)
    (z f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (hz : ∀ t ∈ Icc 0 H, z t = z 0 + ∫ s in (0 : ℝ)..t, f s)
    (hM : ∀ t ∈ Icc 0 H, ‖f t‖ ≤ M)
    (A : ℝ → I → I → ℝ) (source : ℝ → I → ℝ)
    (hrhs : ∀ t ∈ Icc 0 H, ∀ i, f t i = source t i - ∑ j, A t i j * z t j)
    (hsource : ∀ t ∈ Icc 0 H, ‖source t‖ ≤ F)
    (hupper : ∀ t ∈ Icc 0 H, ∀ i, A t i i ≤ 3)
    (hdiag : ∀ t ∈ Icc 0 H, ∀ i,
      d ≤ A t i i - ∑ j ∈ Finset.univ.erase i, |A t i j|)
    (hstart : ‖z 0‖ ≤ δ) :
    ∀ t ∈ Icc 0 H, ‖z t‖ ≤ gronwallBound δ (-d) F t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩)
  have hdiff (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ M * (t - s) := by
    have hsint := hf.mono_set (show uIcc 0 s ⊆ uIcc 0 H by
      rw [uIcc_of_le hs.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl hs.2)
    have hstint := hf.mono_set (show uIcc s t ⊆ uIcc 0 H by
      rw [uIcc_of_le hst, uIcc_of_le hH]
      exact Icc_subset_Icc hs.1 ht.2)
    rw [hz t ht, hz s hs, ← intervalIntegral.integral_add_adjacent_intervals hsint hstint]
    rw [show z 0 + ((∫ u in (0 : ℝ)..s, f u) + ∫ u in s..t, f u) -
      (z 0 + ∫ u in (0 : ℝ)..s, f u) = ∫ u in s..t, f u by abel]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (C := M) (f := f) (fun u hu ↦ by
        rw [uIoc_of_le hst] at hu
        exact hM u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hb
  have hzl : LipschitzOnWith ⟨M, hM0⟩ z (uIcc 0 H) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rw [uIcc_of_le hH] at ht hs
    change ‖z t - z s‖ ≤ M * |t - s|
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hdiff s t hs ht hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hdiff t s ht hs hts
  have hnorm : AbsolutelyContinuousOnInterval (fun t ↦ ‖z t‖) 0 H :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hzl.absolutelyContinuousOnInterval
  have hd : ∀ᵐ t, t ∈ Ioo 0 H → DifferentiableAt ℝ (fun s ↦ ‖z s‖) t →
      deriv (fun s ↦ ‖z s‖) t ≤ (-d) * ‖z t‖ + F + 0 := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t hft ht hnt
    have htI : t ∈ Icc 0 H := ⟨ht.1.le, ht.2.le⟩
    have htU : t ∈ uIcc 0 H := by rwa [uIcc_of_le hH]
    have hzd : HasDerivAt z (f t) t := by
      have hi := (hft htU 0 left_mem_uIcc).const_add (z 0)
      apply hi.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hz s hs
    have heuler : ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
        ‖z t + h • f t‖ ≤ (1 - h * d) * ‖z t‖ + h * F := by
      refine ⟨1/3, by norm_num, fun h hh ↦ ?_⟩
      have hshort (i : I) : h * A t i i ≤ 1 := by
        nlinarith [hh.2, mul_le_mul_of_nonneg_left (hupper t htI i) hh.1.le]
      have hc := row_step_contraction (A t) (z t) hh.1.le hshort (hdiag t htI)
      have heq : z t + h • f t =
          (fun i ↦ z t i - h * ∑ j, A t i j * z t j) + h • source t := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrhs t htI i]
        ring
      rw [heq]
      apply (norm_add_le _ _).trans
      apply add_le_add hc
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
      exact mul_le_mul_of_nonneg_left (hsource t htI) hh.1.le
    simpa only [add_zero] using row_norm_deriv_le hzd hnt heuler
  have hg := ae_gronwall hH hnorm (m := fun _ ↦ 0) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) hstart hd
  simpa only [intervalIntegral.integral_zero, mul_zero, add_zero] using hg

end
end MindFormal.A595Paper
