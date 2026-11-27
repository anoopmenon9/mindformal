import MindFormal.Example.Overlap.Profiles
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Quantitative neighborhoods of the learned source similarities. The
noise does not leave the zero-overlap profiles exactly orthogonal. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

private theorem gamma_square_bound : gamma^2 ≤ gamma/10000 := by
  nlinarith [mul_nonneg gamma_pos.le (sub_nonneg.mpr gamma_bounds.2.1)]

private theorem ideal_abs_bound (i : Fin 4) (h : Fin 8) : |idealProfile i h| ≤ 1 := by
  rcases ideal_profile_levels i h with he | he <;> rw [he] <;> norm_num

private theorem nearby_abs_bound (v : Fin 8 → ℝ) (i : Fin 4)
    (hv : ∀ h, |v h-idealProfile i h| ≤ gamma) (h : Fin 8) : |v h| ≤ 1+gamma := by
  have ht := abs_sub_le (v h) (idealProfile i h) 0
  simp only [sub_zero] at ht
  linarith [hv h,ideal_abs_bound i h]

theorem nearby_profile_norm (v : Fin 8 → ℝ) (i : Fin 4)
    (hv : ∀ h, |v h-idealProfile i h| ≤ gamma) : |profileNorm v-2| ≤ 5*gamma := by
  have hs : |(∑ h, v h^2)-4| ≤ 16*gamma+8*gamma^2 := by
    rw [← ideal_profile_squares i,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ h, |v h^2-idealProfile i h^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 8, gamma*(2+gamma) := by
        apply Finset.sum_le_sum
        intro h _
        rw [show v h^2-idealProfile i h^2 = (v h-idealProfile i h)*(v h+idealProfile i h) by ring,abs_mul]
        have hsum : |v h+idealProfile i h| ≤ 2+gamma :=
          (abs_add_le _ _).trans (by linarith [nearby_abs_bound v i hv h,ideal_abs_bound i h])
        exact mul_le_mul (hv h) hsum (abs_nonneg _) gamma_pos.le
      _ = _ := by norm_num; ring
  have hn : 0 ≤ profileNorm v := Real.sqrt_nonneg _
  have hsq : profileNorm v^2 = ∑ h, v h^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun h _ ↦ sq_nonneg (v h))
  have hsmall := gamma_bounds.2.1
  have hγ := gamma_pos
  have hg2 := gamma_square_bound
  apply abs_le.mpr
  constructor
  · by_contra hh
    have hlt : profileNorm v < 2-5*gamma := by linarith
    have hp : 0 < 2-5*gamma := by linarith
    have hprod := mul_pos (show 0 < 2-5*gamma-profileNorm v by linarith)
      (show 0 < 2-5*gamma+profileNorm v by linarith)
    nlinarith [(abs_le.mp hs).1]
  · by_contra hh
    have hlt : 2+5*gamma < profileNorm v := by linarith
    have hprod := mul_pos (show 0 < profileNorm v-(2+5*gamma) by linarith)
      (show 0 < profileNorm v+(2+5*gamma) by linarith)
    nlinarith [(abs_le.mp hs).2]

private theorem nearby_dot (v w : Fin 8 → ℝ) (i j : Fin 4)
    (hv : ∀ h, |v h-idealProfile i h| ≤ gamma)
    (hw : ∀ h, |w h-idealProfile j h| ≤ gamma) :
    |(∑ h, v h*w h)-(∑ h, idealProfile i h*idealProfile j h)| ≤ 17*gamma := by
  have hs : |(∑ h, v h*w h)-(∑ h, idealProfile i h*idealProfile j h)| ≤
      16*gamma+8*gamma^2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ h, |v h*w h-idealProfile i h*idealProfile j h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 8, (gamma*(1+gamma)+gamma) := by
        apply Finset.sum_le_sum
        intro h _
        rw [show v h*w h-idealProfile i h*idealProfile j h =
          (v h-idealProfile i h)*w h+idealProfile i h*(w h-idealProfile j h) by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        exact add_le_add
          (mul_le_mul (hv h) (nearby_abs_bound w j hw h) (abs_nonneg _) gamma_pos.le)
          (by simpa only [one_mul] using mul_le_mul (ideal_abs_bound i h) (hw h) (abs_nonneg _) zero_le_one)
      _ = _ := by norm_num; ring
  exact hs.trans (by nlinarith [gamma_square_bound,gamma_pos])

theorem nearby_profile_cosine (v w : Fin 8 → ℝ) (k : Fin 3)
    (hv : ∀ h, |v h-idealProfile 0 h| ≤ gamma)
    (hw : ∀ h, |w h-idealProfile (concurrent k) h| ≤ gamma) :
    |profileCosine v w-(k.val : ℝ)/2| < 12*gamma := by
  have hvn := abs_le.mp (nearby_profile_norm v 0 hv)
  have hwn := abs_le.mp (nearby_profile_norm w (concurrent k) hw)
  have hγ := gamma_pos
  have hsmall := gamma_bounds.2.1
  have hg2 := gamma_square_bound
  have hn0 : 0 ≤ profileNorm v := Real.sqrt_nonneg _
  have hn1 : 0 ≤ profileNorm w := Real.sqrt_nonneg _
  let D := profileNorm v*profileNorm w
  have hD : 7/2 < D := by
    have hp : 0 ≤ 2-5*gamma := by linarith
    have hb : (2-5*gamma)^2 ≤ D := by
      calc
        _ = (2-5*gamma)*(2-5*gamma) := by ring
        _ ≤ profileNorm v*profileNorm w := mul_le_mul
          (by linarith : 2-5*gamma ≤ profileNorm v)
          (by linarith : 2-5*gamma ≤ profileNorm w) hp hn0
    nlinarith
  have hDp : 0 < D := by linarith
  have hDen : |D-4| ≤ 21*gamma := by
    have hvabs := nearby_profile_norm v 0 hv
    have hwabs := nearby_profile_norm w (concurrent k) hw
    have hb : |D-4| ≤ 20*gamma+25*gamma^2 := by
      rw [show D-4 = (profileNorm v-2)*profileNorm w+2*(profileNorm w-2) by dsimp [D]; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hn1]
      norm_num
      have hh := mul_le_mul hvabs (show profileNorm w ≤ 2+5*gamma by linarith) hn1 (by positivity)
      linarith
    exact hb.trans (by nlinarith)
  have hd := nearby_dot v w 0 (concurrent k) hv hw
  rw [ideal_profile_overlap] at hd
  have hk0 : 0 ≤ (k.val : ℝ)/2 := by positivity
  have hk1 : (k.val : ℝ)/2 ≤ 1 := by
    have hh : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  have hnum : |((∑ h, v h*w h)-2*(k.val : ℝ))-((k.val : ℝ)/2)*(D-4)| ≤ 38*gamma := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hk0]
    have hh := mul_le_mul hk1 hDen (abs_nonneg _) zero_le_one
    linarith
  have he : profileCosine v w-(k.val : ℝ)/2 =
      (((∑ h, v h*w h)-2*(k.val : ℝ))-((k.val : ℝ)/2)*(D-4))/D := by
    unfold profileCosine
    change (∑ h, v h*w h)/D-(k.val : ℝ)/2 = _
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hDp]
  apply (div_lt_iff₀ hDp).mpr
  have hh := mul_lt_mul_of_pos_left hD (show 0 < 12*gamma by positivity)
  nlinarith

theorem taught_cosine_error (X : PhysicalGlobalData 18 1 Unit Unit) (ht : Taught mainBank X)
    (k : Fin 3) :
    |profileCosine (outgoing (mindRelation (X.state (trainEnd mainBank))) 0)
      (outgoing (mindRelation (X.state (trainEnd mainBank))) (concurrent k))-(k.val : ℝ)/2| < 12*gamma :=
  nearby_profile_cosine _ _ k (fun h ↦ (taught_profile_error X ht 0 h).le)
    (fun h ↦ (taught_profile_error X ht (concurrent k) h).le)

end
end MindFormal.OverlapSource
