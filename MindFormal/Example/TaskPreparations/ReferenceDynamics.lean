import MindFormal.Example.TaskPreparations.References
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Full-reference equations and positive-branch checks. Background and
primary rows remain in the pool; the printed curves solve those equations. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

def checkingTarget (strength χ t : ℝ) : Fin 8 → ℝ :=
  ![1/10,χ,strength*χ*H t,22/100-strength*χ*J t,
    6/100+strength*χ*J t,46/100-χ-strength*χ*H t,0,0]

def checkingRaw (strength χ t : ℝ) : Fin 8 → ℝ :=
  ![11,100*χ+1,1+100*strength*χ*H t,23-100*strength*χ*J t,
    7+100*strength*χ*J t,47-100*χ-100*strength*χ*H t,0,0]

theorem checking_raw (strength : ℚ) (χ t : ℝ) (i : Fin 8) :
    checkingCoreInput χ i + ∑ j, (checkingLinks strength i j : ℝ)*checkingRef strength χ t j =
      checkingRaw strength χ t i := by
  fin_cases i <;>
    norm_num [checkingCoreInput,checkingLinks,checkingRef,checkingRaw,Fin.sum_univ_succ] <;> ring

theorem checking_deriv (strength χ t : ℝ) (i : Fin 8) :
    HasDerivAt (fun s ↦ checkingRef strength χ s i)
      (checkingTarget strength χ t i-checkingRef strength χ t i) t := by
  fin_cases i
  · simpa [checkingRef,checkingTarget] using hasDerivAt_const t (1/10:ℝ)
  · convert (H_deriv t).const_mul χ using 1 <;>
      simp [checkingRef,checkingTarget,H] ; ring
  · convert (J_deriv t).const_mul (strength*χ) using 1 <;>
      simp [checkingRef,checkingTarget,H,J] ; ring
  · convert ((H_deriv t).const_mul (22/100)).sub ((K_deriv t).const_mul (strength*χ)) using 1 <;>
      simp only [checkingRef, checkingTarget, one_div, H, J, K,
        Fin.reduceFinMk, Matrix.cons_val] <;>
        (try funext s) <;> (try simp only [Pi.sub_apply]) ; ring
  · convert ((H_deriv t).const_mul (6/100)).add ((K_deriv t).const_mul (strength*χ)) using 1 <;>
      simp only [checkingRef, checkingTarget, one_div, H, J, K,
        Fin.reduceFinMk, Matrix.cons_val] <;>
        (try funext s) <;> (try simp only [Pi.add_apply]) ; ring
  · convert ((((hasDerivAt_id t).neg.exp).const_mul (1/5)).add
      ((H_deriv t).const_mul (46/100-χ))).sub ((J_deriv t).const_mul (strength*χ)) using 1 <;>
      simp only [checkingRef, checkingTarget, one_div, H, J, Fin.reduceFinMk,
        Matrix.cons_val, Pi.neg_apply, id_eq, mul_neg, mul_one] <;>
        (try funext s) <;> (try simp only [Pi.sub_apply, Pi.add_apply]) ; ring
  · simpa [checkingRef,checkingTarget] using hasDerivAt_const t (0:ℝ)
  · simpa [checkingRef,checkingTarget] using hasDerivAt_const t (0:ℝ)

theorem checking_target_nonnegative {strength χ t : ℝ}
    (hs : 0 ≤ strength) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hγ : strength * χ ≤ 22 / 100) (hbudget : χ + strength * χ ≤ 46 / 100) :
    0 ≤ checkingTarget strength χ t := by
  have h := HKJ_bounds ht
  have hH := H_nonneg ht
  have hJ := J_nonneg ht
  have hg := mul_nonneg hs hχ
  have hh : strength*χ*H t ≤ strength*χ := by
    nlinarith [mul_le_mul_of_nonneg_left h.2.2.2 hg]
  have hj : strength*χ*J t ≤ strength*χ := by
    nlinarith [mul_le_mul_of_nonneg_left (h.2.2.1.trans h.2.2.2) hg]
  intro i
  fin_cases i <;> norm_num [checkingTarget] <;>
    nlinarith [mul_nonneg hg hH,mul_nonneg hg hJ]

theorem checking_raw_nonnegative {strength χ t : ℝ}
    (hs : 0 ≤ strength) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hγ : strength * χ ≤ 22 / 100) (hbudget : χ + strength * χ ≤ 46 / 100) :
    (∀ i, 0 ≤ checkingRaw strength χ t i) ∧
    (∀ i : Fin 8, i.val < 6 → 1 ≤ checkingRaw strength χ t i) := by
  have hn := checking_target_nonnegative hs hχ ht hγ hbudget
  have he (i : Fin 8) (hi : i.val < 6) :
      checkingRaw strength χ t i = 100*checkingTarget strength χ t i+1 := by
    fin_cases i <;> simp_all [checkingRaw,checkingTarget] <;> ring
  have hc (i : Fin 8) (hi : i.val < 6) : 1 ≤ checkingRaw strength χ t i := by
    rw [he i hi]
    have hni : 0 ≤ checkingTarget strength χ t i := hn i
    linarith
  refine ⟨?_,hc⟩
  intro i
  by_cases hi : i.val < 6
  · linarith [hc i hi]
  · fin_cases i <;> simp_all [checkingRaw]

theorem checking_native_reference_target (strength : ℚ) (χ t : ℝ)
    (hs : 0 ≤ (strength : ℝ)) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hγ : (strength : ℝ) * χ ≤ 22 / 100) (hbudget : χ + (strength : ℝ) * χ ≤ 46 / 100) (i : Fin 8) :
    normalizedTarget 10 (1/100)
      (fun j ↦ max (checkingCoreInput χ j +
        ∑ k, (checkingLinks strength j k:ℝ)*checkingRef strength χ t k) 0) i =
      checkingTarget strength χ t i := by
  have hn := checking_raw_nonnegative hs hχ ht hγ hbudget
  have htarg := checking_target_nonnegative hs hχ ht hγ hbudget
  have hp : pool 10 (fun j ↦ max (checkingCoreInput χ j +
      ∑ k, (checkingLinks strength j k:ℝ)*checkingRef strength χ t k) 0) = 100 :=
    balanced_pool (checkingCoreInput χ) (fun j k ↦ (checkingLinks strength j k:ℝ))
      (checking_input_sum χ) (checking_columns strength) (checkingRef strength χ t)
      (fun j ↦ by rw [checking_raw]; exact hn.1 j)
  unfold normalizedTarget
  rw [hp]
  dsimp only
  rw [checking_raw, max_eq_left (hn.1 i)]
  by_cases hi : i.val < 6
  · have he : checkingRaw strength χ t i/100-1/100 = checkingTarget strength χ t i := by
      fin_cases i <;> simp_all [checkingRaw,checkingTarget] <;> ring
    rw [he]
    exact max_eq_left (show 0 ≤ checkingTarget strength χ t i from htarg i)
  · fin_cases i <;> simp_all [checkingRaw,checkingTarget]

theorem checking_reference_branch (strength : ℚ) {χ t : ℝ}
    (hs : 0 ≤ (strength : ℝ)) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hγ : (strength : ℝ) * χ ≤ 22 / 100)
    (hbudget : χ + (strength : ℝ) * χ ≤ 46 / 100) (i : Fin 8) :
    (checkingCoreInput χ i = 0 ∧ ∀ j, (checkingLinks strength i j : ℝ) = 0) ∨
      1 ≤ checkingCoreInput χ i +
        ∑ j, (checkingLinks strength i j : ℝ) * checkingRef strength χ t j := by
  by_cases hi : i.val < 6
  · right
    rw [checking_raw]
    exact (checking_raw_nonnegative hs hχ ht hγ hbudget).2 i hi
  · left
    fin_cases i <;> simp_all [checkingCoreInput, checkingLinks]

theorem checking_reference_target (strength : ℚ) {χ t : ℝ}
    (hs : 0 ≤ (strength : ℝ)) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hγ : (strength : ℝ) * χ ≤ 22 / 100)
    (hbudget : χ + (strength : ℝ) * χ ≤ 46 / 100) (i : Fin 8) :
    referenceTarget (checkingCoreInput χ) (fun i j ↦ (checkingLinks strength i j : ℝ))
      (checkingRef strength χ t) i = checkingTarget strength χ t i := by
  unfold referenceTarget
  rw [checking_raw]
  have hn : 0 ≤ checkingTarget strength χ t i := checking_target_nonnegative hs hχ ht hγ hbudget i
  by_cases hi : i.val < 6
  · have he : checkingRaw strength χ t i / 100 - 1 / 100 = checkingTarget strength χ t i := by
      fin_cases i <;> simp_all [checkingRaw, checkingTarget] <;> ring
    rw [he, max_eq_left hn]
  · fin_cases i <;> simp_all [checkingRaw, checkingTarget]

theorem checking_reference_continuous (strength χ : ℝ) :
    Continuous (checkingRef strength χ) ∧ Continuous (checkingTarget strength χ) := by
  unfold checkingRef checkingTarget H J K
  constructor <;> fun_prop

theorem checking_reference_start (strength χ : ℝ) (i : Fin 8) :
    checkingRef strength χ 0 i = (checkingStart i : ℝ) := by
  fin_cases i <;> norm_num [checkingRef, checkingStart, H, J, K]

end
end MindFormal.TaskPreparations
