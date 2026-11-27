import MindFormal.Example.AstraCarried.CalendarBank
import MindFormal.Tools.AstraCarried.IntegralStability

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N : ℕ}

def l1Difference (x a : Fin N → ℝ) : ℝ := ∑ i, |x i - a i|

theorem l1Difference_nonneg (x a : Fin N → ℝ) : 0 ≤ l1Difference x a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem coordinate_le_l1Difference (x a : Fin N → ℝ) (i : Fin N) :
    |x i - a i| ≤ l1Difference x a :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - a j)) (Finset.mem_univ i)

def calendarDefect (P : Parameters) (X K dx dr : ℝ) : ℝ :=
  (P.m : ℝ) * ((1 / 10) * (X * K * dx + N * K * X * dr) +
    (9 / 10) * (X * dx + X * dr + K * dx))

/-- The complete two-writer defect against a step coholding display.
All prediction terms and all signed entries participate in the bill. -/
theorem calendar_step_defect (P : Parameters) (x r a : ℝ → Fin N → ℝ)
    {t X K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hr : ∀ i, |r t i| ≤ X) (ha : ∀ i, |a t i| ≤ X)
    (W : RelationBank N) (hW : ‖W‖ ≤ K) :
    ‖calendarRelation P x r (fun _ ↦ 0) t W -
      calendarRelation P a a (fun _ ↦ 0) t W‖ ≤
      calendarDefect (N := N) P X K (l1Difference (x t) (a t))
        (l1Difference (r t) (a t)) := by
  let dx := l1Difference (x t) (a t)
  let dr := l1Difference (r t) (a t)
  have hdx : 0 ≤ dx := l1Difference_nonneg _ _
  have hdr : 0 ≤ dr := l1Difference_nonneg _ _
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hw (i j : Fin N) : |W (i, j)| ≤ K := (norm_le_pi_norm W (i, j)).trans hW
  have hpred (i : Fin N) : |∑ l, W (i, l) * a t l| ≤ N * K * X := by
    calc
      _ ≤ ∑ l, |W (i, l) * a t l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, K * X := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw i l) (ha l) (abs_nonneg _) hK
      _ = _ := by simp; ring
  have hdiff (i : Fin N) :
      |(∑ l, W (i, l) * x t l) - ∑ l, W (i, l) * a t l| ≤ K * dx := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ l, |W (i, l) * x t l - W (i, l) * a t l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, K * |x t l - a t l| := Finset.sum_le_sum fun l _ ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw i l) (abs_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  apply (pi_norm_le_iff_of_nonneg (by unfold calendarDefect; positivity)).mpr
  intro ij
  have hxi : |x t ij.1 - a t ij.1| ≤ dx := coordinate_le_l1Difference _ _ _
  have hrj : |r t ij.2 - a t ij.2| ≤ dr := coordinate_le_l1Difference _ _ _
  have hp : |r t ij.2 * ((∑ l, W (ij.1, l) * x t l) - ∑ l, W (ij.1, l) * a t l) +
        (r t ij.2 - a t ij.2) * (∑ l, W (ij.1, l) * a t l)| ≤
      X * (K * dx) + dr * (N * K * X) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hr _) (hdiff _) (abs_nonneg _) hX)
      (mul_le_mul hrj (hpred _) (abs_nonneg _) hdr)
  have hb : |r t ij.2 * (x t ij.1 - a t ij.1) + a t ij.1 * (r t ij.2 - a t ij.2) -
        (x t ij.1 - a t ij.1) * W ij| ≤ X * dx + X * dr + K * dx := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul, abs_mul, abs_mul]
    have h₁ := mul_le_mul (hr ij.2) hxi (abs_nonneg _) hX
    have h₂ := mul_le_mul (ha ij.1) hrj (abs_nonneg _) hX
    have h₃ := mul_le_mul hxi (hw ij.1 ij.2) (abs_nonneg _) hdx
    nlinarith
  change |calendarRelation P x r (fun _ ↦ 0) t W ij -
    calendarRelation P a a (fun _ ↦ 0) t W ij| ≤ _
  have heq : calendarRelation P x r (fun _ ↦ 0) t W ij -
      calendarRelation P a a (fun _ ↦ 0) t W ij = (P.m : ℝ) *
      (-(1 / 10) * (r t ij.2 * ((∑ l, W (ij.1, l) * x t l) -
        ∑ l, W (ij.1, l) * a t l) +
        (r t ij.2 - a t ij.2) * (∑ l, W (ij.1, l) * a t l)) +
      (9 / 10) * (r t ij.2 * (x t ij.1 - a t ij.1) +
        a t ij.1 * (r t ij.2 - a t ij.2) - (x t ij.1 - a t ij.1) * W ij)) := by
    simp only [calendarRelation, Pi.zero_apply]
    ring
  rw [heq, abs_mul, abs_of_nonneg hm]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans
  rw [abs_mul, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10),
    abs_of_neg (by norm_num : -(1 / 10 : ℝ) < 0), neg_neg]
  calc
    _ ≤ (P.m : ℝ) * ((1 / 10) * (X * (K * dx) + dr * (N * K * X)) +
        (9 / 10) * (X * dx + X * dr + K * dx)) := by gcongr
    _ = _ := by unfold calendarDefect; dsimp only [dx, dr]; ring

/-- The full signed bank follows the complete block calculation with
the integrated activity/trace defect charged over the whole calendar.
The reference bank solves full II; its endpoint is not an assumption. -/
theorem calendar_bank_comparison (P : Parameters) {H X K D : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) (x r a : ℝ → Fin N → ℝ)
    (W Z : ℝ → RelationBank N) (hW : Continuous W) (hZ : Continuous Z)
    (hxB : ∀ t ∈ Icc 0 H, ∀ i, |x t i| ≤ X)
    (hrB : ∀ t ∈ Icc 0 H, ∀ i, |r t i| ≤ X)
    (haB : ∀ t ∈ Icc 0 H, ∀ i, |a t i| ≤ X)
    (hZB : ∀ t ∈ Icc 0 H, ‖Z t‖ ≤ K)
    (hWI : IntervalIntegrable (fun t ↦ calendarRelation P x r (fun _ ↦ 0) t (W t))
      volume 0 H)
    (hZI : IntervalIntegrable (fun t ↦ calendarRelation P a a (fun _ ↦ 0) t (Z t))
      volume 0 H)
    (hDI : IntervalIntegrable
      (fun t ↦ calendarDefect (N := N) P X K (l1Difference (x t) (a t))
        (l1Difference (r t) (a t))) volume 0 H)
    (hWeq : ∀ t ∈ Icc 0 H, W t = W 0 + ∫ s in (0 : ℝ)..t,
      calendarRelation P x r (fun _ ↦ 0) s (W s))
    (hZeq : ∀ t ∈ Icc 0 H, Z t = Z 0 + ∫ s in (0 : ℝ)..t,
      calendarRelation P a a (fun _ ↦ 0) s (Z s))
    (hD : ∀ t ∈ Icc 0 H, (∫ s in (0 : ℝ)..t,
      calendarDefect (N := N) P X K (l1Difference (x s) (a s))
        (l1Difference (r s) (a s))) ≤ D) :
    ∀ t ∈ Icc 0 H, ‖W t - Z t‖ ≤
      (‖W 0 - Z 0‖ + D) * Real.exp (calendarRelationL N P X X * t) := by
  apply integral_stability (calendarRelationL_nonneg N P hX hX)
    W Z _ _ _ hW hZ hWI hZI hDI hWeq hZeq _ hD
  intro t ht
  have hL := (calendarRelation_lipschitz P x r (fun _ ↦ 0) hX hX
    (hxB t ht) (hrB t ht)).dist_le_mul (W t) (Z t)
  rw [dist_eq_norm, dist_eq_norm] at hL
  have htri := dist_triangle (calendarRelation P x r (fun _ ↦ 0) t (W t))
    (calendarRelation P x r (fun _ ↦ 0) t (Z t))
    (calendarRelation P a a (fun _ ↦ 0) t (Z t))
  simp only [dist_eq_norm] at htri
  exact htri.trans (add_le_add hL
    (calendar_step_defect P x r a hX hK (hrB t ht) (haB t ht) (Z t) (hZB t ht)))

end
end MindFormal.AstraCarried
