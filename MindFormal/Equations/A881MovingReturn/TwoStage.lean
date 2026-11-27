import MindFormal.Equations.A881MovingReturn.RestPoint
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set A881AcquiredRoutes
open scoped BigOperators
variable {N : ℕ}

def cueShare (v : Fin N → ℝ) (i : Fin N) : ℝ := v i / (1 + ∑ j, v j)
def twoStageShare (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (h : Fin N) : ℝ :=
  max ((∑ j, G h j * v j) / (p.σ * (1 + ∑ j, v j) ^ 2) - p.g) 0
def etaTwo (p : ActivityParameters) (G : Fin N → Fin N → ℝ) : ℝ :=
  bankL p G ^ 2 / (1 - bankL p G) + rowSumNorm G * p.g / p.σ +
    N * rowSumNorm G ^ 2 / p.σ ^ 2

theorem row_mul_bound (G : Fin N → Fin N → ℝ) (x : Fin N → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hx : ∀ j, |x j| ≤ D) (i : Fin N) :
    |∑ j, G i j * x j| ≤ rowSumNorm G * D := by
  calc
    _ ≤ ∑ j, |G i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |G i j| * D := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ j, |G i j|) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_sum_le G i) hD

theorem cueShare_bounds (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Fin N) :
    0 ≤ cueShare v i ∧ cueShare v i ≤ 1 := by
  have hV : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => hv j
  have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
  exact ⟨div_nonneg (hv i) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem first_stage (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Fin N) :
    queryTarget p.σ p.g G (fun j => p.σ * v j) 0 i = max (cueShare v i - p.g) 0 := by
  have he : (fun j => max (p.σ * v j + ∑ k, G j k * (0 : Fin N → ℝ) k) 0) =
      fun j => p.σ * v j := by
    funext j
    simp [max_eq_left (mul_nonneg p.σ_pos.le (hv j))]
  unfold queryTarget
  rw [he]
  unfold normalizedTarget pool cueShare
  rw [← Finset.mul_sum]
  congr 2
  field_simp [p.σ_pos.ne']

theorem first_stage_bounds (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Fin N) :
    |queryTarget p.σ p.g G (fun j => p.σ * v j) 0 i| ≤ 1 ∧
    |queryTarget p.σ p.g G (fun j => p.σ * v j) 0 i - cueShare v i| ≤ p.g := by
  rw [first_stage p G v hv i]
  obtain ⟨hc0, hc1⟩ := cueShare_bounds v hv i
  by_cases h : p.g ≤ cueShare v i
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · linarith [p.g_pos]
    · have he : cueShare v i - p.g - cueShare v i = -p.g := by ring
      rw [he, abs_neg, abs_of_pos p.g_pos]
  · rw [max_eq_right (by linarith), abs_zero, zero_sub, abs_neg, abs_of_nonneg hc0]
    exact ⟨by norm_num, (not_le.mp h).le⟩

theorem max_input_normalized {r P g : ℝ} (hP : 0 < P) (hg : 0 ≤ g) :
    max (max r 0 / P - g) 0 = max (r / P - g) 0 := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · rw [max_eq_right (not_le.mp hr).le, zero_div, zero_sub,
      max_eq_right (neg_nonpos.mpr hg), max_eq_right]
    exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (not_le.mp hr).le hP.le).trans hg)

theorem second_stage_error (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (h : Fin N) (hh : v h = 0) :
    |queryTarget p.σ p.g G (fun j => p.σ * v j)
        (queryTarget p.σ p.g G (fun j => p.σ * v j) 0) h - twoStageShare p G v h| ≤
      rowSumNorm G * p.g / p.σ + N * rowSumNorm G ^ 2 / p.σ ^ 2 := by
  let M := rowSumNorm G
  let A := queryTarget p.σ p.g G (fun j => p.σ * v j) 0
  let c := cueShare v
  let r := ∑ j, G h j * A j
  let q := ∑ j, G h j * c j
  let J := fun i => max (p.σ * v i + ∑ j, G i j * A j) 0
  let P := pool p.σ J
  let P₀ := p.σ * (1 + ∑ j, v j)
  have hM : 0 ≤ M := norm_nonneg _
  have hV : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => hv j
  have hP : p.σ ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hPp : 0 < P := p.σ_pos.trans_le hP
  have hP₀ : p.σ ≤ P₀ := by dsimp [P₀]; nlinarith [p.σ_pos]
  have hP₀p : 0 < P₀ := p.σ_pos.trans_le hP₀
  have hA (i) : |A i| ≤ 1 := (first_stage_bounds p G v hv i).1
  have hc (i) : |c i| ≤ 1 := by
    rw [abs_of_nonneg (cueShare_bounds v hv i).1]; exact (cueShare_bounds v hv i).2
  have hq : |q| ≤ M := by simpa only [mul_one] using row_mul_bound G c zero_le_one hc h
  have hrq : |r - q| ≤ M * p.g := by
    have he : r - q = ∑ j, G h j * (A j - c j) := by
      dsimp [r, q]; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
      intro j _; ring
    rw [he]
    exact row_mul_bound G _ p.g_pos.le (fun j => (first_stage_bounds p G v hv j).2) h
  have hJ (i) : |J i - p.σ * v i| ≤ M := by
    have hh' := abs_max_sub_max_le_abs (p.σ * v i + ∑ j, G i j * A j) (p.σ * v i) 0
    rw [max_eq_left (mul_nonneg p.σ_pos.le (hv i)), add_sub_cancel_left] at hh'
    exact hh'.trans (by simpa only [mul_one] using row_mul_bound G A zero_le_one hA i)
  have hPP : |P - P₀| ≤ N * M := by
    have he : P - P₀ = ∑ i, (J i - p.σ * v i) := by
      dsimp [P, P₀, pool]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hJ i).trans_eq (by simp))
  have hratio : |r / P - q / P₀| ≤ M * p.g / p.σ + N * M ^ 2 / p.σ ^ 2 := by
    have he : r / P - q / P₀ = (r - q) / P + q * (P₀ - P) / (P * P₀) := by
      field_simp; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos hPp, abs_div, abs_mul, abs_of_pos (mul_pos hPp hP₀p),
      abs_sub_comm P₀ P]
    apply add_le_add
    · exact div_le_div₀ (mul_nonneg hM p.g_pos.le) hrq p.σ_pos hP
    · have hden : p.σ ^ 2 ≤ P * P₀ := by nlinarith [mul_le_mul hP hP₀ p.σ_pos.le hPp.le]
      have hnum : |q| * |P - P₀| ≤ N * M ^ 2 := by
        have hn := mul_le_mul hq hPP (abs_nonneg _) hM
        nlinarith [hn]
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos p.σ_pos) hden
  have hqΦ : q / P₀ = (∑ j, G h j * v j) / (p.σ * (1 + ∑ j, v j) ^ 2) := by
    dsimp [q, c, cueShare, P₀]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    field_simp
  change |max (J h / P - p.g) 0 - twoStageShare p G v h| ≤ _
  have hJh : J h = max r 0 := by dsimp [J, r]; rw [hh, mul_zero, zero_add]
  rw [hJh, max_input_normalized hPp p.g_pos.le, twoStageShare, ← hqΦ]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (by simpa only [sub_sub_sub_cancel_right] using hratio)

theorem rest_two_stage (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (h : Fin N) (hh : v h = 0) :
    |rest p G hL (fun i => p.σ * v i) h - twoStageShare p G v h| ≤ etaTwo p G := by
  let T := queryTarget p.σ p.g G (fun i => p.σ * v i)
  have hb := (target_contracting p G hL (fun i => p.σ * v i)).apriori_dist_iterate_fixedPoint_le
    0 2
  simp only [dist_eq_norm, zero_sub, norm_neg] at hb
  have hfirst : ‖T 0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => (first_stage_bounds p G v hv i).1)
  have hdist : ‖rest p G hL (fun i => p.σ * v i) - T (T 0)‖ ≤
      bankL p G ^ 2 / (1 - bankL p G) := by
    have hh' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfirst (sq_nonneg (bankL p G))) (sub_pos.mpr hL).le
    simp only [one_mul] at hh'
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, rest, dist_eq_norm,
      zero_sub, norm_neg, norm_sub_rev, T] using hb.trans hh'
  have he := add_le_add ((norm_le_pi_norm _ h).trans hdist)
    (second_stage_error p G v hv h hh)
  apply (abs_sub_le _ (T (T 0) h) _).trans
  exact he.trans_eq (by unfold etaTwo; ring)

end
end MindFormal.A881MovingReturn
