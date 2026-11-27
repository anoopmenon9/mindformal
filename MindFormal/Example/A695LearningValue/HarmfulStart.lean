import MindFormal.Example.A695LearningValue.HarmfulWriter

set_option linter.style.header false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set

def limitActivity (i : Fin 3) : ℝ := if i=2 then 1/2 else 3/40

theorem itemStart_error (ρ : SmallPause) : |itemStart ρ-3/40| ≤ (ρ:ℝ) := by
  have hρ := ρ.property.1
  have hρ1 : (ρ:ℝ) ≤ 1 := by linarith [ρ.property.2]
  have he : 1 ≤ Real.exp (ρ:ℝ) := Real.one_le_exp hρ.le
  have hb := Real.abs_exp_sub_one_le (x := (ρ:ℝ)) (by simpa [abs_of_pos hρ] using hρ1)
  rw [abs_of_pos hρ,abs_of_nonneg (sub_nonneg.mpr he)] at hb
  have hp : 0 < Real.exp (ρ:ℝ)+1 := by linarith
  have hh : itemStart ρ ≤ 3/40+(ρ:ℝ) := by
    unfold itemStart trough
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr he)]
  have hl : 3/40 ≤ itemStart ρ := by simpa [startActivity] using (start_bounds ρ 0).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem start_error (ρ : SmallPause) (i : Fin 3) :
    |startActivity ρ i-limitActivity i| ≤ (ρ:ℝ) := by
  unfold startActivity limitActivity
  split_ifs
  · simpa using ρ.property.1.le
  · exact itemStart_error ρ

theorem x_limit_error (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    |x eps ρ i t-limitActivity i| ≤ t+(ρ:ℝ) := by
  have hh := abs_add_le (x eps ρ i t-startActivity ρ i)
    (startActivity ρ i-limitActivity i)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans (add_le_add (x_start_error eps ρ i ht) (start_error ρ i))

theorem Sx_limit_error (eps : ℝ) (ρ : SmallPause) {t : ℝ} (ht : 0 ≤ t) :
    |Sx eps ρ t-13/20| ≤ 3*t+3 * (ρ : ℝ) := by
  have h0 := abs_le.mp (x_limit_error eps ρ 0 ht)
  have h1 := abs_le.mp (x_limit_error eps ρ 1 ht)
  have h2 := abs_le.mp (x_limit_error eps ρ 2 ht)
  norm_num [limitActivity] at h0 h1 h2
  rw [abs_le]
  unfold Sx
  constructor <;> linarith

theorem wd_limit_error (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) :
    |wd eps ρ i j t-((1/100)*drive eps ρ i t+(99/100)*limitActivity i)| ≤
      10*(ρ:ℝ) := by
  have hh := abs_add_le
    (wd eps ρ i j t-((1/100)*drive eps ρ i t+(99/100)*startActivity ρ i))
    ((99/100)*(startActivity ρ i-limitActivity i))
  have he : wd eps ρ i j t-((1/100)*drive eps ρ i t+(99/100)*limitActivity i) =
      (wd eps ρ i j t-((1/100)*drive eps ρ i t+(99/100)*startActivity ρ i))+
      (99/100)*(startActivity ρ i-limitActivity i) := by ring
  rw [he]
  have h1 := wd_first_error eps ρ ht ht1 i j
  have h2 := start_error ρ i
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<99/100)] at hh
  nlinarith

end
end MindFormal.A695LearningValue.Harmful
