import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
set_option linter.style.header false

/-! The old and new weights arise by filtering a retained exponential
tail and a rising replacement cue. They are not installed read weights. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory
open MindFormal.LikelihoodCalculus

def linearPulseForcing (ν H p q t : ℝ) : ℝ :=
  if t ≤ H then p*firstTail ν t else
    p*firstTail ν H*Real.exp (-ν*(t-H))+q*firstTail ν (t-H)

theorem expConv_zero_add {ν t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν 0 (fun r ↦ f r+g r) t=expConv ν 0 f t+expConv ν 0 g t := by
  unfold expConv
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul (by fun_prop))
    (hg.continuousOn_mul (by fun_prop))]
  ring

theorem expConv_decay (ν t : ℝ) :
    expConv ν 0 (fun r ↦ Real.exp (-ν*r)) t=ν*t*Real.exp (-ν*t) := by
  have he (r : ℝ) : Real.exp (ν*r)*Real.exp (-ν*r)=1 := by
    rw [← Real.exp_add]
    simp
  unfold expConv
  simp_rw [he]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,zero_add]
  ring

theorem linearPulseForcing_integrable (ν H p q a b : ℝ) :
    IntervalIntegrable (linearPulseForcing ν H p q) volume a b := by
  have hf : Continuous fun t ↦ p*firstTail ν t := by unfold firstTail; fun_prop
  have hg : Continuous fun t ↦
      p*firstTail ν H*Real.exp (-ν*(t-H))+q*firstTail ν (t-H) := by
    unfold firstTail
    fun_prop
  exact intervalIntegrable_time_ite (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

theorem linearPulse_coefficients {ν H : ℝ} (hH : 0 ≤ H) (p q : ℝ) :
    expConv ν 0 (linearPulseForcing ν H p q) (2*H)=
      p*oldPulse (ν*H)+q*newPulse (ν*H) := by
  have hfirst : expConv ν 0 (linearPulseForcing ν H p q) H=p*secondTail ν H := by
    rw [expConv_congr_on ν 0 (g := fun r ↦ p*firstTail ν r) hH (fun r hr ↦ by
      simp only [linearPulseForcing,ite_eq_left hr.2]),expConv_zero_mul,expConv_firstTail]
  have hsecond : expConv ν (p*secondTail ν H)
      (fun r ↦ linearPulseForcing ν H p q (H+r)) H=
      expConv ν (p*secondTail ν H)
        (fun r ↦ p*firstTail ν H*Real.exp (-ν*r)+q*firstTail ν r) H := by
    apply expConv_congr_on_Ioc ν _ hH
    intro r hr
    simp only [linearPulseForcing,ite_eq_right (by linarith [hr.1] : ¬H+r ≤ H),
      add_sub_cancel_left]
  rw [show 2*H=H+H by ring,expConv_restart ν 0 hH hH
    (linearPulseForcing_integrable ν H p q 0 (H+H)),hfirst,hsecond,
    expConv_initial_split]
  rw [expConv_zero_add
    ((by fun_prop : Continuous fun r ↦ p*firstTail ν H*Real.exp (-ν*r)).intervalIntegrable _ _)
    ((by unfold firstTail; fun_prop : Continuous fun r ↦ q*firstTail ν r).intervalIntegrable _ _),
    expConv_zero_mul,expConv_zero_mul,expConv_decay,expConv_firstTail]
  have he : Real.exp (-(2*(ν*H)))=Real.exp (-ν*H)*Real.exp (-ν*H) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold firstTail secondTail oldPulse newPulse
  rw [he]
  simp only [neg_mul]
  ring

theorem pulse_weights_nonneg {ν H : ℝ} (hν : 0 ≤ ν) (hH : 0 ≤ H) :
    0 ≤ oldPulse (ν*H) ∧ 0 ≤ newPulse (ν*H) := by
  have hfun (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (t : ℝ) (ht : t ∈ Icc 0 (2*H)) :
      0 ≤ linearPulseForcing ν H p q t := by
    dsimp only [linearPulseForcing]
    split_ifs with htH
    · exact mul_nonneg hp (firstTail_nonneg hν ht.1)
    · exact add_nonneg
        (mul_nonneg (mul_nonneg hp (firstTail_nonneg hν hH)) (Real.exp_pos _).le)
        (mul_nonneg hq (firstTail_nonneg hν (by linarith)))
  have hn (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      0 ≤ expConv ν 0 (linearPulseForcing ν H p q) (2*H) := by
    rw [expConv_eq]
    simp only [mul_zero,zero_add]
    exact mul_nonneg hν (intervalIntegral.integral_nonneg (by linarith)
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hfun p q hp hq t ht))
  have ho := hn 1 0 (by norm_num) (by norm_num)
  have hnew := hn 0 1 (by norm_num) (by norm_num)
  rw [linearPulse_coefficients hH] at ho hnew
  simpa using And.intro ho hnew

end
end MindFormal.A617Judgment.Episodes
