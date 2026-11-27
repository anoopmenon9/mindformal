import MindFormal.Example.A695LearningValue.NeutralSettling
import MindFormal.Run.A695LearningValue.ReferenceIntegral
import MindFormal.Tools.A695LearningValue.PowerIntegral

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem x_integral (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    x eps winner a i t = x eps winner a i 0+
      ∫ s in (0 : ℝ)..t,target eps winner a i s-x eps winner a i s := by
  have hh := native_reference_integral (R eps winner a) rfl ht (.inr (.inl i))
  simpa only [assembledDrift,Sum.elim_inr,Sum.elim_inl,data_nu,one_mul,
    data_sigma,data_g,target,x,mindActivity] using hh

theorem r_integral (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    r eps winner a i t = ∫ s in (0 : ℝ)..t,x eps winner a i s-r eps winner a i s := by
  have hh := native_reference_integral (R eps winner a) rfl ht (.inr (.inr (.inr (i,()))))
  change r eps winner a i t = r eps winner a i 0+_ at hh
  rw [initial_r,zero_add] at hh
  simpa only [assembledDrift,Sum.elim_inr,data_rate,one_mul,r,x,mindTrace,mindActivity] using hh

theorem value_small (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) : ‖V eps winner a t‖ ≤ t := by
  apply (pi_norm_le_iff_of_nonneg ht.1).mpr
  intro i
  change |v eps winner a i t| ≤ t
  have he := v_increment eps winner a i le_rfl ht.1
  rw [initial_v,sub_zero] at he
  rw [he]
  have hh := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := vd eps winner a i) ht.1).trans
    (intervalIntegral.integral_mono_on ht.1
      ((vd_continuous eps winner a i).intervalIntegrable 0 t).abs intervalIntegrable_const (by
        intro s hs
        have hc := presence_bounds eps winner a i s
        have hd := surprise_window eps winner a ha ⟨hs.1,by linarith [hs.2,ht.2]⟩
        have hd0 : 0 ≤ residual eps winner a s := by linarith
        have hd2 : residual eps winner a s ≤ 2 := by linarith
        rw [vd,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10000),
          abs_of_nonneg hc.1,abs_of_nonneg hd0]
        have hm := mul_le_mul hc.2 hd2 hd0 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        change (1 / 10000)*cap (r eps winner a i s)*residual eps winner a s ≤ (1 / 50000 : ℝ)
        nlinarith))
  rw [intervalIntegral.integral_const] at hh
  norm_num only [sub_zero,smul_eq_mul] at hh
  nlinarith [ht.1]

theorem incoming_small (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    |incoming eps 0 0 i t| ≤ 4*t := by
  have hb (j : Fin 2) : |w eps 0 0 i j t*x eps 0 0 j t| ≤ 2*t := by
    have hx0 := (x_bounds eps 0 0 (by norm_num) j ht).1
    have hx := x_linear_upper eps 0 0 (by norm_num) j ht
    norm_num only [NNReal.coe_zero,zero_add] at hx
    rw [abs_mul,abs_of_nonneg hx0]
    exact mul_le_mul (w_global eps 0 0 (by norm_num) ht i j) hx hx0 (by norm_num)
  unfold incoming
  calc
    _ ≤ ∑ j,|w eps 0 0 i j t*x eps 0 0 j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 2,2*t := Finset.sum_le_sum (fun j _ ↦ hb j)
    _ = _ := by simp; ring

def initialSensory (i : Fin 2) : ℝ := if i = 0 then 200 else 100
def initialTarget (i : Fin 2) : ℝ := if i = 0 then 2 / 5 else 3 / 20

theorem charge_small (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |charge eps 0 0 i t-initialSensory i| ≤ 5*t := by
  have hv := (norm_le_pi_norm (V eps 0 0 t) i).trans (value_small eps 0 0 (by norm_num) ht)
  change |v eps 0 0 i t| ≤ t at hv
  have hm := Saturation.magnitude_lipschitz.dist_le_mul (v eps 0 0 i t) 0
  norm_num only [NNReal.coe_one,one_mul,Real.dist_eq,Saturation.magnitude,
    Saturation.ratio,abs_zero,zero_div,sub_zero] at hm
  change |Saturation.magnitude (v eps 0 0 i t)| ≤ |v eps 0 0 i t| at hm
  have hp := (Saturation.ratio_bounds (abs_nonneg (v eps 0 0 i t))).1
  change 0 ≤ Saturation.magnitude (v eps 0 0 i t) at hp
  have hq := first_pulse eps 0 0 (fun _ ↦ rfl) ht.1 (by linarith [ht.2]) i
  have hs : sensory eps 0 0 i t-initialSensory i = Saturation.magnitude (v eps 0 0 i t) := by
    unfold sensory
    rw [hq]
    fin_cases i <;> norm_num [initialSensory,drive,v]
  have he : |sensory eps 0 0 i t-initialSensory i| ≤ t := by
    rw [hs,abs_of_nonneg hp]
    exact (le_abs_self _).trans (hm.trans hv)
  rw [charge_raw eps 0 0 (by norm_num) ht.1]
  have hh := abs_add_le (sensory eps 0 0 i t-initialSensory i) (incoming eps 0 0 i t)
  have hi := incoming_small eps i ht.1
  have heq : sensory eps 0 0 i t+incoming eps 0 0 i t-initialSensory i =
      (sensory eps 0 0 i t-initialSensory i)+incoming eps 0 0 i t := by ring
  rw [heq]
  exact hh.trans ((add_le_add he hi).trans_eq (by ring))

theorem target_small (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |target eps 0 0 i t-initialTarget i| ≤ t := by
  let p := (100 : ℝ)+∑ j,charge eps 0 0 j t
  have hc0 := abs_le.mp (charge_small eps 0 ht)
  have hc1 := abs_le.mp (charge_small eps 1 ht)
  have hci := abs_le.mp (charge_small eps i ht)
  have hp0 := charge_bounds eps 0 0 (by norm_num) ht.1
    (w_global eps 0 0 (by norm_num) ht.1) 0
  have hp1 := charge_bounds eps 0 0 (by norm_num) ht.1
    (w_global eps 0 0 (by norm_num) ht.1) 1
  have hpl : 292 ≤ p := by dsimp [p]; rw [Fin.sum_univ_two]; linarith
  have hpn : 0 < p := by linarith
  have hp : |p-400| ≤ 10*t := by
    dsimp [p]
    rw [Fin.sum_univ_two,abs_le]
    norm_num [initialSensory] at hc0 hc1
    constructor <;> linarith
  have hpp := abs_le.mp hp
  have hpt := mul_le_mul_of_nonneg_left hpl ht.1
  rw [target_unclipped eps 0 0 (by norm_num) ht.1]
  change |charge eps 0 0 i t/p-1 / 10-initialTarget i| ≤ t
  have hB : initialTarget i+1 / 10 = initialSensory i/400 := by
    fin_cases i <;> norm_num [initialTarget,initialSensory]
  have hBn : 0 ≤ initialSensory i/400 := by
    fin_cases i <;> norm_num [initialSensory]
  have hBu : initialSensory i/400 ≤ 1 / 2 := by
    fin_cases i <;> norm_num [initialSensory]
  have hmul := mul_le_mul_of_nonneg_right hBu (by linarith [ht.1] : 0 ≤ 10*t)
  have h1 := mul_le_mul_of_nonneg_left hpp.1 hBn
  have h2 := mul_le_mul_of_nonneg_left hpp.2 hBn
  have hlo : (initialSensory i/400-t)*p ≤ charge eps 0 0 i t := by nlinarith
  have hup : charge eps 0 0 i t ≤ (initialSensory i/400+t)*p := by nlinarith
  have hlo' := (le_div_iff₀ hpn).mpr hlo
  have hup' := (div_le_iff₀ hpn).mpr hup
  rw [abs_le]
  constructor <;> linarith

end
end MindFormal.A695LearningValue.Neutral
