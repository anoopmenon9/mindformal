import MindFormal.Example.A695LearningValue.HarmfulStart
import MindFormal.Example.A695LearningValue.HarmfulNative
import MindFormal.Tools.A695LearningValue.IntervalError

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def phaseDrive (k : ℕ) (i : Fin 3) : ℝ := input i+if i=turn k then 1 else 0
def force (k : ℕ) (i : Fin 3) : ℝ := (1/100)*phaseDrive k i+(99/100)*limitActivity i
def rowLinear (ρ : SmallPause) (i : Fin 3) (t : ℝ) : ℝ :=
  force 0 i*(ρ:ℝ)+force 1 i*(t-(ρ:ℝ))

theorem force_values :
    force 0 0=337/4000 ∧ force 0 1=297/4000 ∧ force 0 2=21/40 ∧
    force 1 0=297/4000 ∧ force 1 1=337/4000 ∧ force 1 2=21/40 := by
  norm_num [force,phaseDrive,input,turn,limitActivity]

theorem segment_error (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3)
    {s t : ℝ} (hs : (k : ℝ) * (ρ : ℝ) ≤ s) (hst : s ≤ t)
    (ht : t ≤ ((k : ℝ) + 1) * (ρ : ℝ)) (i j : Fin 3) :
    |w eps ρ i j t-w eps ρ i j s-force k i*(t-s)| ≤ 10*(ρ:ℝ)*(t-s) := by
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans hs
  have ht3 : t ≤ 3*(ρ:ℝ) := by
    have hkr : (k:ℝ)+1 ≤ 3 := by exact_mod_cast hk
    exact ht.trans (mul_le_mul_of_nonneg_right hkr ρ.property.1.le)
  have hh := constant_integral_error_Ioo hst (wd_integrable eps ρ i j hs0 hst)
    (c := force k i) (E := 10*(ρ:ℝ)) (by
      intro u hu
      have hp : drive eps ρ i u=phaseDrive k i := by
        unfold drive phaseDrive
        rw [pulse_slot eps ρ k hk (hs.trans hu.1.le) (hu.2.trans_le ht)]
      have hb := wd_limit_error eps ρ (hs0.trans hu.1.le) (hu.2.le.trans ht3) i j
      simpa only [hp,force] using hb)
  rw [← w_increment eps ρ i j hs0 hst] at hh
  convert hh using 2
  ring

theorem first_row_error (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) :
    |w eps ρ i j (ρ:ℝ)-force 0 i*(ρ:ℝ)| ≤ 10*(ρ:ℝ)^2 := by
  have hh := segment_error eps ρ 0 (by norm_num) (s := 0) (t := (ρ:ℝ))
    (by norm_num) ρ.property.1.le (by norm_num) i j
  rw [initial_w] at hh
  simp only [sub_zero] at hh
  nlinarith [hh]

theorem second_row_error (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (ρ : ℝ) (2 * (ρ : ℝ))) :
    |w eps ρ i j t-rowLinear ρ i t| ≤ 20*(ρ:ℝ)^2 := by
  have hfirst := first_row_error eps ρ i j
  have hsecond := segment_error eps ρ 1 (by norm_num) (s := (ρ:ℝ)) (t := t)
    (by norm_num) ht.1 (by norm_num; exact ht.2) i j
  have hh := abs_add_le (w eps ρ i j (ρ:ℝ)-force 0 i*(ρ:ℝ))
    (w eps ρ i j t-w eps ρ i j (ρ:ℝ)-force 1 i*(t-(ρ:ℝ)))
  have he : w eps ρ i j t-rowLinear ρ i t =
      (w eps ρ i j (ρ:ℝ)-force 0 i*(ρ:ℝ))+
      (w eps ρ i j t-w eps ρ i j (ρ:ℝ)-force 1 i*(t-(ρ:ℝ))) := by
    unfold rowLinear
    ring
  rw [he]
  have hr := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (ρ:ℝ) from ρ.property.1.le)
  nlinarith

end
end MindFormal.A695LearningValue.Harmful
