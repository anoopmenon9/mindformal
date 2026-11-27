import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.TwoPhase
noncomputable section
open Filter Topology

def gamma : ℝ := Real.exp (-1/50)
def low : ℝ := (5+(101/20)*gamma)/(1+gamma)
def high : ℝ := ((101/20)+5*gamma)/(1+gamma)
def phase (a z : ℝ) : ℝ := a+(z-a)*gamma

theorem gamma_bounds : 0<gamma ∧ gamma<1 := by
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem endpoints : phase (101/20) low=high ∧ phase 5 high=low := by
  have hn : 1+gamma≠0 := ne_of_gt (by linarith [gamma_bounds.1])
  constructor <;> unfold phase low high <;> field_simp <;> ring

theorem gap : high-low=(1/20)*(1-gamma)/(1+gamma) ∧ 0<high-low := by
  have hn : 0<1+gamma := by linarith [gamma_bounds.1]
  have he : high-low=(1/20)*(1-gamma)/(1+gamma) := by
    unfold high low
    field_simp
    ring
  exact ⟨he,he ▸ div_pos (by nlinarith [gamma_bounds.2]) hn⟩

theorem compose (z : ℝ) : phase 5 (phase (101/20) z)=low+(z-low)*gamma^2 := by
  have hn : 1+gamma≠0 := ne_of_gt (by linarith [gamma_bounds.1])
  unfold phase low
  field_simp
  ring

theorem recurrence (w : ℕ → ℝ)
    (step : ∀ m,w (m+1)=phase 5 (phase (101/20) (w m))) (m : ℕ) :
    w m=low+(w 0-low)*gamma^(2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [step,compose,ih,show 2*(m+1)=2*m+2 by omega,pow_add]
    ring

theorem recurrence_limits (w : ℕ → ℝ)
    (step : ∀ m,w (m+1)=phase 5 (phase (101/20) (w m))) :
    Tendsto w atTop (𝓝 low) ∧
      Tendsto (fun m ↦ phase (101/20) (w m)) atTop (𝓝 high) := by
  have hp : Tendsto (fun m : ℕ ↦ gamma^(2*m)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one gamma_bounds.1.le gamma_bounds.2
    exact h.comp (tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) tendsto_id)
  have hw : Tendsto w atTop (𝓝 low) := by
    have h := (tendsto_const_nhds (x := low)).add (hp.const_mul (w 0-low))
    simpa only [mul_zero,add_zero,← recurrence w step] using h
  refine ⟨hw,?_⟩
  have h := (tendsto_const_nhds (x := (101/20:ℝ))).add
    ((hw.sub_const (101/20)).mul_const gamma)
  have he := endpoints.1
  dsimp only [phase] at he
  rw [he] at h
  exact h

/-- Two distinct limiting endpoint subsequences prevent a point limit.
The consumer must identify these sequences with its actual value paths. -/
theorem no_point_limit (v : ℝ → ℝ) (w : ℕ → ℝ)
    (step : ∀ m,w (m+1)=phase 5 (phase (101/20) (w m)))
    (even : ∀ m : ℕ,v (2*(m:ℝ))=w m)
    (odd : ∀ m : ℕ,v (2*(m:ℝ)+1)=phase (101/20) (w m)) :
    ¬∃ z : ℝ,Tendsto v atTop (𝓝 z) := by
  rintro ⟨z,hz⟩
  have ht : Tendsto (fun m : ℕ ↦ 2*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have he := hz.comp ht
  have ho := hz.comp (ht.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  have heq : z=low := tendsto_nhds_unique (by simpa only [Function.comp_def,even] using he)
    (recurrence_limits w step).1
  have hoq : z=high := tendsto_nhds_unique (by simpa only [Function.comp_def,odd] using ho)
    (recurrence_limits w step).2
  linarith [gap.2]

end
end MindFormal.A595Carried.TwoPhase
