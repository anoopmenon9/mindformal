import MindFormal.Run.RestartedActivity
import MindFormal.Run.A641Practice.Residue
import MindFormal.Tools.A640Settings.Filters
import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem actual_trace_enclosure (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {t lo hi : ℝ} (ht : 0 ≤ t) (hlambda : 0 ≤ G.data.rate l)
    (hx : ∀ s ∈ Icc 0 t, lo ≤ G.x s i ∧ G.x s i ≤ hi) :
    Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) i l+lo*(1-Real.exp (-G.data.rate l*t)) ≤
      mindTrace (G.state t) i l ∧
    mindTrace (G.state t) i l ≤
      Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) i l+hi*(1-Real.exp (-G.data.rate l*t)) := by
  have hc : Continuous (fun s ↦ G.x s i) := by unfold PhysicalGlobalData.x mindActivity; fun_prop
  have hk : Continuous (fun s : ℝ ↦ Real.exp (-G.data.rate l*(t-s))) := by fun_prop
  have hli : IntervalIntegrable (fun s ↦ Real.exp (-G.data.rate l*(t-s))*lo) volume 0 t :=
    (hk.mul continuous_const).intervalIntegrable 0 t
  have hhi : IntervalIntegrable (fun s ↦ Real.exp (-G.data.rate l*(t-s))*hi) volume 0 t :=
    (hk.mul continuous_const).intervalIntegrable 0 t
  have hxi : IntervalIntegrable (fun s ↦ Real.exp (-G.data.rate l*(t-s))*G.x s i) volume 0 t :=
    (hk.mul hc).intervalIntegrable 0 t
  have hlow := intervalIntegral.integral_mono_on ht hli hxi
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hx s hs).1 (Real.exp_pos _).le)
  have hhigh := intervalIntegral.integral_mono_on ht hxi hhi
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hx s hs).2 (Real.exp_pos _).le)
  have hl := mul_le_mul_of_nonneg_left hlow hlambda
  have hu := mul_le_mul_of_nonneg_left hhigh hlambda
  rw [intervalIntegral.integral_mul_const,← mul_assoc,A640Settings.filter_mass] at hl
  rw [intervalIntegral.integral_mul_const,← mul_assoc,A640Settings.filter_mass] at hu
  simp only [PhysicalGlobalData.x] at hl hu
  rw [A595Carried.actual_trace_convolution G i l ht]
  constructor <;> linarith

omit [Fintype T] [Fintype Λ] in
theorem target_upper_from_raw (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N)
    {z Q : ℝ} (hz : 0 < z) (hz₁ : z < 1-d.activity.g)
    (r : RequiredRaw d.transform d.activity.g z Q)
    (hQ : Q ≤ rivalPool d u q s i)
    (hraw : restInput d u q s i+d.residue (mindTrace s i) ≤ r.raw) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤ z := by
  rw [← residueTarget_actual]
  have hJ := d.transform.nonneg (restInput d u q s i+d.residue (mindTrace s i))
  have hP : 0 < rivalPool d u q s i+d.transform.ψ (restInput d u q s i+d.residue (mindTrace s i)) :=
    add_pos_of_pos_of_nonneg (rival_pool_positive d u q s i) hJ
  have hd : 0 < 1-d.activity.g-z := by linarith
  have hθ : 0 < (d.activity.g+z)/(1-d.activity.g-z) := div_pos (add_pos d.activity.g_pos hz) hd
  have hj := (transform_monotone d.transform) hraw
  rw [r.attained] at hj
  have hr := hj.trans (mul_le_mul_of_nonneg_left hQ hθ.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd] at hr
  rw [residueTarget,max_le_iff]
  refine ⟨?_,hz.le⟩
  rw [sub_le_iff_le_add,div_le_iff₀ hP]
  nlinarith only [hr]

omit [Fintype T] [Fintype Λ] in
theorem target_lower_from_raw (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N)
    {z Q : ℝ} (hz : 0 < z) (hz₁ : z < 1-d.activity.g)
    (r : RequiredRaw d.transform d.activity.g z Q)
    (hQ : rivalPool d u q s i ≤ Q)
    (hraw : r.raw ≤ restInput d u q s i+d.residue (mindTrace s i)) :
    z ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  rw [← residueTarget_actual]
  have hJ := d.transform.nonneg (restInput d u q s i+d.residue (mindTrace s i))
  have hP : 0 < rivalPool d u q s i+d.transform.ψ (restInput d u q s i+d.residue (mindTrace s i)) :=
    add_pos_of_pos_of_nonneg (rival_pool_positive d u q s i) hJ
  have hd : 0 < 1-d.activity.g-z := by linarith
  have hθ : 0 < (d.activity.g+z)/(1-d.activity.g-z) := div_pos (add_pos d.activity.g_pos hz) hd
  have hj := (transform_monotone d.transform) hraw
  rw [r.attained] at hj
  have hr := (mul_le_mul_of_nonneg_left hQ hθ.le).trans hj
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hr
  apply (le_max_left _ _).trans' ?_
  rw [le_sub_iff_add_le,le_div_iff₀ hP]
  nlinarith only [hr]

def chargeTime (rate debt capacity : ℝ) := -Real.log (1-debt/capacity)/rate
def departureTime (rate z X bar : ℝ) := Real.log ((X-z)/(bar-z))/rate
def deadlineTarget (rate duration x₀ bar : ℝ) :=
  (bar-x₀*Real.exp (-rate*duration))/(1-Real.exp (-rate*duration))

theorem charge_time {rate debt capacity : ℝ} (hr : 0 < rate)
    (hd : 0 < debt) (hc : debt < capacity) :
    0 < chargeTime rate debt capacity ∧
    Real.exp (-rate*chargeTime rate debt capacity)=1-debt/capacity := by
  have hC : 0 < capacity := hd.trans hc
  have hp : 0 < 1-debt/capacity := sub_pos.mpr ((div_lt_one hC).mpr hc)
  have hq : 1-debt/capacity < 1 := by have := div_pos hd hC; linarith
  have hlog : Real.log (1-debt/capacity) < 0 := Real.log_neg hp hq
  refine ⟨div_pos (neg_pos.mpr hlog) hr,?_⟩
  rw [chargeTime,show -rate*(-Real.log (1-debt/capacity)/rate)=Real.log (1-debt/capacity) by field_simp]
  exact Real.exp_log hp

theorem departure_curve {rate z X bar : ℝ} (hr : 0 < rate) (hz : z < bar) (hX : bar < X) :
    0 < departureTime rate z X bar ∧
    referenceActivity rate z X (departureTime rate z X bar)=bar ∧
    ∀ t, departureTime rate z X bar < t → referenceActivity rate z X t < bar := by
  have h₁ : -X < -bar := by linarith
  have h₂ : -bar < -z := by linarith
  have he : departureTime rate z X bar=passageTime rate (-z) (-X) (-bar) := by
    dsimp only [departureTime,passageTime]
    congr 2; ring
  have hm := referenceActivity_strictMono hr (h₁.trans h₂)
  have ha := referenceActivity_at_passage hr h₁ h₂
  rw [← he] at ha
  have hneg t : referenceActivity rate (-z) (-X) t= -referenceActivity rate z X t := by
    dsimp only [referenceActivity]; ring
  rw [hneg] at ha
  refine ⟨he ▸ passageTime_pos hr h₁ h₂,by linarith,?_⟩
  intro t ht
  have hh := hm ht
  rw [hneg,hneg] at hh
  linarith

theorem deadline_target {rate duration x₀ bar : ℝ} (hr : 0 < rate) (ht : 0 < duration) :
    referenceActivity rate (deadlineTarget rate duration x₀ bar) x₀ duration=bar ∧
    ∀ z, bar ≤ referenceActivity rate z x₀ duration ↔ deadlineTarget rate duration x₀ bar ≤ z := by
  have he : Real.exp (-rate*duration) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1-Real.exp (-rate*duration) := by linarith
  constructor
  · dsimp only [referenceActivity,deadlineTarget]
    set e := Real.exp (-rate*duration) with heq
    have hd' : 1-e ≠ 0 := by simpa only [heq] using hd.ne'
    change (bar-x₀*e)/(1-e)+(x₀-(bar-x₀*e)/(1-e))*e=bar
    field_simp [hd']
    ring
  · intro z
    dsimp only [referenceActivity,deadlineTarget]
    rw [div_le_iff₀ hd]
    constructor <;> intro h <;> nlinarith only [h]

end
end MindFormal.A641Practice
