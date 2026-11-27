import MindFormal.Tools.A699Shared.RecruitmentGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def riseDuration (ν rise need d : ℝ) : ℝ :=
  Real.log (rise / (rise - need - d)) / ν

theorem riseDuration_pos {ν rise need d : ℝ} (hν : 0 < ν)
    (hneed : 0 ≤ need) (hd : 0 < d) (hrise : need + d < rise) :
    0 < riseDuration ν rise need d := by
  apply div_pos _ hν
  apply Real.log_pos
  apply (one_lt_div (by linarith : 0 < rise - need - d)).mpr
  linarith

theorem zero_recruits {ν rise need d duration : ℝ} (hν : 0 < ν)
    (hneed : 0 ≤ need) (hd : 0 < d) (hrise : need + d < rise)
    (ht : riseDuration ν rise need d ≤ duration) :
    need ≤ expConv ν 0 (fun _ ↦ rise) duration - d := by
  apply A640SharedReports.recruitment_bound hν (by linarith) hrise
  simpa only [A640SharedReports.recruitmentTime, riseDuration, sub_zero] using ht

/-- The protected region implies actual completion by the printed rise
duration, starting each member at its retained nonnegative entry value. -/
theorem recruitment_completes {I : Type*} [Fintype I]
    {H ν rise need d safe : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hneed : 0 ≤ need)
    (hd : 0 < d) (hrise : need + d < rise)
    (x w : I → C(HorizonTime H, ℝ)) (T : I → ℝ → ℝ)
    (hx : ∀ i, ScalarDynamics hH (x i) (w i)
      (fun s ↦ ν * (T i s - (x i).IccExtend hH s)))
    (c e : HorizonTime H) (hce : c ≤ e) {m : ℕ} (hm : m ≤ Fintype.card I)
    (hentry : (m : ℝ) * need ≤ ∑ i, x i c)
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (hT : ∀ s ∈ Icc c e, safe ≤ ∑ i, x i s → ∀ i, rise ≤ T i s)
    (hw : ∀ i s, s ∈ Icc c e → |w i s - w i c| ≤ d / 2)
    (ht : riseDuration ν rise need d ≤ (e : ℝ) - c) :
    (∀ t ∈ Icc c e, safe < ∑ i, x i t) ∧ ∀ i, need ≤ x i e := by
  have hp := recruitment_protected hH hν hneed hd.le (by linarith) x w T hx c e
    hm hentry hgap hT hw
  refine ⟨hp.1, fun i ↦ ?_⟩
  have hz := zero_recruits hν hneed hd hrise ht
  have hm := A640SharedReports.expConv_start_mono (target := rise)
    (duration := (e : ℝ) - c) hν ((hx i).nonnegative c)
  have hl := hp.2 i e ⟨hce, le_rfl⟩
  linarith

end
end MindFormal.A699Shared
