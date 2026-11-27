import MindFormal.Run.SupportHistory

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- D4 for the constructed physical continuation, at every finite time.
This retains the actual moving activity, rather than prescribing its path. -/
theorem physical_trace_convolution (G : PhysicalGlobalData N n V Λ)
    (i : Fin N) (l : Λ) (hRate : 0 < G.data.rate l) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i l = expConv (G.data.rate l)
      (mindTrace (G.state 0) i l) (fun s ↦ mindActivity (G.state s) i) t := by
  let r := fun s ↦ mindTrace (G.state s) i l
  let x := fun s ↦ mindActivity (G.state s) i
  have hr : Continuous r := (continuous_apply _).comp G.state.continuous
  have hx : Continuous x := (continuous_apply _).comp G.state.continuous
  have hd := damped_history hRate ht r (fun _ ↦ 0) x hr.continuousOn
    continuous_const.continuousOn rfl (hx.intervalIntegrable _ _) ?_
  · simpa only [sub_zero,add_zero] using hd
  intro a b ha hab _
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    hr.continuousOn
    (fun s hs ↦ (physicalGlobal_trace_derivative G s (ha.trans hs.1.le) i l).mono
      (fun z hz ↦ ha.trans (hs.1.le.trans hz.le)))
    (((continuous_const.mul (hx.sub hr))).intervalIntegrable a b)
  simpa only [sub_zero,add_zero] using hi.symm

end
end MindFormal.A654StandardsWhole
