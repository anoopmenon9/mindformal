import MindFormal.Example.A630GameLearning.TargetBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : SharpPath 4 2 Unit Unit) {epsilon z : ℝ}
    (he : epsilon ∈ Ioc (0:ℝ) (1/10000000))
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hd : G.data = nativeData epsilon) (hs : G.state 0 = start z)
    (hξ : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |G.driver t.toNNReal c| ≤ epsilon)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, G.input t i ≤ 13/40)
    (hheld : ∀ t ∈ Ioo (0:ℝ) 1, G.input t = heldInput z)

include he hz hd hs hξ hu hheld in
theorem trace_enclosure {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) :
    |mindTrace (G.state t) i ()-Comparison.presence z i| ≤ 160*epsilon := by
  let r : ℝ→ℝ := fun s ↦ mindTrace (G.state s) i ()
  let D : ℝ→ℝ := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
    (.inr (.inr (.inr (i,()))))
  have hrc : Continuous r := (continuous_apply (.inr (.inr (.inr (i,()))) : Coord)).comp G.state.continuous
  have hDi : IntervalIntegrable D volume 0 t := G.drift_integrable _ le_rfl ht.1
  have hD (s : ℝ) : D s = mindActivity (G.state s) i-r s := by
    simp only [D,assembledDrift,Sum.elim_inr,hd,(native_parameters epsilon).2.2.2.1,one_mul,r]
  have hinc {a : ℝ} (ha : a ∈ Icc 0 t) : r t-r a = ∫ s in a..t,D s := by
    have hh := G.increment (.inr (.inr (.inr (i,())))) rfl ha.1 ha.2
    have hzero (s : ℝ) : G.driver s.toNNReal (.inr (.inr (.inr (i,())))) = 0 :=
      G.driver_trace _ i ()
    simpa only [hzero,sub_zero,add_zero,r,D,mindTrace] using hh
  have hr0 : r 0 = Comparison.presence z i := by rw [show r 0 = mindTrace (G.state 0) i () from rfl,hs]; rfl
  have hx (s : ℝ) (hs' : s ∈ Icc 0 t) :
      |mindActivity (G.state s) i-Comparison.presence z i| ≤ 160*epsilon :=
    activity_enclosure G he hz hd hs hξ hu hheld ⟨hs'.1,hs'.2.trans ht.2⟩ i
  have hupper := barrier_upper_le (b:=0) ht.1
    (fun s ↦ r s-Comparison.presence z i-160*epsilon) D (fun _ ↦ 0) (fun _ ↦ 0)
    ((hrc.sub continuous_const).sub continuous_const).continuousOn hDi intervalIntegrable_const
    (by simp) (by simp)
    (fun a ha _ ↦ by have hh := hinc ha; simp only [sub_self,add_zero]; linarith)
    (fun s hs' hpos ↦ by
      rw [hD]
      have hh := (abs_le.mp (hx s hs')).2
      linarith)
    (by rw [hr0]; linarith [he.1])
  have hlower := barrier_upper_le (b:=0) ht.1
    (fun s ↦ Comparison.presence z i-r s-160*epsilon) (fun s ↦ -D s) (fun _ ↦ 0) (fun _ ↦ 0)
    ((continuous_const.sub hrc).sub continuous_const).continuousOn hDi.neg intervalIntegrable_const
    (by simp) (by simp)
    (fun a ha _ ↦ by
      have hh := hinc ha
      rw [intervalIntegral.integral_neg]
      simp only [sub_self,add_zero]
      linarith)
    (fun s hs' hpos ↦ by
      rw [hD]
      have hh := (abs_le.mp (hx s hs')).1
      linarith)
    (by rw [hr0]; linarith [he.1])
  simp only [intervalIntegral.integral_zero,mul_zero,add_zero] at hupper hlower
  change |r t-Comparison.presence z i| ≤ _
  rw [abs_le]
  constructor <;> linarith

end
end MindFormal.A630GameLearning.Source
