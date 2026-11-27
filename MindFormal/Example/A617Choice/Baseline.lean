import MindFormal.Run.A617Judgment.TraceConvolution
import MindFormal.Tools.A617Judgment.EpisodeFilters
import MindFormal.Example.PageReductions.ScalarConvolution

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes
open scoped BigOperators

variable {N n : ℕ} (G : PhysicalGlobalData N n Unit Unit)

/-- I and D4 keep their original innovations and zero floor. A target
discrepancy is converted to activity and trace discrepancies on the whole
interval, including the initial transient. No event or state error is data. -/
theorem native_baseline_errors (hstart : G.state 0 = 0) {T A D b : ℝ}
    (hD : 0 ≤ D) (hb : 0 ≤ b) (world : ℝ → Fin N)
    (hm : ∀ i, MeasurableSet {s | world s = i})
    (hnoise : ∀ s ∈ Icc 0 T, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ s ∈ Icc 0 T, ∀ i,
      |G.target i s - portSignal A world i s| ≤ D)
    (hrate : 0 < G.data.rate ()) :
    ∀ s ∈ Icc 0 T, ∀ i,
      |mindActivity (G.state s) i - baselineX G.data.activity.ν A world i s| ≤ D + 2 * b  ∧
      |mindTrace (G.state s) i () -
        baselineR G.data.activity.ν (G.data.rate ()) A world i s| ≤ D + 2 * b := by
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin N) :
      |mindActivity (G.state s) i - baselineX G.data.activity.ν A world i s| ≤ D + 2 * b := by
    have hn := G.activity_near_targetConv i (fun a ha ↦ hnoise a ha i) s hs
    have hc := PageReductions.convolution_uniform_le G.data.activity.ν_pos hs.1 hD
      (G.target_integrable i hs.1) (portSignal_integrable A world hm i 0 s)
      (Filter.Eventually.of_forall fun a ha ↦ htarget a ⟨ha.1, ha.2.trans hs.2⟩ i)
    change |expConv G.data.activity.ν 0 (G.target i) s -
      baselineX G.data.activity.ν A world i s| ≤ D at hc
    have hconv : G.targetConv i s = expConv G.data.activity.ν 0 (G.target i) s := by
      simp only [PhysicalGlobalData.targetConv, hstart, mindActivity, Pi.zero_apply]
    rw [ ← hconv] at hc
    exact (abs_sub_le _ _ _).trans (by linarith)
  intro s hs i
  refine ⟨hx s hs i, ?_⟩
  have hc := PageReductions.convolution_uniform_le hrate hs.1
    (by positivity : 0 ≤ D + 2 * b)
    (((continuous_apply _).comp G.state.continuous).intervalIntegrable 0 s)
    (baselineX_integral hs.1 world hm i).1.continuousOn.intervalIntegrable
    (Filter.Eventually.of_forall fun a ha ↦ hx a ⟨ha.1, ha.2.trans hs.2⟩ i)
  rw [native_trace_convolution G i () hs.1]
  simpa only [hstart, mindTrace, mindActivity, Pi.zero_apply, baselineR, Function.comp_def]
    using hc

theorem native_zero_activity_caps (hstart : G.state 0 = 0) {T b X : ℝ}
    (hb : 0 ≤ b) (hX : 1 - G.data.activity.g + 2 * b ≤ X)
    (hnoise : ∀ s ∈ Icc 0 T, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 T, ∀ i,
      (0 ≤ mindActivity (G.state s) i  ∧  mindActivity (G.state s) i ≤ X)  ∧
      (0 ≤ mindTrace (G.state s) i ()  ∧  mindTrace (G.state s) i () ≤ X) := by
  have hX0 : 0 ≤ X := by linarith [G.data.activity.g_lt_one]
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin N) : mindActivity (G.state s) i ≤ X := by
    have hn := G.activity_near_targetConv i (fun a ha ↦ hnoise a ha i) s hs
    have hc := G.targetConv_le i hs.1
    change G.targetConv i s ≤ max (mindActivity (G.state 0) i) (1 - G.data.activity.g) at hc
    rw [hstart, show mindActivity (0 : MindState (Fin N) n Unit Unit) i = 0 from rfl,
      max_eq_right (by linarith [G.data.activity.g_lt_one] : (0 : ℝ) ≤ 1 - G.data.activity.g)] at hc
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨(G.realPath s).property.1 i, hx s hs i⟩,
    ⟨(G.realPath s).property.2 i (), G.trace_le hs.1 le_rfl
      (fun j l ↦ by rw [hstart]; exact hX0)
      (fun a ha ↦ hx a ⟨ha.1, ha.2.trans hs.2⟩) i ()⟩⟩

end
end MindFormal.A617Choice
