import MindFormal.Chapters.Ch20.OmissionTests.LaterRead

set_option linter.style.header false

/-! Actual activity and D4 integrals for the quench/rest phase. The
tail bill uses the carried entering state and the original innovations. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_interval_integrable (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (s t : ℝ) : IntervalIntegrable (fun u ↦ G.x u i) volume s t := by
  have hc := G.state.continuous
  have hx : Continuous (fun u ↦ G.x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  exact hx.intervalIntegrable s t

theorem trace_interval_integrable (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) (s t : ℝ) :
    IntervalIntegrable (fun u ↦ mindTrace (G.state u) i l) volume s t := by
  have hc := G.state.continuous
  have hr : Continuous (fun u ↦ mindTrace (G.state u) i l) := by
    unfold mindTrace
    fun_prop
  exact hr.intervalIntegrable s t

/-- Integrating the actual D4 equation retains both endpoint traces.
Trace coordinates have zero innovation by the original data contract. -/
theorem trace_integral_identity (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    G.data.rate l * (∫ u in s..t, mindTrace (G.state u) i l) =
      G.data.rate l * (∫ u in s..t, G.x u i) +
        mindTrace (G.state s) i l - mindTrace (G.state t) i l := by
  have he := physicalGlobal_increment G (.inr (.inr (.inr (i, l)))) rfl hs hst
  change mindTrace (G.state t) i l - mindTrace (G.state s) i l =
    (∫ u in s..t, G.data.rate l * (G.x u i - mindTrace (G.state u) i l)) +
      (mindTrace (G.driver t.toNNReal) i l - mindTrace (G.driver s.toNNReal) i l) at he
  rw [G.driver_trace, G.driver_trace, sub_self, add_zero,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (activity_interval_integrable G i s t)
      (trace_interval_integrable G i l s t)] at he
  linarith

/-- A finite rest interval's total presence is paid by its total
activity plus its entering trace, not by its largest trace times duration. -/
theorem trace_integral_upper (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (l : Λ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hrate : 0 < G.data.rate l) :
    (∫ u in s..t, mindTrace (G.state u) i l) ≤
      (∫ u in s..t, G.x u i) + mindTrace (G.state s) i l / G.data.rate l := by
  have he := trace_integral_identity G i l hs hst
  have hn := (G.realPath t).property.2 i l
  change 0 ≤ mindTrace (G.state t) i l at hn
  have hd : G.data.rate l * (mindTrace (G.state s) i l / G.data.rate l) =
      mindTrace (G.state s) i l := mul_div_cancel₀ _ hrate.ne'
  nlinarith

/-- Quenching a complete target gives a total activity bill proportional
to inverse activity rate, plus the full raw-noise allowance over the wait. -/
theorem quiet_activity_integral (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {s t X b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hstart : G.x s i ≤ X)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t,
      |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ u ∈ Icc s t, G.target i u = 0) :
    (∫ u in s..t, G.x u i) ≤
      X / G.data.activity.ν * (1 - Real.exp (-G.data.activity.ν * (t - s))) +
        4 * b * (t - s) := by
  let ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have he : Continuous (fun u : ℝ ↦ Real.exp (-ν * (u - s)) * X + 4 * b) := by fun_prop
  have hle : (∫ u in s..t, G.x u i) ≤
      ∫ u in s..t, (Real.exp (-ν * (u - s)) * X + 4 * b) := by
    apply intervalIntegral.integral_mono_on hst (activity_interval_integrable G i s t)
      (he.intervalIntegrable s t)
    intro u hu
    have hb := (omission_activity_read_bounds G i hs hu.1
      (fun z hz ↦ hnoise z ⟨hz.1, hz.2.trans hu.2⟩)
      (fun z hz ↦ by rw [hquiet z ⟨hz.1, hz.2.trans hu.2⟩]; exact ⟨le_rfl, le_rfl⟩)).2
    have hm := referenceActivity_start_mono (ν := ν) (c := 0)
      (t := u - s) hstart
    have hm' : referenceActivity G.data.activity.ν 0 (G.x s i) (u-s) ≤
        Real.exp (-ν*(u-s))*X := by
      simpa [referenceActivity, ν, mul_comm] using hm
    linarith
  have hI : ν * (∫ u in s..t, Real.exp (-ν * (u - s))) =
      1 - Real.exp (-ν * (t - s)) := by
    have hsame : (∫ u in s..t, Real.exp (-ν * (u - s))) =
        ∫ u in s..t, Real.exp (-ν * (t - u)) := by
      calc
        _ = ∫ u in (0:ℝ)..(t-s), Real.exp (-ν*u) := by
          simpa using intervalIntegral.integral_comp_sub_right
            (fun u : ℝ ↦ Real.exp (-ν*u)) (a := s) (b := t) s
        _ = _ := by
          simpa using (intervalIntegral.integral_comp_sub_left
            (fun u : ℝ ↦ Real.exp (-ν*u)) (a := s) (b := t) t).symm
    rw [hsame]
    exact exp_decay_integral ν s t
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-ν * (u - s)) * X)).intervalIntegrable s t)
      intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul] at hle
  have hval : (∫ u in s..t, Real.exp (-ν * (u - s))) =
      (1 - Real.exp (-ν * (t - s))) / ν := (eq_div_iff hν.ne').mpr (by nlinarith)
  rw [hval] at hle
  convert hle using 1
  dsimp only [ν]
  ring

/-- A coarser duration-independent deterministic tail term is often
enough for the strict retained-link budget. -/
theorem quiet_trace_integral (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {s t X b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hX : 0 ≤ X)
    (hstart : G.x s i ≤ X) (hrate : 0 < G.data.rate l)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t,
      |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ u ∈ Icc s t, G.target i u = 0) :
    (∫ u in s..t, mindTrace (G.state u) i l) ≤
      X / G.data.activity.ν + mindTrace (G.state s) i l / G.data.rate l +
        4 * b * (t - s) := by
  have hr := trace_integral_upper G i l hs hst hrate
  have hx := quiet_activity_integral G i hs hst hstart hnoise hquiet
  have hc : 0 ≤ X / G.data.activity.ν := div_nonneg hX G.data.activity.ν_pos.le
  have he : 0 ≤ Real.exp (-G.data.activity.ν * (t - s)) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hc he]

end
end MindFormal.OmissionTests.L84
