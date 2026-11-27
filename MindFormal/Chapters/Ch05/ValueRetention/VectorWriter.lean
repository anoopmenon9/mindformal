import MindFormal.Run.NativeWriterKernel
import MindFormal.Run.OwnRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ValueRetention
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The full vector response to the complete mind's signed surprise. -/
def responseAt (G : PhysicalGlobalData N n T Λ) (a : T) (s : ℝ) : Fin n → ℝ :=
  G.data.response (assembledResidual G.data (G.input s) (G.state s) a)

/-- Accumulated original value innovation on any phase, including both endpoints. -/
def valueNoise (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T)
    (s t : ℝ) : ℝ :=
  G.driver t.toNNReal (.inr (.inr (.inl (i,m,a)))) -
    G.driver s.toNNReal (.inr (.inr (.inl (i,m,a))))

/-- No event/detail label occurs in the value drift; the whole response is common. -/
theorem value_drift (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (i,m,a)))) =
      G.data.η m * (G.p s i * responseAt G a s m) := by
  change G.p s i * G.data.η m * responseAt G a s m = _
  ring

/-- The original III writer is integrable on each finite phase. -/
theorem value_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u ↦ G.data.η m * (G.p u i * responseAt G a u m)) volume s t := by
  simpa only [value_drift] using
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i,m,a)))) hs hst

/-- F1.1 on any interval, every component and every value horizon, for arbitrary
response shape. The actual input, all contents and the complete native history remain. -/
theorem value_increment (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    mindValue (G.state t) i m a - mindValue (G.state s) i m a =
      G.data.η m * (∫ u in s..t, G.p u i * responseAt G a u m) + valueNoise G i m a s t := by
  have h := physicalGlobal_increment G (.inr (.inr (.inl (i,m,a)))) rfl hs hst
  simp only [value_drift, intervalIntegral.integral_const_mul] at h
  exact h

/-- Local continuity of the extended response map, used only to derive integrability. -/
theorem extended_response_continuous (G : PhysicalGlobalData N n T Λ) (a : T) :
    Continuous (fun z : (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
      G.data.response (assembledResidual (extendMindData G.data) z.1 z.2 a)) := by
  have hr := extendMindData_regular G.data G.regular
  have hrew := hr.reward.continuous
  have hp := hr.presence.continuous
  have hd := hr.derivative.continuous
  apply G.regular.response.continuous.comp
  apply continuous_pi
  intro m
  unfold assembledResidual assembledPresenceRate
  apply Continuous.add
  · exact (continuous_apply m).comp (hrew.comp continuous_fst)
  · apply continuous_finsetSum
    intro j _
    apply Continuous.mul
    · apply Continuous.sub
      · apply continuous_finsetSum
        intro l _
        apply Continuous.mul
        · apply Continuous.mul
          · exact (continuous_apply l).comp (hd.comp (continuous_pi (fun l ↦
              (continuous_apply _).comp continuous_snd)))
          · exact continuous_const
        · exact ((continuous_apply _).comp continuous_snd).sub
            ((continuous_apply _).comp continuous_snd)
      · exact (hp.comp (continuous_pi (fun l ↦
          (continuous_apply _).comp continuous_snd))).div_const _
    · exact (continuous_apply _).comp continuous_snd

/-- Response integrability follows from the bounded strict-past input and compact
continuous state image. No response or desired-value bound is an extra premise. -/
theorem response_integrable (G : PhysicalGlobalData N n T Λ) (m : Fin n) (a : T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u ↦ responseAt G a u m) volume s t := by
  let D := G.toFinite ⟨t, hs.trans hst⟩
  let u := D.world.input (D.coupledHistory false).val
  let Φ := fun z : (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
    G.data.response (assembledResidual (extendMindData G.data) z.1 z.2 a) m
  have hΦ : Continuous Φ := (continuous_apply m).comp (extended_response_continuous G a)
  have hu : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  obtain ⟨U, _, hU⟩ := D.world.bounded _ (D.coupledHistory false).property
  let K := Metric.closedBall (0 : Fin N → ℝ) U ×ˢ ((G.state : ℝ → MindState (Fin N) n T Λ) '' Icc s t)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_Icc.image G.state.continuous)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  have hint : IntervalIntegrable (fun x ↦ Φ (u x, G.state x)) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    apply Integrable.of_bound
      (hΦ.measurable.comp (hu.prodMk G.state.continuous.measurable)).aestronglyMeasurable.restrict B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    apply hB
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h := hU x ⟨hs.trans hx.1, hx.2⟩
      simpa only [u, PhysicalWorld.input, max_eq_left (hs.trans hx.1)] using h
    · exact mem_image_of_mem _ hx
  apply hint.congr
  intro x hx
  rw [uIoc_of_le hst] at hx
  have hx0 : 0 ≤ x := hs.trans hx.1.le
  have hxu : G.input x = u x := physicalGlobal_input_eq G ⟨t, hs.trans hst⟩ x ⟨hx0, hx.2⟩
  have hun : 0 ≤ u x := by
    simpa only [u, PhysicalWorld.input, max_eq_left hx0] using
      D.world.nonnegative _ (D.coupledHistory false).property x ⟨hx0, hx.2⟩
  dsimp only [Φ, responseAt]
  rw [extendMindData_residual_eq G.data (u x) (G.state x) hun
    (fun i ↦ (G.realPath x).property.2 i), hxu]

/-- Exact contrast form before any proportionality assumption. -/
theorem contrast_increment (G : PhysicalGlobalData N n T Λ) (d o : Fin N)
    (m : Fin n) (a : T) (ell : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (mindValue (G.state t) d m a - ell * mindValue (G.state t) o m a) -
      (mindValue (G.state s) d m a - ell * mindValue (G.state s) o m a) =
      G.data.η m * (∫ u in s..t, (G.p u d - ell * G.p u o) * responseAt G a u m) +
        (valueNoise G d m a s t - ell * valueNoise G o m a s t) := by
  have hd := value_increment G d m a hs hst
  have ho := value_increment G o m a hs hst
  have hi (i : Fin N) : IntervalIntegrable (fun u ↦ G.p u i * responseAt G a u m) volume s t :=
    (response_integrable G m a hs hst).continuousOn_mul
      (presence_path_continuous G.data G.regular G.state G.state.continuous
        (fun u j ↦ (G.realPath u).property.2 j) i).continuousOn
  have he : (∫ u in s..t, (G.p u d - ell * G.p u o) * responseAt G a u m) =
      (∫ u in s..t, G.p u d * responseAt G a u m) -
        ell * (∫ u in s..t, G.p u o * responseAt G a u m) := by
    simp_rw [sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub (hi d) ((hi o).const_mul ell),
      intervalIntegral.integral_const_mul]
  rw [he]
  linear_combination hd - ell * ho

/-- F1.2: exact proportional presence cancels the complete III drift, leaving
both original innovations. No linearity of the response is required. -/
theorem proportional_increment (G : PhysicalGlobalData N n T Λ) (d o : Fin N)
    (m : Fin n) (a : T) (ell : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ u ∈ Icc s t, G.p u d = ell * G.p u o) :
    (mindValue (G.state t) d m a - ell * mindValue (G.state t) o m a) -
      (mindValue (G.state s) d m a - ell * mindValue (G.state s) o m a) =
        valueNoise G d m a s t - ell * valueNoise G o m a s t := by
  rw [contrast_increment G d o m a ell hs hst]
  have hz : (∫ u in s..t, (G.p u d - ell * G.p u o) * responseAt G a u m) = 0 := by
    calc
      _ = ∫ u in s..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hst] at hu
        dsimp only
        rw [hp u hu, sub_self, zero_mul]
      _ = 0 := by simp
  rw [hz, mul_zero, zero_add]

/-- Printed approximate-proportion error, with the signed full vector response
inside its componentwise absolute value. -/
theorem approximate_increment (G : PhysicalGlobalData N n T Λ) (d o : Fin N)
    (m : Fin n) (a : T) (ell eps : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hη : 0 ≤ G.data.η m)
    (hp : ∀ u ∈ Icc s t, |G.p u d - ell * G.p u o| ≤ eps) :
    |(mindValue (G.state t) d m a - ell * mindValue (G.state t) o m a) -
      (mindValue (G.state s) d m a - ell * mindValue (G.state s) o m a) -
        (valueNoise G d m a s t - ell * valueNoise G o m a s t)| ≤
      G.data.η m * (∫ u in s..t, eps * |responseAt G a u m|) := by
  rw [contrast_increment G d o m a ell hs hst, add_sub_cancel_right, abs_mul, abs_of_nonneg hη]
  apply mul_le_mul_of_nonneg_left _ hη
  apply (intervalIntegral.abs_integral_le_integral_abs hst).trans
  have hc : Continuous (fun u ↦ G.p u d - ell * G.p u o) := by
    have hp i := presence_path_continuous G.data G.regular G.state G.state.continuous
      (fun u j ↦ (G.realPath u).property.2 j) i
    exact (hp d).sub ((hp o).const_mul ell)
  apply intervalIntegral.integral_mono_on hst
    (((response_integrable G m a hs hst).continuousOn_mul hc.continuousOn).abs)
    ((response_integrable G m a hs hst).abs.const_mul eps)
  intro u hu
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hp u hu) (abs_nonneg _)

end
end MindFormal.ValueRetention
