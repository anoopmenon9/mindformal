import MindFormal.Run.OwnNoiseToolkit.NativeLossIntegral
import MindFormal.Chapters.Ch05.ValueRetention.Exposure
import MindFormal.Chapters.Ch05.ValueRetention.VectorNative
set_option linter.style.header false

/-! F1's signed native integrating factor for every value component and
horizon. The whole other-content forecast and original innovations remain. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem constructed_presenceRate_progressive
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) :
    Progressive S.filtration (fun t ω ↦ presenceRate (S.globalData ω) i t) := by
  intro H
  have hs := (constructed_state_progressive S H).measurable
  have hd := (extendMindData_regular S.data S.regular).derivative.continuous
  have hc : Continuous (fun x : MindState (Fin N) n T Λ ↦
      assembledPresenceRate (extendMindData S.data) x i) := by
    have hr : Continuous (fun x : MindState (Fin N) n T Λ ↦ mindTrace x i) := by
      unfold mindTrace
      fun_prop
    have hder := hd.comp hr
    unfold assembledPresenceRate mindActivity mindTrace
    fun_prop
  have hm := by
    let : MeasurableSpace Ω := S.filtration H
    exact (hc.measurable.comp hs).stronglyMeasurable
  convert hm using 1
  funext p
  change assembledPresenceRate S.data ((S.globalData p.2).state p.1.val) i = _
  have htr := positiveVector_properties.2.2.2 _
    (((S.globalData p.2).realPath (p.1.val : ℝ)).property.2 i)
  change positiveVector (mindTrace ((S.globalData p.2).state p.1.val) i) =
    mindTrace ((S.globalData p.2).state p.1.val) i at htr
  simp only [assembledPresenceRate, extendMindData, Function.comp_apply, htr]

/-- The actual signed F1.3 loss. Its regularity is proved from admission;
this adds no loss, factor, loading or desired-value bound. -/
def nativeLoss (E : StateExperiment Ω N n T Λ J) (i : Fin N) (m : Fin n) (a : T) :
    E.NativeLoss where
  coefficient := fun t ω ↦ loss (E.supportHistory ω) i m a t
  progressive := by
    intro H
    have hp := constructed_presence_progressive E.own.data.toPhysicalNoiseData i H
    have hd := constructed_presenceRate_progressive E.own.data.toPhysicalNoiseData i H
    let : MeasurableSpace Ω := E.ground.filtration H
    exact (stronglyMeasurable_const.mul hp).mul ((hp.div stronglyMeasurable_const).sub hd)
  integrable := fun ω ↦ (loss_continuous (E.supportHistory ω) i m a).intervalIntegrable _ _

def valueFunctional (i : Fin N) (m : Fin n) (a : T)
    (q : CoordinateIndex (Fin N) n T Λ) : ℝ := by
  classical
  exact if q = .inr (.inr (.inl (i,m,a))) then 1 else 0

theorem linearNoise_value (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) (t : ℝ≥0) (ω : Ω) :
    E.linearNoise (valueFunctional i m a) t ω =
      E.ownPath t ω (.inr (.inr (.inl (i,m,a)))) := by
  classical
  simp only [StateExperiment.linearNoise, valueFunctional, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (.inr (.inr (.inl (i,m,a))))] <;> simp_all

theorem valueNoise_native (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ,
      E.linearNoise (valueFunctional i m a) t.toNNReal ω =
        valueNoise (E.supportHistory ω) i m a 0 t := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    E.ownDriver.zero] with ω hω hz t
  have hz' : E.ownPath 0 ω (.inr (.inr (.inl (i,m,a)))) = 0 := congrFun hz _
  simp only [linearNoise_value, valueNoise, E.own_driver_eq hω,
    Real.toNNReal_zero, hz', sub_zero]

def valueIto (E : StateExperiment Ω N n T Λ J) (i : Fin N) (m : Fin n) (a : T) :
    ℝ≥0 → Ω → ℝ := (nativeLoss E i m a).integral (valueFunctional i m a)

theorem valueIto_parts (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      valueIto E i m a t ω =
        factor (E.supportHistory ω) i m a t * valueNoise (E.supportHistory ω) i m a 0 t -
          ∫ s in (0 : ℝ)..(t : ℝ), valueNoise (E.supportHistory ω) i m a 0 s *
            (loss (E.supportHistory ω) i m a s * factor (E.supportHistory ω) i m a s) := by
  filter_upwards [(nativeLoss E i m a).integral_parts (valueFunctional i m a),
    valueNoise_native E i m a] with ω hp hn t ht
  have h := hp t ht
  rw [show E.linearNoise (valueFunctional i m a) t ω =
    valueNoise (E.supportHistory ω) i m a 0 t by simpa only [Real.toNNReal_coe] using hn t] at h
  simp_rw [hn] at h
  exact h

/-- Identity response changes the exact drift decomposition, not the native
state, input, gain, attention, action, or original innovations. -/
theorem forcing_integrable (G : PhysicalGlobalData N n T Λ)
    (hresponse : ∀ z, G.data.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (forcing G i m a) volume 0 t := by
  have hc : Continuous (fun s ↦ mindValue (G.state s) i m a) := by
    unfold mindValue
    fun_prop
  have h := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (i,m,a)))) le_rfl ht).add
      ((loss_continuous G i m a).intervalIntegrable 0 t |>.mul_continuousOn hc.continuousOn)
  apply h.congr
  intro s _
  dsimp only
  rw [identity_drift G hresponse]
  ring

/-- Deterministic forward-factor form of F1.4 on the original continuous
path, before identification with the constructed stochastic integral. -/
theorem value_forward_parts (G : PhysicalGlobalData N n T Λ)
    (hresponse : ∀ z, G.data.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) :
    mindValue (G.state t) i m a = Real.exp (-exposure G i m a t) *
      (mindValue (G.state 0) i m a +
        (∫ s in (0 : ℝ)..t, factor G i m a s * forcing G i m a s) +
        (factor G i m a t * valueNoise G i m a 0 t -
          ∫ s in (0 : ℝ)..t, valueNoise G i m a 0 s *
            (loss G i m a s * factor G i m a s))) := by
  have h := linear_variation (W0 := mindValue (G.state 0) i m a) ht
    (fun s ↦ mindValue (G.state s) i m a) (valueNoise G i m a 0)
    (loss G i m a) (forcing G i m a)
    ((loss_continuous G i m a).intervalIntegrable 0 t)
    (forcing_integrable G hresponse i m a ht)
    (by unfold mindValue; fun_prop) (by unfold valueNoise; fun_prop) (by
      intro s hs
      have he := physicalGlobal_increment G (.inr (.inr (.inl (i,m,a)))) rfl le_rfl hs.1
      simp_rw [identity_drift G hresponse] at he
      change mindValue (G.state s) i m a - mindValue (G.state 0) i m a =
        (∫ u in (0 : ℝ)..s, forcing G i m a u - loss G i m a u *
          mindValue (G.state u) i m a) + valueNoise G i m a 0 s at he
      linarith)
  change mindValue (G.state t) i m a = Real.exp (-exposure G i m a t) *
    (mindValue (G.state 0) i m a +
      (∫ s in (0 : ℝ)..t, factor G i m a s * forcing G i m a s) +
      (factor G i m a t * valueNoise G i m a 0 t -
        ∫ s in (0 : ℝ)..t, factor G i m a s * loss G i m a s *
          valueNoise G i m a 0 s)) at h
  have he : (∫ s in (0 : ℝ)..t, factor G i m a s * loss G i m a s *
      valueNoise G i m a 0 s) = ∫ s in (0 : ℝ)..t,
      valueNoise G i m a 0 s * (loss G i m a s * factor G i m a s) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring
  rwa [he] at h

/-- F1.4 with the genuinely constructed adapted integral of the original
value innovation. Every time on the finite run shares one null exception. -/
theorem value_native_solution (E : StateExperiment Ω N n T Λ J)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      ownValue E ω i m a t = Real.exp (-exposure (E.supportHistory ω) i m a t) *
        (ownValue E ω i m a 0 +
          (∫ s in (0 : ℝ)..(t : ℝ), factor (E.supportHistory ω) i m a s *
            forcing (E.supportHistory ω) i m a s) + valueIto E i m a t ω) := by
  filter_upwards [valueIto_parts E i m a] with ω hp t ht
  rw [hp t ht]
  exact value_forward_parts _ hresponse i m a t.coe_nonneg

end
end MindFormal.ValueRetention
