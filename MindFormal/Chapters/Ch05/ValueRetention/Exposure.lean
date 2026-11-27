import MindFormal.Run.LocalTraceNoise
import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ValueRetention
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The D4 rate of the complete run's presence, with all trace bands retained. -/
def presenceRate (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  assembledPresenceRate G.data (G.state s) i

theorem presence_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    Continuous (fun s ↦ G.p s i) :=
  presence_path_continuous G.data G.regular G.state G.state.continuous
    (fun s j ↦ (G.realPath s).property.2 j) i

theorem presenceRate_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    Continuous (presenceRate G i) := by
  have hr : Continuous (fun s ↦ mindTrace (G.state s) i) := by
    unfold mindTrace; fun_prop
  have hd : Continuous (fun s ↦ G.data.presenceDerivative (mindTrace (G.state s) i)) := by
    have hreg := extendMindData_regular G.data G.regular
    have heq : (fun s ↦ G.data.presenceDerivative (mindTrace (G.state s) i)) =
        fun s ↦ (extendMindData G.data).presenceDerivative (mindTrace (G.state s) i) := by
      funext s
      simp only [extendMindData, Function.comp_apply]
      congr 1
      funext l
      exact (max_eq_left ((G.realPath s).property.2 i l)).symm
    rw [heq]
    exact hreg.derivative.continuous.comp hr
  unfold presenceRate assembledPresenceRate mindActivity mindTrace
  fun_prop

/-- D4 and the admitted presence derivative give C¹ presence, including time zero.
The derivative identity is a primitive contract for this general physical-data helper;
the StateExperiment adapter below derives it from admission. -/
theorem presence_derivative (G : PhysicalGlobalData N n T Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (i : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ G.p t i) (presenceRate G i s) (Ici 0) s :=
  physicalGlobal_presence_derivative G hc s hs i

/-- Signed F1.3 loss. No nonnegative loss assumption is made. -/
def loss (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) (s : ℝ) : ℝ :=
  G.data.η m * G.p s i * (G.p s i / G.data.τ a - presenceRate G i s)

def exposure (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, loss G i m a s

theorem loss_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) :
    Continuous (loss G i m a) := by
  have hp := presence_continuous G i
  have hd := presenceRate_continuous G i
  unfold loss; fun_prop

/-- F1.4's squared-presence and endpoint correction, retaining the signed loss. -/
theorem exposure_endpoint (G : PhysicalGlobalData N n T Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (i : Fin N) (m : Fin n) (a : T) {t : ℝ} (ht : 0 ≤ t) :
    exposure G i m a t = G.data.η m / G.data.τ a *
      (∫ s in (0 : ℝ)..t, G.p s i ^ 2) -
      G.data.η m / 2 * (G.p t i ^ 2 - G.p 0 i ^ 2) := by
  have hp := presence_continuous G i
  have hd := presenceRate_continuous G i
  have hi : (∫ s in (0 : ℝ)..t, 2 * G.p s i * presenceRate G i s) =
      G.p t i ^ 2 - G.p 0 i ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hp.pow 2).continuousOn
    · intro s hs
      convert ((presence_derivative G hc i hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)).pow 2 using 1
      ring
    · exact (by fun_prop : Continuous (fun s ↦ 2 * G.p s i * presenceRate G i s)).intervalIntegrable _ _
  have hid : (fun s ↦ loss G i m a s) = fun s ↦
      G.data.η m / G.data.τ a * G.p s i ^ 2 -
        G.data.η m / 2 * (2 * G.p s i * presenceRate G i s) := by
    funext s; unfold loss; ring
  have h1 : IntervalIntegrable (fun s ↦ G.data.η m / G.data.τ a * G.p s i ^ 2) volume 0 t :=
    ((hp.pow 2).const_mul _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s ↦ G.data.η m / 2 * (2 * G.p s i * presenceRate G i s)) volume 0 t :=
    (by fun_prop : Continuous (fun s ↦ G.data.η m / 2 * (2 * G.p s i * presenceRate G i s))).intervalIntegrable _ _
  unfold exposure
  rw [hid, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi]

/-- The source's forward signed integrating factor. -/
def factor (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) (t : ℝ) : ℝ :=
  Real.exp (exposure G i m a t)

theorem factor_derivative (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (m : Fin n) (a : T) (t : ℝ) :
    HasDerivAt (factor G i m a) (loss G i m a t * factor G i m a t) t := by
  have hc := loss_continuous G i m a
  have he := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).exp
  unfold factor exposure
  convert he using 1
  ring

/-- Complete forecast contribution of every other content. -/
def otherForecast (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    (presenceRate G j s - G.p s j / G.data.τ a) * mindValue (G.state s) j m a

def forcing (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n) (a : T) (s : ℝ) : ℝ :=
  G.data.η m * G.p s i * (G.data.reward (G.input s) m + otherForecast G i m a s)

/-- F1.3--4 on the componentwise identity-response subclass: the original complete
III drift is forcing minus the signed exposure loss. Nonzero received delivery,
every other content, moving state and all value horizons are retained. -/
theorem identity_drift (G : PhysicalGlobalData N n T Λ)
    (hresponse : ∀ z, G.data.response z = z)
    (i : Fin N) (m : Fin n) (a : T) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (i,m,a)))) =
      forcing G i m a s - loss G i m a s * mindValue (G.state s) i m a := by
  classical
  have he := Finset.sum_erase_add Finset.univ
    (fun j ↦ (presenceRate G j s - G.p s j / G.data.τ a) * mindValue (G.state s) j m a)
    (Finset.mem_univ i)
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hresponse,
    assembledResidual]
  change G.data.presence (mindTrace (G.state s) i) * G.data.η m *
    (G.data.reward (G.input s) m + ∑ j, (presenceRate G j s - G.p s j / G.data.τ a) *
      mindValue (G.state s) j m a) = _
  rw [← he]
  unfold forcing loss otherForecast PhysicalGlobalData.p PhysicalGlobalData.r
  ring

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- Source presence regularity is derived from the original instance's admission;
no new differentiability or bounded-factor premise is imposed. -/
theorem own_presence_derivative (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (i : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    let G := E.own.data.toPhysicalNoiseData.globalData ω
    HasDerivWithinAt (fun t ↦ G.p t i) (presenceRate G i s) (Ici 0) s := by
  apply presence_derivative _ _ i hs
  intro r hr
  exact canonicalPresence_hasFDeriv E.mind.drift E.admission.presence_differentiable r hr

/-- The complete-run exposure endpoint identity under the admitted D4 presence law. -/
theorem own_exposure_endpoint (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (i : Fin N) (m : Fin n) (a : T) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.own.data.toPhysicalNoiseData.globalData ω
    exposure G i m a t = G.data.η m / G.data.τ a *
      (∫ s in (0 : ℝ)..t, G.p s i ^ 2) -
      G.data.η m / 2 * (G.p t i ^ 2 - G.p 0 i ^ 2) := by
  apply exposure_endpoint _ _ i m a ht
  intro r hr
  exact canonicalPresence_hasFDeriv E.mind.drift E.admission.presence_differentiable r hr

end
end MindFormal.ValueRetention
