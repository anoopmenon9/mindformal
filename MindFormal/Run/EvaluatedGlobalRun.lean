import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Run.Interfaces
import MindFormal.Equations.CanonicalPresence
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: actual global activity coordinates. -/
def PhysicalGlobalData.x (G : PhysicalGlobalData N n T Λ) (t : ℝ) := mindActivity (G.state t)
/-- 02.12: actual global signed relation coordinates. -/
def PhysicalGlobalData.W (G : PhysicalGlobalData N n T Λ) (t : ℝ) := mindRelation (G.state t)
/-- 02.12: actual global signed value coordinates, including all horizons. -/
def PhysicalGlobalData.v (G : PhysicalGlobalData N n T Λ) (t : ℝ) := mindValue (G.state t)
/-- 02.12: actual global nonnegative trace coordinates. -/
def PhysicalGlobalData.r (G : PhysicalGlobalData N n T Λ) (t : ℝ) := mindTrace (G.state t)
/-- 02.12: drive evaluated at the actual own-history input, native focus and values. -/
def PhysicalGlobalData.e (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) :=
  G.data.drive (G.input t i) (G.pulse t i) (G.v t i)
/-- 02.12: residue evaluated on the actual global traces. -/
def PhysicalGlobalData.residue (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) :=
  G.data.residue (G.r t i)
/-- 02.12: complete transformed input, including every self and competing row. -/
def PhysicalGlobalData.J (G : PhysicalGlobalData N n T Λ) (t : ℝ) :=
  assembledInputs G.data (G.input t) (G.pulse t) (G.state t)
/-- 02.12: presence evaluated on the actual global traces. -/
def PhysicalGlobalData.p (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) :=
  G.data.presence (G.r t i)
/-- 02.12: the assembled presence derivative, identified with the actual derivative below. -/
def PhysicalGlobalData.dp (G : PhysicalGlobalData N n T Λ) (t : ℝ) :=
  assembledPresenceRate G.data (G.state t)
/-- 02.12: actual reward from the same strict-past world input. -/
def PhysicalGlobalData.reward (G : PhysicalGlobalData N n T Λ) (t : ℝ) :=
  G.data.reward (G.input t)
/-- 02.12: bounded gain evaluated on absolute values of ALL residual entries. -/
def PhysicalGlobalData.gain (G : PhysicalGlobalData N n T Λ) (t : ℝ) :=
  G.data.gain (fun a b ↦ |assembledResidual G.data (G.input t) (G.state t) a b|)

/-- 02.12: the physical read extended by positive part solely to match the
real-argument CompleteRun interface. The constructed activity is nonnegative. -/
def physicalReadReal (f : C(NativeReadState n T, ℝ)) (x : ℝ) (v : Fin n → T → ℝ) : ℝ :=
  f ⟨(max x 0, v), le_max_right _ _⟩

omit [Fintype T] [Fintype Λ] in
/-- 02.12, physical read identification: positive-part
extension agrees exactly with the supplied physical Y or O on every actual
physical state. No outside-domain regularity or change of native scores is used. -/
theorem physicalReadReal_eq (f : C(NativeReadState n T, ℝ))
    (s : PhysicalState N n T Λ) (i : Fin N) :
    physicalReadReal f (mindActivity s.val i) (mindValue s.val i) =
      f (physicalReadState i s) := by
  unfold physicalReadReal
  congr 1
  apply Subtype.ext
  exact Prod.ext (max_eq_left (s.property.1 i)) rfl

/-- 02.12: native pulse congruence for equal full guard and score maps,
identical horizon and pause, with finite labels. Fixed-priority event uniqueness
proves equality; no pulse-equality premise is supplied. Used by the evaluated
IV adapter to identify physical-domain read extensions. -/
theorem native_focus_pulse_congr {N : ℕ} {g f v w : ℝ → Fin N → ℝ} {H pause : ℝ}
    (left : NativeSchedule g v H pause) (right : NativeSchedule f w H pause)
    (hg : g = f) (hv : v = w) (t : ℝ) (i : Fin N) :
    nativeFocusPulse left t i = nativeFocusPulse right t i := by
  subst f w
  exact native_focus_pulse_unique left right t i

/-- 02.12, native focus field for the evaluated arrays:
primitive PhysicalGlobalData give continuous actual minimum guards, and the
constructed own pulse is the native pulse on every finite horizon. The IV
read extension is identified with the physical read by physicalReadReal_eq. -/
theorem evaluatedGlobal_native_focus (G : PhysicalGlobalData N n T Λ) :
    ∃ hc : ∀ i, ContinuousOn
      (fun t ↦ min (G.x t i - G.reads.awarenessBar)
        (physicalReadReal G.reads.attention (G.x t i) (G.v t i) - G.reads.attentionBar)) (Ici 0),
      ∀ H, 0 ≤ H → ∀ t ∈ Icc 0 H, ∀ i, G.pulse t i =
        nativeFocusPulse (nativeScheduleOfPaths
          (fun t i ↦ min (G.x t i - G.reads.awarenessBar)
            (physicalReadReal G.reads.attention (G.x t i) (G.v t i) - G.reads.attentionBar))
          (fun t i ↦ physicalReadReal G.reads.attention (G.x t i) (G.v t i))
          H (G.pause true) (G.pause_pos true) hc) t i := by
  have hg : (fun t i ↦ min (G.x t i - G.reads.awarenessBar)
      (physicalReadReal G.reads.attention (G.x t i) (G.v t i) - G.reads.attentionBar)) =
      (fun t ↦ G.reads.guards true (G.realPath t)) := by
    funext t i
    rw [show physicalReadReal G.reads.attention (G.x t i) (G.v t i) =
      G.reads.attention (physicalReadState i (G.realPath t)) from physicalReadReal_eq _ _ _]
    rfl
  have hs : (fun t i ↦ physicalReadReal G.reads.attention (G.x t i) (G.v t i)) =
      (fun t ↦ G.reads.scores true (G.realPath t)) := by
    funext t i
    exact physicalReadReal_eq _ _ _
  have hgp (t : ℝ) (i : Fin N) := congrFun (congrFun hg t) i
  have hc : ∀ i, ContinuousOn
      (fun t ↦ min (G.x t i - G.reads.awarenessBar)
        (physicalReadReal G.reads.attention (G.x t i) (G.v t i) -
          G.reads.attentionBar)) (Ici 0) := by
    intro i
    have he := funext (fun t ↦ hgp t i)
    rw [he]
    exact ((continuous_apply i).comp
      ((G.reads.guards true).continuous.comp G.realPath.continuous)).continuousOn
  refine ⟨hc, ?_⟩
  intro H _ t ht i
  exact (physicalGlobal_native_focus_field G H t ht i).trans
    (native_focus_pulse_congr _ _ hg.symm hs.symm t i)


/-- 02.12, native action field for evaluated arrays:
positive action pause and continuity of the masked actual output guard
follow from primitive physical read continuity and global path continuity.
This is exactly CompleteRun.native_action; records and stopping are stronger
separate conclusions already proved for the same constructed path. -/
theorem evaluatedGlobal_native_action (G : PhysicalGlobalData N n T Λ) :
    0 < G.pause false ∧ ∀ i, ContinuousOn
      (fun t ↦ if G.reads.outputs i then
        physicalReadReal G.reads.output (G.x t i) (G.v t i) - G.reads.actionBar else -1)
      (Ici 0) := by
  have he (t : ℝ) (i : Fin N) :
      physicalReadReal G.reads.output (G.x t i) (G.v t i) =
        G.reads.output (physicalReadState i (G.realPath t)) := physicalReadReal_eq _ _ _
  simp only [he]
  exact physicalGlobal_native_action_field G

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: CompleteRun instantiated with ALL explicitly evaluated global
arrays, the supplied noise driver, the actual minimal push, and
the physical IV/V reads. This definition is a proposition, not a certificate
or a hypothesis: the theorem below constructs its seven fields. -/
def PhysicalNoiseData.EvaluatedCompleteRun (S : PhysicalNoiseData Ω N n T Λ J 𝒩) : Prop :=
  CompleteRun N S.μ S.data.activity.ν S.data.activity.σ S.data.activity.g S.data.β
    S.reads.awarenessBar S.reads.attentionBar (S.pause true) S.reads.actionBar (S.pause false)
    S.reads.outputs S.data.drive S.data.residue
    (fun δ ↦ S.data.gain (fun a b ↦ |δ a b|))
    (physicalReadReal S.reads.attention) (physicalReadReal S.reads.output)
    (fun z ↦ (S.globalData z).input) (fun z ↦ (S.globalData z).pulse)
    S.data.η S.data.τ S.data.rate S.data.transform.ψ S.data.presence S.data.response
    (fun z ↦ (S.globalData z).x) (fun z ↦ (S.globalData z).W)
    (fun z ↦ (S.globalData z).v) (fun z ↦ (S.globalData z).r)
    (fun z ↦ (S.globalData z).e) (fun z ↦ (S.globalData z).residue)
    (fun z ↦ (S.globalData z).J) (fun z ↦ (S.globalData z).p)
    (fun z ↦ (S.globalData z).dp) (fun z ↦ (S.globalData z).gain)
    (fun z ↦ (S.globalData z).reward)
    (fun z t ↦ mindActivity (S.driver.path t.toNNReal z))
    (fun z ↦ (S.globalData z).realPush)
    (fun z t ↦ mindRelation (S.driver.path t.toNNReal z))
    (fun z t ↦ mindValue (S.driver.path t.toNNReal z))

/-- 02.12, evaluated run adapter: under precisely the
primitive PhysicalNoiseData hypotheses and a valid presence derivative
identity, all seven CompleteRun fields are constructed. Input/pulse/coefficients
are the explicit evaluated arrays above; innovations are the SUPPLIED original
noise driver. CanonicalPresence derives the sole identity for the final
completeRun_constantAmplitude theorem, where it is not an extra hypothesis.
This adapter assumes no equation, native rule, regulator or constructed solution. -/
theorem physicalBrownian_evaluatedCompleteRun (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.data.presence
      (presenceDifferential S.data r) {r | 0 ≤ r} r) :
    S.EvaluatedCompleteRun := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [physicalBrownian_global_identification S] with z hz
    let G := S.globalData z
    intro t ht
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun i ↦ physicalGlobal_presence_derivative G hc t ht i, ?_, ?_, ?_,
      fun i l ↦ physicalGlobal_trace_derivative G t ht i l⟩
    · intro i
      have he := physicalGlobal_coordinate_equation G t ht (.inr (.inl i))
      rw [hz.1] at he
      exact he
    · intro i j
      have he := physicalGlobal_coordinate_equation G t ht (.inl (i,j))
      rw [hz.1] at he
      dsimp only at he
      rw [add_zero] at he
      change G.W t i j = G.W 0 i j + _ + _
      rw [show G.W t i j = G.W 0 i j +
          (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
            (.inl (i,j))) + mindRelation (S.driver.path t.toNNReal z) i j
        from he]
      congr 2
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [assembledDrift, PhysicalGlobalData.gain, PhysicalGlobalData.p,
        PhysicalGlobalData.x, PhysicalGlobalData.W, PhysicalGlobalData.v,
        PhysicalGlobalData.r, PhysicalGlobalData.e]
      exact mul_comm _ _
    · intro i b a
      have he := physicalGlobal_coordinate_equation G t ht (.inr (.inr (.inl (i,b,a))))
      rw [hz.1] at he
      dsimp only at he
      rw [add_zero] at he
      exact he
  · exact Filter.Eventually.of_forall fun z ↦ (physicalGlobal_coordinate_fields (S.globalData z)).1
  · exact Filter.Eventually.of_forall fun z ↦ (physicalGlobal_coordinate_fields (S.globalData z)).2
  · filter_upwards [S.driver.zero] with z hz
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [Real.toNNReal_zero, hz] <;> rfl
  · exact Filter.Eventually.of_forall fun z ↦ physicalGlobal_reflection_field (S.globalData z)
  · exact ⟨S.pause_pos true, Filter.Eventually.of_forall fun z ↦
      evaluatedGlobal_native_focus (S.globalData z)⟩
  · exact ⟨S.pause_pos false, Filter.Eventually.of_forall fun z ↦
      (evaluatedGlobal_native_action (S.globalData z)).2⟩

end
end MindFormal
