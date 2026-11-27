import MindFormal.Tools.ConditionalNewsChain.Tables
import MindFormal.Tools.ConditionalNewsChain.Endpoint
import MindFormal.Tools.ConditionalNewsChain.Dynamics
import MindFormal.Chapters.Ch12.CalibrationScale.Residual
import MindFormal.Chapters.Ch12.Writers
set_option linter.style.header false

/-! Latest-news world information and the separate, unchanged native writer
and activity conditions. All native quantities refer to the actual run. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

abbrev nativeSupport (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  assembledInputs E.mind.drift ((E.supportHistory ω).input t)
    ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t)

structure NewsConditions (E : StateExperiment Ω N n T Λ J) (Q : JointTable A B I)
    (a : A) (b : B) : Prop where
  reduction : ∀ i, Q.posterior a b i = Q.latest b i
  normalized : ∀ i, Q.prior a i * Q.likelihood a b i /
    (∑ k, Q.prior a k * Q.likelihood a b k) = Q.latest b i
  marginals : ∀ i, Q.marginal i = ∑ c, Q.latestFrequency c * Q.latest c i
  unit_table : ∑ i, Q.latest b i = 1
  activity_condition : ∀ (ω : Ω) (t χ : ℝ), 0 < χ → ∀ label : I → Fin N,
    (∀ i, (E.supportHistory ω).x t (label i) / χ = Q.posterior a b i) ↔
      ∀ i, (E.supportHistory ω).x t (label i) = χ * Q.latest b i
  settled_condition : ∀ (ω : Ω) (t χ : ℝ), 0 < χ → ∀ (label : I → Fin N) i,
    normalizedTarget E.mind.activity.σ E.mind.activity.g (nativeSupport E ω t) (label i) / χ =
      Q.posterior a b i ↔
      if Q.latest b i = 0 then
        nativeSupport E ω t (label i) / pool E.mind.activity.σ (nativeSupport E ω t) ≤
          E.mind.activity.g
      else nativeSupport E ω t (label i) / pool E.mind.activity.σ (nativeSupport E ω t) =
        E.mind.activity.g + χ * Q.latest b i

theorem news_conditions (E : StateExperiment Ω N n T Λ J) (Q : JointTable A B I)
    (h : Q.LatestSufficient) (a : A) (b : B) (hab : 0 < Q.cell a b) :
    NewsConditions E Q a b := by
  refine ⟨h a b hab, ?_, Q.total_probability,
    Q.latest_sum b (lt_of_lt_of_le hab (Q.cell_le_latestFrequency a b)), ?_, ?_⟩
  · intro i
    exact (Q.sufficient_reduction h a b hab i).2.1
  · intro ω t χ hχ label
    simp_rw [h a b hab]
    exact SupportRead.calibration_iff hχ _ _
  · intro ω t χ hχ label i
    rw [h a b hab i]
    exact SupportRead.settled_calibration_iff hχ
      (div_nonneg (Q.latestMass_nonneg b i)
        (le_trans (Finset.sum_nonneg fun i _ ↦ Q.nonneg a b i)
          (Q.cell_le_latestFrequency a b))) _ _

/-- Output identities for the complete native mechanism. No posterior is
installed into an entering state, II or III by the world sufficiency premise. -/
structure ContinuingMechanism (E : StateExperiment Ω N n T Λ J) : Prop where
  row : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → ∀ i j,
    let G := E.supportHistory ω
    G.W t i j - G.W 0 i j =
      (∫ s in (0 : ℝ)..t, currentGain G.data (G.input s) (G.state s) *
        (G.p s j * ((1 - G.data.β) * G.e s i + G.data.β * G.x s i) -
          ((1 - G.data.β) * G.p s j * (∑ l, G.x s l * G.W s i l) +
            G.data.β * G.x s i * G.W s i j))) + G.driver t.toNNReal (.inl (i, j))
  value : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → ∀ i v a,
    let G := E.supportHistory ω
    G.v t i v a - G.v 0 i v a =
      (∫ s in (0 : ℝ)..t, G.p s i * G.data.η v *
        G.data.response (fun v' ↦ G.data.reward (G.input s) v' +
          ∑ j, (G.dp s j - G.p s j / G.data.τ a) * G.v s j v' a) v) +
        G.driver t.toNNReal (.inr (.inr (.inl (i, v, a))))
  trace : ∀ (ω : Ω) (t : ℝ) i,
    let G := E.supportHistory ω
    G.dp t i = ∑ l, G.data.presenceDerivative (G.r t i) l *
      G.data.rate l * (G.x t i - G.r t i l)
  response : ∀ (ω : Ω) (t : ℝ) i v a,
    let G := E.supportHistory ω
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, v, a)))) =
      G.p t i * G.data.η v * G.data.response
        (fun v' ↦ G.data.reward (G.input t) v' +
          ∑ j, (G.dp t j - G.p t j / G.data.τ a) * G.v t j v' a) v

theorem continuing_mechanism (E : StateExperiment Ω N n T Λ J) : ContinuingMechanism E := by
  refine ⟨Judgment.row_accounting_own E, ?_, ?_, ?_⟩
  · intro ω t ht i v a
    exact (Judgment.value_accounting_own E ω t ht i v a).1
  · intro ω t i
    rfl
  · intro ω t i v a
    rfl

theorem native_endpoint_error (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (tminus tplus χ pminus pplus : ℝ) (hχ : 0 < χ) (i : Fin N)
    (hminus : (E.supportHistory ω).x tminus i = normalizedTarget E.mind.activity.σ
      E.mind.activity.g (nativeSupport E ω tminus) i)
    (hplus : (E.supportHistory ω).x tplus i = normalizedTarget E.mind.activity.σ
      E.mind.activity.g (nativeSupport E ω tplus) i)
    (hactive : 0 ≤ nativeSupport E ω tminus i /
      pool E.mind.activity.σ (nativeSupport E ω tminus) - E.mind.activity.g)
    (hactive' : 0 ≤ nativeSupport E ω tplus i /
      pool E.mind.activity.σ (nativeSupport E ω tplus) - E.mind.activity.g) :
    let G := E.supportHistory ω
    let Z := nativeSupport E ω tminus
    let Z' := nativeSupport E ω tplus
    let P := pool E.mind.activity.σ Z
    let ΔP := pool E.mind.activity.σ Z' - P
    let obstruction := (G.x tminus i / χ - pminus) + pminus - pplus +
      ((Z' i - Z i) - (E.mind.activity.g + χ * (G.x tminus i / χ)) * ΔP) /
        (χ * (P + ΔP))
    G.x tplus i / χ - pplus = obstruction ∧
      (G.x tplus i / χ = pplus ↔ obstruction = 0) := by
  let σ := E.mind.activity.σ
  let g := E.mind.activity.g
  let Z := nativeSupport E ω tminus
  let Z' := nativeSupport E ω tplus
  have hp : pool σ Z ≠ 0 := (pool_pos σ Z E.mind.activity.σ_pos
    (fun j ↦ E.mind.drift.transform.nonneg _)).ne'
  have hp' : pool σ Z' ≠ 0 := (pool_pos σ Z' E.mind.activity.σ_pos
    (fun j ↦ E.mind.drift.transform.nonneg _)).ne'
  have he := endpoint_error σ σ g χ hχ.ne' Z Z' i hp hp' hactive hactive' pminus pplus
  have hi := endpoint_match_iff σ σ g χ hχ.ne' Z Z' i hp hp' hactive hactive' pminus pplus
  have hm : endpointRead σ g χ Z i = (E.supportHistory ω).x tminus i / χ := by
    change normalizedTarget E.mind.activity.σ E.mind.activity.g
      (nativeSupport E ω tminus) i / χ = _
    rw [hminus]
  have hm' : endpointRead σ g χ Z' i = (E.supportHistory ω).x tplus i / χ := by
    change normalizedTarget E.mind.activity.σ E.mind.activity.g
      (nativeSupport E ω tplus) i / χ = _
    rw [hplus]
  simp only [endpointObstruction, hm, hm'] at he hi
  exact ⟨he, hi⟩

theorem constant_reference {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} (C : LoadComparison B) (i : Fin N) (target : ℝ)
    (hc : ∀ k < C.cells,
      normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load k) i = target)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (H : ℝ)) :
    C.reference i t = referenceActivity E.mind.activity.ν target (C.start i) t :=
  piecewise_constant _ _ _ _ _ ht C.cut C.cells C.first C.last _ hc

/-- U17 on the native all-mode stopped event, with the complete computed
error. A nonconstant comparison still has the same unsimplified enclosure. -/
theorem finite_news_read {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon)
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        (|(E.supportHistory ω).x t i / χ - C.reference i t / χ| ≤
          C.activityError i t / χ) ∧
        ∀ target, (∀ k < C.cells, normalizedTarget E.mind.activity.σ
          E.mind.activity.g (C.load k) i = target) → ∀ p,
          C.reference i t / χ - p =
            Real.exp (-E.mind.activity.ν * t) * (C.start i / χ - p) +
              (1 - Real.exp (-E.mind.activity.ν * t)) * (target / χ - p) ∧
          |(E.supportHistory ω).x t i / χ - p| ≤
            |C.reference i t / χ - p| + C.activityError i t / χ := by
  obtain ⟨good, hm, hs, hp, he⟩ := Judgment.read_enclosure_own_floor_corner B C hH χ hχ
  refine ⟨good, hm, hs, hp, ?_⟩
  intro ω hω t ht i
  refine ⟨he ω hω t ht i, ?_⟩
  intro target hc p
  constructor
  · rw [constant_reference C i target hc t ht]
    exact entering_error_identity _ _ _ _ _ _ hχ.ne'
  · have hh := abs_add_le (C.reference i t / χ - p)
      ((E.supportHistory ω).x t i / χ - C.reference i t / χ)
    have hr := he ω hω t ht i
    have hid : C.reference i t / χ - p +
        ((E.supportHistory ω).x t i / χ - C.reference i t / χ) =
          (E.supportHistory ω).x t i / χ - p := by ring
    rw [hid] at hh
    exact hh.trans (add_le_add le_rfl hr)

end
end MindFormal.ConditionalNewsChain
