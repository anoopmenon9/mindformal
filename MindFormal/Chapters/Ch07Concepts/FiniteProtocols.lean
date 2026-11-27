import MindFormal.Run.ReportPlans
import MindFormal.Run.OwnRun
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite experimental scores use the existing ReportPlan and the existing
native schedule. The source windows may depend on the received history. Their
releases are consequences of the earlier actual windows, never premises. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- A finite selection of consecutive native slots, using the existing plan.
Labels are prepared reference labels, not observed actions. -/
def consecutivePlan (C : LearningRun Ω N n T Λ J 𝒩) (K : ℕ)
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ) : ReportPlan C K where
  slot q := q.val
  label z q := .inl (label z q)
  lower := lo
  upper := hi

/-- Release induction for history-dependent source windows. This extends the
constant-label whole-record use to the existing plan's sample-dependent labels.
The only local native step is learningRun_window_at; the next release is read
from that step's actual act. No new record or certificate interface is defined. -/
theorem consecutivePlan_margins (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z ∈ C.good, ∀ q, LearningWindowMargins C z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z ∈ C.good) (h : 0 < K), (w z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ z (hz : z ∈ C.good) (q : Fin K) (h : q.val+1 < K),
      (w z hz ⟨q.val+1,h⟩).phase ≤ lo z q+C.data.pause false ∧
      hi z q+C.data.pause false ≤ hi z ⟨q.val+1,h⟩) :
    (consecutivePlan C K label lo hi).Margins := by
  intro z hz
  have releases : ∀ k (hk : k < K),
      (w z hz ⟨k,hk⟩).phase ≤ (C.schedule z).release k ∧
        (C.schedule z).release k ≤ hi z ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [(C.schedule z).initial_release]
      exact ⟨initial z hz hk, (w z hz ⟨0,hk⟩).lower_nonneg.trans
        (w z hz ⟨0,hk⟩).ordered⟩
    | succ k ih =>
      intro hk
      have hk' : k < K := by omega
      have act := learningRun_window_at C z hz k (label z ⟨k,hk'⟩)
        (w z hz ⟨k,hk'⟩) (ih hk')
      obtain ⟨t,he,ht⟩ := (learningRun_act_iff C k (label z ⟨k,hk'⟩)
        (lo z ⟨k,hk'⟩) (hi z ⟨k,hk'⟩) z).mp act
      rw [(C.schedule z).next_release k t (label z ⟨k,hk'⟩) he]
      have hn := next z hz ⟨k,hk'⟩ hk
      change (w z hz ⟨k+1,hk⟩).phase ≤ t+C.data.pause false ∧
        t+C.data.pause false ≤ hi z ⟨k+1,hk⟩
      constructor <;> linarith [hn.1,hn.2,ht.1,ht.2]
  intro q
  exact ⟨w z hz q,releases q.val q.isLt⟩

/-- The range width, rather than the largest absolute rating, is the mean
error. Both reads use one coding function applied to native/reference vectors.
Integrability is a measurement-domain condition, not a mean identification. -/
theorem finite_score_mean (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (P : ReportPlan C K) (hw : P.Margins)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ) {a b : ℝ} (hab : a ≤ b)
    (range : ∀ z v, code z v ∈ Icc a b)
    (ha : Integrable (P.read code) C.data.μ)
    (hr : Integrable (P.predicted code) C.data.μ) :
    |(∫ z, P.read code z ∂C.data.μ)-(∫ z, P.predicted code z ∂C.data.μ)| ≤
      (b-a)*C.control.failure := by
  let shifted := fun z v ↦ code z v-a
  have hs : ∀ z v, shifted z v ∈ Icc 0 (b-a) := by
    intro z v
    have hv := range z v
    exact ⟨by dsimp [shifted]; linarith [hv.1],by dsimp [shifted]; linarith [hv.2]⟩
  have hisa : Integrable (P.read shifted) C.data.μ := ha.sub (integrable_const a)
  have hisr : Integrable (P.predicted shifted) C.data.μ := hr.sub (integrable_const a)
  have h := reportPlan_read_mean C P hw shifted (sub_nonneg.mpr hab) hs hisa hisr
  change |(∫ z, P.read code z-a ∂C.data.μ)-(∫ z, P.predicted code z-a ∂C.data.μ)| ≤ _ at h
  simpa only [integral_sub ha (integrable_const a),
    integral_sub hr (integrable_const a),sub_sub_sub_cancel_right] using h

/-- Finite experiment event perturbation is derived from native source
margins. The entry's reference event can depend on the full received stream. -/
theorem finite_event_error (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (P : ReportPlan C K) (hw : P.Margins)
    (event : Ω → (Fin K → Fin N ⊕ Unit) → Prop) :
    |C.data.μ.real {z | event z (P.observed z)}-
      C.data.μ.real {z | event z (P.label z)}| ≤ C.control.failure := by
  have h := reportPlan_event_probability C P hw event
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- A native vector is measurable because each of its slots is the
constructed measurable native record. -/
theorem observed_measurable (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (P : ReportPlan C K) : Measurable P.observed := by
  apply Measurable.of_eval
  intro q
  exact measurable_snd.comp (learningRun_record_measurable C (P.slot q))

/-- Bounded measurable scoring needs no separately supplied integrability
claim. The reference center is an identity of the declared calibration. -/
theorem finite_score_center (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (P : ReportPlan C K) (hw : P.Margins)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code)) {a b r : ℝ} (hab : a ≤ b)
    (range : ∀ z v, code z v ∈ Icc a b)
    (calibration : ∀ z, P.predicted code z = r) :
    |(∫ z, P.read code z ∂C.data.μ)-r| ≤ (b-a)*C.control.failure := by
  have hm : Measurable (P.read code) :=
    meas.comp (measurable_id.prodMk (observed_measurable C P))
  have bound (z) : ‖P.read code z‖ ≤ max |a| |b| := by
    rw [Real.norm_eq_abs,abs_le]
    have h := range z (P.observed z)
    constructor
    · have := le_abs_self a
      have := le_max_left |a| |b|
      have := neg_abs_le a
      change -(max |a| |b|) ≤ code z (P.observed z)
      linarith [h.1]
    · change code z (P.observed z) ≤ max |a| |b|
      exact h.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  have ha : Integrable (P.read code) C.data.μ :=
    (integrable_const (max |a| |b|)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall bound)
  have he : P.predicted code = fun _ ↦ r := funext calibration
  have hr : Integrable (P.predicted code) C.data.μ := by rw [he]; exact integrable_const r
  have h := finite_score_mean C P hw code hab range ha hr
  simpa only [he,integral_const,probReal_univ,one_smul] using h

/-- Every moving-state family is admitted through StateLearning. The
computed error and good event retain values, writes, focus and action returns.
Only source score windows and their calendar separation are supplied. -/
theorem native_score_center (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu=0) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z ∈ C.run.good, ∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z ∈ C.run.good) (h : 0<K), (w z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ z (hz : z ∈ C.run.good) (q : Fin K) (h : q.val+1<K),
      (w z hz ⟨q.val+1,h⟩).phase ≤ lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false ≤ hi z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code)) {a b r : ℝ} (hab : a≤b)
    (range : ∀ z v, code z v ∈ Icc a b)
    (calibration : ∀ z, (consecutivePlan C.run K label lo hi).predicted code z=r) :
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    |(∫ z, (consecutivePlan C.run K label lo hi).read code z ∂C.run.data.μ)-r| ≤
      (b-a)*C.control.failure := by
  obtain ⟨_,_,hown,_⟩ := C.own_tube hC hu
  exact ⟨hown,finite_score_center C.run _
    (consecutivePlan_margins C.run label lo hi w initial next)
    code meas hab range calibration⟩

/-- General prepared ensembles: a bounded measurable function of the
reference vector may vary with the board or participant. Neither a constant
reference score nor a supplied reference mean is required. -/
theorem finite_score_ensemble (C : LearningRun Ω N n T Λ J 𝒩) {K : ℕ}
    (P : ReportPlan C K) (hw : P.Margins)
    (labelsMeasurable : Measurable P.label)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code)) {a b : ℝ} (hab : a≤b)
    (range : ∀ z v, code z v ∈ Icc a b) :
    |(∫ z, P.read code z ∂C.data.μ)-(∫ z, P.predicted code z ∂C.data.μ)| ≤
      (b-a)*C.control.failure := by
  have hi (f : Ω → (Fin K → Fin N ⊕ Unit)) (hf : Measurable f) :
      Integrable (fun z ↦ code z (f z)) C.data.μ := by
    apply (integrable_const (max |a| |b|)).mono'
      (meas.comp (measurable_id.prodMk hf)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_le]
    have h := range z (f z)
    change -(max |a| |b|) ≤ code z (f z) ∧ code z (f z) ≤ max |a| |b|
    constructor
    · have := neg_abs_le a
      have := le_max_left |a| |b|
      linarith [h.1]
    · exact h.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  exact finite_score_mean C P hw code hab range
    (hi P.observed (observed_measurable C P)) (hi P.label labelsMeasurable)

end
end MindFormal.Concepts
