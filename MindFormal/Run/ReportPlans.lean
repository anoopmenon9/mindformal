import MindFormal.Run.LearningRun
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.20, 04.21, 05.14: a finite experimental read selects actual native
slots and predicts their labels and windows from the prepared reference.
No observed label, corridor, probability or mean is a field of this plan. -/
structure ReportPlan (C : LearningRun Ω N n T Λ J 𝒩) (m : ℕ) where
  slot : Fin m → ℕ
  label : Ω → Fin m → Fin N ⊕ Unit
  lower : Ω → Fin m → ℝ
  upper : Ω → Fin m → ℝ

/-- 04.20, 04.21, 05.14: source score margins for a finite report plan.
Present reports require the source winner, preceding-output and all-rival
margins with actual release bounds. Absent reports require all enabled
outputs below threshold throughout the remaining native search interval. -/
def ReportPlan.MarginsAt {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ} (P : ReportPlan C m)
    (z : Ω) : Prop :=
  ∀ q, match P.label z q with
  | .inl i => ∃ w : LearningWindowMargins C z i (P.lower z q) (P.upper z q),
      w.phase ≤ (C.schedule z).release (P.slot q) ∧
        (C.schedule z).release (P.slot q) ≤ P.upper z q
  | .inr _ => ∀ i, C.data.reads.outputs i = true → ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.schedule z).release (P.slot q) ≤ t →
        C.score z i t < C.data.reads.actionBar-C.error

/-- 04.20, 04.21, 05.14: reference report margins on the constructed good event. -/
def ReportPlan.Margins {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ} (P : ReportPlan C m) : Prop :=
  ∀ z ∈ C.good, P.MarginsAt z

/-- 04.20, 04.21, 05.14: the measured label vector consists of native
records from the constructed run, including absence. -/
def ReportPlan.observed {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ}
    (P : ReportPlan C m) (z : Ω) (q : Fin m) : Fin N ⊕ Unit :=
  (C.record (P.slot q) z).2

/-- 04.20, 04.21, 05.14: actual finite protocol scoring; the declared
coding rule can depend on the prepared stimulus, but is applied to the
observed vector, not to the reference or to a supplied outcome variable. -/
def ReportPlan.read {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ} (P : ReportPlan C m)
    (code : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (z : Ω) : ℝ := code z (P.observed z)

/-- 04.20, 04.21, 05.14: predicted finite protocol scoring uses exactly
the same declared coding rule on the prepared reference label vector. -/
def ReportPlan.predicted {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ} (P : ReportPlan C m)
    (code : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (z : Ω) : ℝ := code z (P.label z)

/-- 04.20, 04.21, 05.14: the source reference margins determine every
selected native record on the constructed good event. The absent branch is
proved by native attainment; no imposed reset or forced next label is used. -/
theorem reportPlan_plan_agreement_at (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (z : Ω) (hz : z ∈ C.good) (hP : P.MarginsAt z) :
    P.observed z = P.label z := by
  funext q
  have hm := hP q
  cases hl : P.label z q with
  | inl i =>
    rw [hl] at hm
    obtain ⟨w,hw⟩ := hm
    exact (learningRun_window_at C z hz (P.slot q) i w hw).1
  | inr u =>
    rw [hl] at hm
    unfold ReportPlan.observed
    rw [learningRun_record_eq]
    cases he : ((C.schedule z).search (P.slot q)).event with
    | none => cases u; rfl
    | some p =>
      have ha := ((C.schedule z).search (P.slot q)).attained p.1 p.2 he
      have ht0 := native_event_time_lower (C.schedule z) (P.slot q) p.1 p.2 he
      have hnonneg : 0 ≤ p.1 :=
        (mul_nonneg (Nat.cast_nonneg _) (C.schedule z).positive_pause.le).trans ht0
      have ho : C.data.reads.outputs p.2 = true := by
        by_contra hn
        have hf : C.data.reads.outputs p.2 = false := Bool.eq_false_iff.mpr hn
        have hq := ha.2.2
        change 0 ≤ C.data.reads.guards false _ p.2 at hq
        simp [PhysicalNativeReads.guards,hf] at hq
        norm_num at hq
      have hq : C.data.reads.actionBar ≤
          learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z p.2 p.1 := by
        have hq := ha.2.2
        change 0 ≤ C.data.reads.guards false _ p.2 at hq
        simpa [PhysicalNativeReads.guards,ho,learningScoreActual] using hq
      have hd := (abs_le.mp (learning_score_distance C.control _ C.output_regular
        z hz p.2 p.1 ⟨hnonneg,ha.2.1⟩)).2
      have hr := hm p.2 ho p.1 ⟨hnonneg,ha.2.1⟩ ha.1
      change learningScoreReference C.reference C.data.reads.output z p.2 p.1 <
        _-C.control.scoreError C.data.reads.output C.output_regular at hr
      exfalso
      linarith

/-- 04.20, 04.21, 05.14: simultaneous finite native label agreement follows
from pointwise source margins on the constructed event, including absence. -/
theorem reportPlan_plan_agreement (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (hP : P.Margins) :
    ∀ z ∈ C.good, P.observed z = P.label z := by
  intro z hz
  exact reportPlan_plan_agreement_at C P z hz (hP z hz)

/-- 04.21, 05.14--05.18: source reference margins imply finite-horizon
agreement of a declared protocol score with probability at least one minus
the computed failure. This statement uses no mean or integrability premise. -/
theorem reportPlan_read_finite (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (hP : P.Margins)
    (code : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) :
    1-C.control.failure ≤ C.data.μ.real {z | P.read code z = P.predicted code z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  change code z (P.observed z) = code z (P.label z)
  rw [reportPlan_plan_agreement C P hP z hz]

/-- 04.20, 04.23, 05.17: a coded event in the finite observed vector has
probability within the constructed failure of its reference event. The
coding predicate and preparation can be dependent on the good event. -/
theorem reportPlan_event_probability (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (hP : P.Margins)
    (event : Ω → (Fin m → Fin N ⊕ Unit) → Prop) :
    C.data.μ.real {z | event z (P.label z)}-C.control.failure ≤
      C.data.μ.real {z | event z (P.observed z)} ∧
    C.data.μ.real {z | event z (P.observed z)} ≤
      C.data.μ.real {z | event z (P.label z)}+C.control.failure := by
  apply criterion_probability_sandwich C.data.μ C.good _ _ _ (learningRun_good_spec C).2.2
  · intro z hz
    simpa [reportPlan_plan_agreement C P hP z hz.1] using hz.2
  · intro z hz
    simpa [reportPlan_plan_agreement C P hP z hz.1] using hz.2

/-- 04.21, 04.23, 05.14--05.18, 05.23: separate mean transfer for finite
bounded coding. Integrability of actual and predicted reads is explicitly
required, along with range [0,B]; neither follows from the corridor alone. -/
theorem reportPlan_read_mean (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (hP : P.Margins)
    (code : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (bounded : ∀ z v, code z v ∈ Icc 0 B)
    (actualUI : Integrable (P.read code) C.data.μ)
    (referenceUI : Integrable (P.predicted code) C.data.μ) :
    |(∫ z, P.read code z ∂C.data.μ)-(∫ z, P.predicted code z ∂C.data.μ)| ≤
      B*C.control.failure := by
  have ha (z) := bounded z (P.observed z)
  have hr (z) := bounded z (P.label z)
  have he (z) (hz : z ∈ C.good) : P.read code z = P.predicted code z := by
    exact congrArg (code z) (reportPlan_plan_agreement C P hP z hz)
  have lo := bounded_read_gap C.data.μ C.good (learningRun_good_spec C).1
    (fun z ↦ P.read code z-P.predicted code z) (actualUI.sub referenceUI)
    (gap := 0) le_rfl hB (learningRun_good_spec C).2.2
    (fun z hz ↦ by rw [he z hz]; simp) (fun z _ ↦ by
      change -B ≤ code z (P.observed z)-code z (P.label z)
      linarith [(ha z).1,(hr z).2])
  have hi := bounded_read_gap C.data.μ C.good (learningRun_good_spec C).1
    (fun z ↦ P.predicted code z-P.read code z) (referenceUI.sub actualUI)
    (gap := 0) le_rfl hB (learningRun_good_spec C).2.2
    (fun z hz ↦ by rw [he z hz]; simp) (fun z _ ↦ by
      change -B ≤ code z (P.label z)-code z (P.observed z)
      linarith [(hr z).1,(ha z).2])
  rw [integral_sub actualUI referenceUI] at lo
  rw [integral_sub referenceUI actualUI] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- 04.20, 04.21, 05.14: same-run finite protocol gap. Source reference
label margins and a reference coding gap imply that gap on the actual run
except on the constructed exceptional event; no expectation is asserted. -/
theorem reportPlan_read_gap_finite (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (P : ReportPlan C m) (Q : ReportPlan C r) (hP : P.Margins) (hQ : Q.Margins)
    (f : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (g : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    {d : ℝ} (referenceGap : ∀ z ∈ C.good, d ≤ P.predicted f z-Q.predicted g z) :
    1-C.control.failure ≤ C.data.μ.real {z | d ≤ P.read f z-Q.read g z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  change d ≤ f z (P.observed z)-g z (Q.observed z)
  rw [reportPlan_plan_agreement C P hP z hz,reportPlan_plan_agreement C Q hQ z hz]
  exact referenceGap z hz

/-- 04.21 S4: a separate mean theorem charges adverse finite coding by
B. Both actual reads are integrable; the reference gap and score-margin
identifications remain explicit. This is not an uncensored latency theorem. -/
theorem reportPlan_read_gap_mean (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (P : ReportPlan C m) (Q : ReportPlan C r) (hP : P.Margins) (hQ : Q.Margins)
    (f : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (g : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    {d B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (referenceGap : ∀ z ∈ C.good, d ≤ P.predicted f z-Q.predicted g z)
    (adverse : ∀ z, -B ≤ P.read f z-Q.read g z)
    (actualUI : Integrable (P.read f) C.data.μ) (otherUI : Integrable (Q.read g) C.data.μ) :
    d*(1-C.control.failure)-B*C.control.failure ≤
      (∫ z, P.read f z ∂C.data.μ)-(∫ z, Q.read g z ∂C.data.μ) := by
  rw [← integral_sub actualUI otherUI]
  apply bounded_read_gap C.data.μ C.good (learningRun_good_spec C).1 _
    (actualUI.sub otherUI) hd hB (learningRun_good_spec C).2.2
  · intro z hz
    change d ≤ f z (P.observed z)-g z (Q.observed z)
    rw [reportPlan_plan_agreement C P hP z hz,reportPlan_plan_agreement C Q hQ z hz]
    exact referenceGap z hz
  · exact fun z _ ↦ adverse z

end
end MindFormal
