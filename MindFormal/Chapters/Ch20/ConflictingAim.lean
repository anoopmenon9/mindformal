import MindFormal.Chapters.Ch20.CaptureCompletion
import MindFormal.Run.ComparisonRace
set_option linter.style.header false

namespace MindFormal.Capture
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A whole-record comparison under the entry's declared coupling and
consequence calibration. Each actual mark is derived from its complete
coefficient enclosure and race tests. The two continuations keep every
writer, focus mode, returned input and own state-dependent noise.
This does not infer an aim calibration or causal protocol from payment. -/
theorem complete_conflicting_aim
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (B : ∀ q, OwnBox (E q) H) (C : ∀ q, LoadComparison (B q))
    (R : ∀ q, OutputComparison (C q))
    (hH : ∀ q, H ≤ (E q).horizon)
    (coupling : (E 1).ground.μ = (E 0).ground.μ)
    (winner : Fin 2 → Fin N) (L U : Fin 2 → ℝ)
    (hL : ∀ q, 0 ≤ L q) (hLU : ∀ q, L q ≤ U q) (hU : ∀ q, U q ≤ H)
    (hw : ∀ q, (E q).mind.reads.outputs (winner q) = true)
    (before : ∀ q, ∀ t ∈ Ico (0 : ℝ) (L q), ∀ j,
      (E q).mind.reads.outputs j = true →
        (R q).score t j + (R q).error t j < (E q).mind.reads.actionBar)
    (qualifies : ∀ q, (E q).mind.reads.actionBar ≤
      (R q).score (U q) (winner q) - (R q).error (U q) (winner q))
    (dominates : ∀ q, ∀ t ∈ Icc (L q) (U q), ∀ j, j ≠ winner q →
      (E q).mind.reads.outputs j = true →
        (R q).score t j + (R q).error t j <
          (R q).score t (winner q) - (R q).error t (winner q))
    (paidStat aim : PhysicalGlobalData N n T Λ → ℝ)
    (calibration : ∀ ω,
      (∃ t ∈ Icc (L 0) (U 0), (E 0).supportRecord H false 0 ω =
        (t, Sum.inl (winner 0))) →
      (∃ t ∈ Icc (L 1) (U 1), (E 1).supportRecord H false 0 ω =
        (t, Sum.inl (winner 1))) →
        paidStat ((E 1).supportHistory ω) < paidStat ((E 0).supportHistory ω) ∧
        aim ((E 0).supportHistory ω) < aim ((E 1).supportHistory ω)) :
    1 - (B 0).errorProbability - (B 1).errorProbability ≤
      (E 0).ground.μ.real {ω |
        let rp := (E 0).supportHistory ω
        let rc := (E 1).supportHistory ω
        paidStat rc < paidStat rp ∧ aim rp < aim rc} := by
  let μ := (E 0).ground.μ
  let : IsProbabilityMeasure μ := (E 0).ground.probability
  let event := fun q ↦ {ω | ∃ t ∈ Icc (L q) (U q),
    (E q).supportRecord H false 0 ω = (t, Sum.inl (winner q))}
  have hm (q : Fin 2) : MeasurableSet (event q) :=
    OutputComparison.window_measurable 0 (winner q) (L q) (U q)
  have hp (q : Fin 2) : 1 - (B q).errorProbability ≤ μ.real (event q) := by
    have h := (R q).first_probability (hH q) (winner q)
      (hL q) (hLU q) (hU q) (hw q) (before q) (qualifies q) (dominates q)
    fin_cases q
    · exact h
    · change 1 - (B 1).errorProbability ≤ (E 0).ground.μ.real (event 1)
      rw [← coupling]
      exact h
  have hi : 1 - (B 0).errorProbability - (B 1).errorProbability ≤
      μ.real (event 0 ∩ event 1) := by
    have h := measureReal_union_add_inter (μ := μ) (s := event 0) (hm 1)
    have hu : μ.real (event 0 ∪ event 1) ≤ 1 := measureReal_le_one
    linarith [hp 0, hp 1]
  apply hi.trans (measureReal_mono (μ := μ) ?_)
  intro ω hω
  exact calibration ω hω.1 hω.2

/-- CA1--CA5 at a declared causal comparison of complete continuations.
Credit, competing support and the actual native mark tests are separate
conditions; the aim is read from the whole records under the supplied
consequence calibration. No act, aim difference or credit identity is
assumed. The pointwise certificate can be priced by the existing own-noise
enclosure tools, without a uniform counterfactual-history restriction. -/
theorem credit_route_marks_aim
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (p : Fin 2 → Fin N) (k : Fin 2 → ℕ) (t : Fin 2 → ℝ)
    (b : Fin n) (a : T) (allowance : ℝ)
    (hcredit : allowance < creditIntegral (E 0) ω H (p 0) b a)
    (hinnovation : |((E 0).supportHistory ω).driver H
      (.inr (.inr (.inl (p 0, b, a))))| ≤ allowance)
    (d : Fin N) (lo hi bx : ℝ) (hb : 0 ≤ bx)
    (hsupport : ∀ s ∈ Icc (0 : ℝ) H,
      lo ≤ ((E 0).supportHistory ω).target d s ∧
        ((E 0).supportHistory ω).target d s ≤ hi)
    (hxnoise : ∀ s : ℝ≥0, s ≤ H →
      |((E 0).supportHistory ω).driver s (.inr (.inl d))| ≤ bx)
    (hclock : ∀ q,
      (((E q).supportHistory ω).native H false).release (k q) ≤ t q ∧ t q ≤ H)
    (hguard : ∀ q, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) (p q))
    (hbefore : ∀ q s,
      (((E q).supportHistory ω).native H false).release (k q) ≤ s → s < t q →
        ∀ j, ((E q).supportHistory ω).reads.guards false
          (((E q).supportHistory ω).realPath s) j < 0)
    (hmax : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) j ≤
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) (p q))
    (hpriority : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) j =
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) (p q) → p q ≤ j)
    (paidStat aim : PhysicalGlobalData N n T Λ → ℝ)
    (calibration : ∀ ω',
      (E 0).supportRecord H false (k 0) ω' = (t 0, Sum.inl (p 0)) →
      (E 1).supportRecord H false (k 1) ω' = (t 1, Sum.inl (p 1)) →
        paidStat ((E 1).supportHistory ω') < paidStat ((E 0).supportHistory ω') ∧
        aim ((E 0).supportHistory ω') < aim ((E 1).supportHistory ω')) :
    ((E 0).supportHistory ω).v 0 (p 0) b a <
      ((E 0).supportHistory ω).v H (p 0) b a ∧
    (∀ s ∈ Icc (0 : ℝ) H,
      lo + (((E 0).supportHistory ω).x 0 d - lo) *
        Real.exp (-(E 0).mind.activity.ν * s) - 2 * bx ≤
          ((E 0).supportHistory ω).x s d ∧
      ((E 0).supportHistory ω).x s d ≤
        hi + (((E 0).supportHistory ω).x 0 d - hi) *
          Real.exp (-(E 0).mind.activity.ν * s) + 2 * bx) ∧
    (∀ q, (E q).supportRecord H false (k q) ω = (t q, Sum.inl (p q))) ∧
    (let rp := (E 0).supportHistory ω
     let rc := (E 1).supportHistory ω
     paidStat rc < paidStat rp ∧ aim rp < aim rc) := by
  have marks (q : Fin 2) : (E q).supportRecord H false (k q) ω =
      (t q, Sum.inl (p q)) := by
    rw [(E q).support_record_event_iff]
    exact (native_selection_iff (E q) ω H false (k q) (t q) (p q)).mpr
      ⟨(hclock q).1, (hclock q).2, hguard q, hbefore q, hmax q, hpriority q⟩
  refine ⟨?_, activity_envelope_own (E 0) ω H d hb hsupport hxnoise,
    marks, calibration ω (marks 0) (marks 1)⟩
  have h := actual_value_accounting ((E 0).supportHistory ω) H H.coe_nonneg (p 0) b a
  change _ = creditIntegral (E 0) ω H (p 0) b a + _ at h
  rw [Real.toNNReal_coe] at h
  have hn := (abs_le.mp hinnovation).1
  change mindValue (((E 0).supportHistory ω).state 0) (p 0) b a <
    mindValue (((E 0).supportHistory ω).state H) (p 0) b a
  linarith

end
end MindFormal.Capture
