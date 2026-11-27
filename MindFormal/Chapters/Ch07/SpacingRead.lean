import MindFormal.Chapters.Ch07.SpacingKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The common unsaturated report route transfers the finite coefficient
advantage to actual native answer records, paying both history allowances. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace SpacingRead
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Both histories are existing StateLearning experiments. false is massed,
true spaced; a shared exposure measure records equal finite presentations. -/
theorem native (C : Bool → StateLearning Ω N n T Λ J)
    (hC : ∀ k, (C k).Contained) (hu : ∀ k, (C k).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ k, (C k).run.data.μ=mu) {K : ℕ}
    (label : Bool → Ω → Fin K → Fin N) (lo hi : Bool → Ω → Fin K → ℝ)
    (w : ∀ k z, z ∈ (C k).run.good → ∀ q,
      LearningWindowMargins (C k).run z (label k z q) (lo k z q) (hi k z q))
    (initial : ∀ k z (hz : z ∈ (C k).run.good) (h : 0 < K), (w k z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ k z (hz : z ∈ (C k).run.good) (q : Fin K) (h : q.val+1 < K),
      (w k z hz ⟨q.val+1,h⟩).phase ≤ lo k z q+(C k).run.data.pause false ∧
      hi k z q+(C k).run.data.pause false ≤ hi k z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (support : Bool → Ω → ℝ) (route : Ω → ℝ → ℝ)
    (unsaturated : ∀ z, StrictMonoOn (route z)
      (Icc (min (support false z) (support true z)) (max (support false z) (support true z))))
    (read_map : ∀ k z,
      (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).predicted code z=
        route z (support k z))
    (first second : Measure ℝ) [IsFiniteMeasure first] [IsFiniteMeasure second]
    {A B d massed spaced beta within gain epscore : ℝ}
    (hfirst : ∀ᵐ t ∂first, t ∈ Icc (-A) 0) (hsecond : ∀ᵐ t ∂second, t ∈ Icc 0 B)
    (hpositive : 0 < (first.prod second) univ) (hB : 0 ≤ B) (hd : 1 ≤ d)
    (hm : 0 ≤ massed) (hgap : massed < spaced) (hb0 : 0 ≤ beta) (hb1 : beta < 1)
    (interval : ∀ᵐ p : ℝ×ℝ ∂first.prod second,
      spaced+p.2-p.1 < SpacingKernel.peak beta)
    (hgain : 0 < gain)
    (core : ∀ z k, |support k z-gain*SpacingKernel.coefficient first second beta B d within
      (cond k spaced massed)| ≤ epscore)
    (margin : 2*epscore < gain*(SpacingKernel.coefficient first second beta B d within spaced-
      SpacingKernel.coefficient first second beta B d within massed)) :
    SpacingKernel.coefficient first second beta B d within massed <
      SpacingKernel.coefficient first second beta B d within spaced ∧
    0 < gain*(SpacingKernel.coefficient first second beta B d within spaced-
      SpacingKernel.coefficient first second beta B d within massed) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 ((C false).run.control.failure+(C true).run.control.failure) ≤ mu.real good ∧
      ∀ z ∈ good,
        (∀ k, (C k).experiment.OnOwnNoise z (C k).horizon) ∧
        (Concepts.consecutivePlan (C false).run K (label false) (lo false) (hi false)).read code z <
          (Concepts.consecutivePlan (C true).run K (label true) (lo true) (hi true)).read code z := by
  have hcoef := SpacingKernel.finite_advantage (within := within) first second hfirst hsecond hpositive hB hd
    hm hgap hb0 hb1 interval
  refine ⟨hcoef.1,mul_pos hgain (sub_pos.mpr hcoef.1),?_⟩
  have : IsProbabilityMeasure mu := by rw [← hmu false]; infer_instance
  have hmfalse := ((C false).own_tube (hC false) (hu false)).1
  have hmtrue := ((C true).own_tube (hC true) (hu true)).1
  have hmass := ((C false).own_tube (hC false) (hu false)).2.1
  rw [hmu false] at hmass
  have hbad : mu.real ((C true).run.good)ᶜ ≤ (C true).run.control.failure := by
    have ht := ((C true).own_tube (hC true) (hu true)).2.1
    rw [hmu true] at ht
    have hh := probReal_add_probReal_compl (μ := mu) hmtrue
    linarith
  have hown : ∀ᵐ z ∂mu, ∀ k, z ∈ (C k).run.good →
      (C k).experiment.OnOwnNoise z (C k).horizon := by
    apply ae_all_iff.mpr
    intro k
    have ho := ((C k).own_tube (hC k) (hu k)).2.2.1
    rwa [hmu k] at ho
  obtain ⟨good,hmg,hsub,hall,hprob⟩ := finite_certificate_event mu (C false).run.good hmfalse
    hmass (fun _ : Unit ↦ ((C true).run.good)ᶜ)
    (fun _ : Unit ↦ (C true).run.control.failure) (fun _ ↦ hbad) hown
  refine ⟨good,hmg,by simpa using hprob,?_⟩
  intro z hz
  have hg (k : Bool) : z ∈ (C k).run.good := by
    cases k
    · exact hsub hz
    · simpa using (hall z hz).2 ()
  refine ⟨fun k ↦ (hall z hz).1 k (hg k),?_⟩
  have agree (k) :
      (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).read code z=
        route z (support k z) := by
    rw [ReportPlan.read,reportPlan_plan_agreement (C k).run _
      (Concepts.consecutivePlan_margins (C k).run (label k) (lo k) (hi k)
        (w k) (initial k) (next k)) z (hg k)]
    exact read_map k z
  rw [agree false,agree true]
  have hfalse := (abs_le.mp (core z false)).2
  have htrue := (abs_le.mp (core z true)).1
  simp only [Bool.cond_false,Bool.cond_true] at hfalse htrue
  have horder : support false z < support true z := by linarith
  exact unsaturated z ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨min_le_right _ _,le_max_right _ _⟩ horder

end SpacingRead
end
end MindFormal
