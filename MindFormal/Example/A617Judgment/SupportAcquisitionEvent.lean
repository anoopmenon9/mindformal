import MindFormal.Example.A617Judgment.SupportTrainingNoise
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Episodes Matrix SlowParameters
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)

omit [NeZero d]

def trainingPrice (Q : Generator (Fin d)) (π : Fin d → ℝ) (T : ℝ) (q : ℝ≥0)
    (C : AcquisitionCertificate P D Q π T) : ℝ :=
  min 1 ((P.slowParameters D).occupationFailure D.reward Q π P.activity.ν
    (1-P.activity.g) T q C.z+P.trainingNoisePrice T C.bx C.bw C.bv)

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B) (H : ℝ≥0)

/-- The common S12 training program acquires its computed entire bank
on one original measurable event, with the full S17 price. The future
blank and query use this same ongoing run. -/
theorem acquisition_event
    (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H) (K : ℕ) (hTK : (T : ℝ) < K)
    (C : AcquisitionCertificate P D Q π T) (Lb : ℝ) (initial : Fin d)
    (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background) :
    let W := P.programWorld B q (Q.markLaw q hq hcap) clock D K
      (show 0 < (T : ℝ) from hT) hTK Lb initial M hb
    let E := P.experimentWorld B hB H W
    ∃ A : Set Ω,MeasurableSet A ∧
      1-P.trainingPrice D Q π T q C ≤ B.μ.real A ∧
      ∀ ω ∈ A,E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T,∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ trainingAllowance C.bx C.bw C.bv c) ∧
        (∀ t ∈ Icc (0 : ℝ) T,∀ i j,|mindRelation ((E.supportHistory ω).state t) i j| < C.K) ∧
        (∀ t ∈ Icc (0 : ℝ) T,∀ i b,|mindValue ((E.supportHistory ω).state t) i b ()| < C.V) ∧
        ∀ t ∈ Icc (0 : ℝ) T,∀ c,
          |slowState ((E.supportHistory ω).state t) c-
            (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t c| ≤
              C.error := by
  intro W E
  let : NeZero d := ⟨by have hi := initial.isLt; omega⟩
  let := B.probability
  let S := P.slowParameters D
  obtain ⟨Ac,hAc,hμc,hocc⟩ := S.occupation_event D.reward Q hir π hπ hπ1
    P.activity.ν_pos P.rate_pos (sub_nonneg.mpr P.activity.g_lt_one.le)
    (show 0 < (T : ℝ) from hT) K hTK initial q hq hcap C.z C.z_pos
  have hpre : MeasurableSet (clock.sample ⁻¹' Ac) := clock.marginal.measurable hAc
  have hmass : 1-min 1 (S.occupationFailure D.reward Q π P.activity.ν
      (1-P.activity.g) T q C.z) ≤ B.μ.real (clock.sample ⁻¹' Ac) := by
    rw [clock.marginal.measureReal_preimage hAc.nullMeasurableSet]
    exact hμc
  have hinput (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (E.supportHistory ω).input t=D.level (Clock.stoppedWorld K T initial t (clock.sample ω)) := by
    rw [P.program_input_native B q (Q.markLaw q hq hcap) clock D hB H K
      (show 0 < (T : ℝ) from hT) hTK Lb initial M hb ω hg ht.1]
    exact ite_eq_left ht.2
  obtain ⟨A,hA,hAE,hμ,hnoise⟩ := P.training_noise_event B hB H D W T hTH
    (clock.sample ⁻¹' Ac) hpre hmass C.bx_pos C.bw_pos C.bv_pos
    (fun ω hg t ht ↦ ⟨_,hinput ω hg t ht⟩)
  refine ⟨A,hA,?_,?_⟩
  · have hh : min 1 (S.occupationFailure D.reward Q π P.activity.ν
        (1-P.activity.g) T q C.z)+P.trainingNoisePrice T C.bx C.bw C.bv ≤
      S.occupationFailure D.reward Q π P.activity.ν (1-P.activity.g) T q C.z+
        P.trainingNoisePrice T C.bx C.bw C.bv := by
      have hi := min_le_right 1 (S.occupationFailure D.reward Q π P.activity.ν
        (1-P.activity.g) T q C.z)
      linarith
    exact (sub_le_sub_left (min_le_min le_rfl hh) 1).trans hμ
  · intro ω hω
    obtain ⟨hg,hn⟩ := hnoise ω hω
    obtain ⟨hs,ho⟩ := hocc (clock.sample ω) (hAE hω)
    let world := Clock.world (clock.sample ω) K initial
    have hm (i : Fin d) : MeasurableSet {t | world t=i} :=
      (Clock.world_measurable (clock.sample ω) K initial) (measurableSet_singleton i)
    have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
        (E.supportHistory ω).input t=D.level (world t) := by
      rw [hinput ω hg t ht,Clock.stoppedWorld_eq_world K T initial (clock.sample ω) hs ht.2]
    have hacq := P.acquisition_path D B hB H W ω Q π T.coe_nonneg
      C.K_pos C.V_pos C.X_nonneg C.bx_pos.le C.bw_pos.le C.bv_pos.le
      C.activity_cap C.focus_cap C.saturation C.allowance C.allowance_nonneg
      C.Kbar_nonneg C.Vbar_nonneg C.relation_reference C.value_reference C.affine_branch
      C.relation_close C.value_close world hm hin
      (fun t ht i ↦ hn t ht (.inr (.inl i)))
      (fun t ht i j ↦ hn t ht (.inl (i,j)))
      (fun t ht i b ↦ hn t ht (.inr (.inr (.inl (i,b,()))))) ho
    exact ⟨hg,hs,hn,hacq.1,hacq.2.1,hacq.2.2⟩

end
end MindFormal.A617Judgment.SupportLearning.Parameters
