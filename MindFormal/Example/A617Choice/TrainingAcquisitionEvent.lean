import MindFormal.Example.A617Choice.TrainingCertificate
import MindFormal.Example.A617Choice.TrainingInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Matrix A617Judgment A617Judgment.Episodes
open A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)
variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B) (H : ℝ≥0)

/-- RT1.13 for delivered finite cue outcomes and all original rows.
The actual training/blank/query world includes nonconstant gain, native
focus and action-triggered returns. One measurable event pays the full
computed occupation and Brownian bill without an independence premise. -/
theorem acquisition_event
    (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockSource B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H) (K : ℕ) (hTK : (T : ℝ) < K)
    (reward : Fin 2 → Fin d → ℝ) (C : TrainingCertificate P reward Q π T)
    (Lb : ℝ) (initial : Fin d) (blank query : Fin (d + 3) → ℝ)
    (hb : 0 ≤ blank) (hquery : 0 ≤ query) (Umax : ℝ) (hUmax : 0 ≤ Umax)
    (hbt : ∀ a, ‖trainInput P C.U reward a‖ ≤ Umax)
    (hbb : ‖blank‖ ≤ Umax) (hbq : ‖query‖ ≤ Umax) :
    let W := world B q (Q.markLaw q hq hcap) clock P K T Lb
      (show 0 < (T : ℝ) from hT) hTK initial (trainInput P C.U reward) blank query
      (train_nonnegative P C.U_pos.le reward (fun b a ↦ (C.reward_bounds b a).1))
      hb hquery Umax hUmax hbt hbb hbq C.εA_pos
    let E := experiment B P hB H W
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - C.price q ≤ B.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ trainingAllowance C.bx C.bw C.bv c) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, |mindRelation ((E.supportHistory ω).state t) i j| < C.K) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i b, |mindValue ((E.supportHistory ω).state t) i b ()| < C.V) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ c,
          |slowState ((E.supportHistory ω).state t) c -
            (block P C.U).reference reward Q π P.base.activity.ν (1 - P.base.activity.g) t c| ≤
              C.error := by
  intro W E
  let : NeZero d := ⟨by have hi := initial.isLt; omega⟩
  let := B.probability
  let S := block P C.U
  obtain ⟨Ac, hAc, hμc, hocc⟩ := S.occupation_event reward Q hir π hπ hπ1
    P.base.activity.ν_pos P.base.rate_pos (sub_nonneg.mpr P.base.activity.g_lt_one.le)
    (show 0 < (T : ℝ) from hT) K hTK initial q hq hcap C.z C.z_pos
  have hpre : MeasurableSet (clock.sample ⁻¹' Ac) := clock.marginal.measurable hAc
  have hmass : 1 - min 1 (S.occupationFailure reward Q π P.base.activity.ν
      (1 - P.base.activity.g) T q C.z) ≤ B.μ.real (clock.sample ⁻¹' Ac) := by
    rw [clock.marginal.measureReal_preimage hAc.nullMeasurableSet]
    exact hμc
  have hinput (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      let a := cue B q (Q.markLaw q hq hcap) clock K T initial ω t
      (E.supportHistory ω).input t (a.castAdd 3) = C.U ∧
      (∀ i, i ≠ a.castAdd 3 → (E.supportHistory ω).input t i ≤
        C.εA + (if i ∈ primarySet d then P.dp * C.D else 0)) ∧
      ∀ b, |(E.supportHistory ω).input t (primaryPort d b) / P.dp - reward b a| ≤ C.εA / P.dp := by
    dsimp only
    rw [own_input B P hB H W ω hg ht.1]
    rw [world_program_return P B q (Q.markLaw q hq hcap) clock K T Lb
      (show 0 < (T : ℝ) from hT) hTK initial (trainInput P C.U reward) blank query
      (train_nonnegative P C.U_pos.le reward (fun b a ↦ (C.reward_bounds b a).1))
      hb hquery Umax hUmax hbt hbb hbq C.εA_pos]
    simp only [program, ht.2, ite_true]
    exact received_train_bounds P C.εA_pos.le reward C.reward_bounds _ _ _ _
  obtain ⟨A, hA, hAE, hμ, hnoise⟩ := training_noise_event P B hB H W T hTH
    (clock.sample ⁻¹' Ac) hpre hmass C.bx_pos C.bw_pos C.bv_pos
  refine ⟨A, hA, ?_, ?_⟩
  · have hh : min 1 (S.occupationFailure reward Q π P.base.activity.ν
        (1 - P.base.activity.g) T q C.z) + trainingNoisePrice P T C.bx C.bw C.bv ≤
      S.occupationFailure reward Q π P.base.activity.ν (1 - P.base.activity.g) T q C.z +
        trainingNoisePrice P T C.bx C.bw C.bv :=
      add_le_add (min_le_right 1 _) le_rfl
    exact (sub_le_sub_left (min_le_min le_rfl hh) 1).trans hμ
  · intro ω hω
    obtain ⟨hg, hn⟩ := hnoise ω hω
    obtain ⟨hs, ho⟩ := hocc (clock.sample ω) (hAE hω)
    let w := Clock.world (clock.sample ω) K initial
    have hw : Measurable w := Clock.world_measurable (clock.sample ω) K initial
    have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
        (E.supportHistory ω).input t ((w t).castAdd 3) = C.U ∧
        (∀ i, i ≠ (w t).castAdd 3 → (E.supportHistory ω).input t i ≤
          C.εA + (if i ∈ primarySet d then P.dp * C.D else 0)) ∧
        ∀ b, |(E.supportHistory ω).input t (primaryPort d b) / P.dp - reward b (w t)| ≤ C.εA /
          P.dp := by
      have hh := hinput ω hg t ht
      simpa only [cue, Clock.stoppedWorld_eq_world K T initial (clock.sample ω) hs ht.2] using hh
    have hacq := acquisition_path P B hB H W ω reward Q π T.coe_nonneg
      C.U_pos.le C.D_nonneg C.εA_pos.le
      C.X_nonneg C.K_pos C.V_pos C.bx_pos.le C.bw_pos.le
      C.activity_cap C.saturation
      (fun b a ↦ (abs_of_nonneg (C.reward_bounds b a).1).trans_le (C.reward_bounds b a).2)
      C.allowance C.allowance_nonneg C.Kbar_nonneg C.Vbar_nonneg
      C.relation_reference C.value_reference C.affine_branch C.relation_close C.value_close
      w hw hin (fun t ht i ↦ hn t ht (.inr (.inl i)))
      (fun t ht i j ↦ hn t ht (.inl (i, j)))
      (fun t ht i b ↦ hn t ht (.inr (.inr (.inl (i, b, ()))))) ho
    exact ⟨hg, hs, hn, hacq.1, hacq.2.1, hacq.2.2⟩

end
end MindFormal.A617Choice.TrainingFamily
