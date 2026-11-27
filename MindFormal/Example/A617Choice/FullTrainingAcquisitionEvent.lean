import MindFormal.Example.A617Choice.FullTrainingNoise

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open Set MeasureTheory Matrix TrainingFamily A617Judgment A617Judgment.Episodes
open scoped NNReal BigOperators
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d}
  {reward : Fin 2 → Fin k → ℝ} {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ≥0}
  (C : TrainingCertificate P cue reward Q π T)
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  (E : StateExperiment Ω (d + 3) 2 Unit Unit J)

def TrainingCertificate.trainInputs (a : Fin k) : Set (Fin (d + 3) → ℝ) := {u |
  u ((cue a).castAdd 3) = C.U ∧
    (∀ i, i ≠ (cue a).castAdd 3 → u i ≤ C.εA + (if i ∈ primarySet d then P.dp * C.D else 0)) ∧
    ∀ b, |u (primaryPort d b) / P.dp - reward b a| ≤ C.εA / P.dp}

/-- Primitive raw reads are checked for every chronological action history.
The finite clock has only its actual marginal; no independence from the
original Brownian rows is needed for this joint occupation/innovation bill. -/
theorem acquisition_event (hdata : ∀ ω, (E.supportHistory ω).data = P.data)
    (hstart : ∀ ω, (E.start.state ω).val = 0)
    (hir : Q.Irreducible) (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (sample : Ω → Clock.Space (Fin k → Fin k))
    (hmarginal : MeasurePreserving sample E.ground.μ (Clock.law q (Q.markLaw q hq hcap)))
    (hT : 0 < T) (hTH : T ≤ E.horizon) (K : ℕ) (hTK : (T : ℝ) < K) (initial : Fin k)
    (hin : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ hist, ChronologicalHistory hist →
        strictPastInput E.world.world t hist ω ∈
          C.trainInputs (Clock.world (sample ω) K initial t))
    (Γ : PageFamily.Coord (d + 3) → ℝ)
    (hload : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (Γ c) ^ 2) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1 - min 1 ((P.model C.U cue reward).occupationFailure Q π P.base.activity.ν
        (1 - P.base.activity.g) T q C.z + rowPrice T C.bx C.bw C.bv Γ) ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ trainingAllowance C.bx C.bw C.bv c) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, |mindRelation ((E.supportHistory ω).state t) i j| < C.K) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i b, |mindValue ((E.supportHistory ω).state t) i b ()| < C.V) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ c,
          |slowState ((E.supportHistory ω).state t) c -
            (P.model C.U cue reward).reference Q π P.base.activity.ν
              (1 - P.base.activity.g) t c| ≤ C.error := by
  let : NeZero k := ⟨by have hi := initial.isLt; omega⟩
  let := E.ground.probability
  let S := P.model C.U cue reward
  obtain ⟨Ac, hAc, hμc, hocc⟩ := S.occupation_event Q hir π hπ hπ1
    P.base.activity.ν_pos P.base.rate_pos (sub_nonneg.mpr P.base.activity.g_lt_one.le)
    (show 0 < (T : ℝ) from hT) K hTK initial q hq hcap C.z C.z_pos
  have hpre : MeasurableSet (sample ⁻¹' Ac) := hmarginal.measurable hAc
  have hmass : 1 - min 1 (S.occupationFailure Q π P.base.activity.ν
      (1 - P.base.activity.g) T q C.z) ≤ E.ground.μ.real (sample ⁻¹' Ac) := by
    rw [hmarginal.measureReal_preimage hAc.nullMeasurableSet]
    exact hμc
  obtain ⟨An, hAn, hμn, hn⟩ := phase_noise_event E 0 T hT (by simpa using hTH)
    C.bx_pos C.bw_pos C.bv_pos Γ (by simpa using hload)
  refine ⟨(sample ⁻¹' Ac) ∩ An, hpre.inter hAn, ?_, ?_⟩
  · exact (sub_le_sub_left (min_le_min le_rfl
      (add_le_add (min_le_right 1 _) le_rfl)) 1).trans
        (pair_event_mass E.ground.μ _ _ hpre hAn hmass hμn)
  · intro ω hω
    obtain ⟨hg, hnoise⟩ := hn ω hω.2
    simp only [NNReal.coe_zero, (E.supportHistory ω).driver_zero,
      Pi.zero_apply, sub_zero, zero_add] at hnoise
    obtain ⟨_, ho⟩ := hocc (sample ω) hω.1
    have hz : (E.supportHistory ω).state 0 = 0 := by
      rw [physicalGlobal_state_zero]
      exact hstart ω
    have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
      E.input_mem_of_history_bound hg ht.1 (hin ω hg t ht)
    have hacq := acquisition_path P (E.supportHistory ω) (hdata ω) hz cue reward Q π
      T.coe_nonneg C.U_pos.le C.D_nonneg C.εA_pos.le
      C.X_nonneg C.K_pos C.V_pos
      C.bx_pos.le C.bw_pos.le C.activity_cap C.saturation
      (fun b a ↦ (abs_of_nonneg (C.reward_bounds b a).1).trans_le (C.reward_bounds b a).2)
      C.allowance C.allowance_nonneg C.Kbar_nonneg C.Vbar_nonneg
      C.relation_reference C.value_reference C.affine_branch C.relation_close C.value_close
      (Clock.world (sample ω) K initial) (Clock.world_measurable (sample ω) K initial)
      hi (fun t ht i ↦ hnoise t ht (.inr (.inl i)))
      (fun t ht i j ↦ hnoise t ht (.inl (i, j)))
      (fun t ht i b ↦ hnoise t ht (.inr (.inr (.inl (i, b, ()))))) ho
    exact ⟨hg, hnoise, hacq.1, hacq.2.1, hacq.2.2⟩

end
end MindFormal.A617Choice.FullTraining.Parameters
