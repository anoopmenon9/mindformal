import MindFormal.Run.A630MenuSearch.FiniteEstimate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair A630TwoRaces
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace PulseBudget
variable {C : FiniteData P} (D : PulseBudget C)

def referenceScore (_D : PulseBudget C) (t : ℝ) (i : Fin (N a)) : ℝ :=
  readAtValue (E.observed.member a).reads.output (mindValue P.center i)
    (C.reference t i).toNNReal

/-- Local maximum-norm read tests on the same artificial box as the full
writers. These are primitive read bounds, not an actual score enclosure. -/
def ReadControl (_D : PulseBudget C) (Lx Lv : ℝ) : Prop :=
  ∀ s, InCorridorBox P.center P.X P.Xr P.W P.v s → ∀ i, ∀ y ∈ Icc (0 : ℝ) 1,
    |readAtValue (E.observed.member a).reads.output (mindValue s i) (mindActivity s i).toNNReal -
      readAtValue (E.observed.member a).reads.output (mindValue P.center i) y.toNNReal| ≤
      Lx * |mindActivity s i - y| + Lv * ‖mindValue s i - mindValue P.center i‖

theorem score_estimate {Lx Lv : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (read : D.ReadControl Lx Lv) {ω : Ω} (G : CertifiedPath P ω)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    |readAtValue (E.observed.member a).reads.output (mindValue (E.observed.path a t ω) i)
      (mindActivity (E.observed.path a t ω) i).toNNReal - D.referenceScore t i| ≤
      D.scoreError Lx Lv := by
  have hb := C.reference_bounds t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ i
  have hy : C.reference t i ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.trans (by
    have := (E.observed.member a).activity.g_pos; linarith)⟩
  exact (read _ (G.box t ht htu) i _ hy).trans (add_le_add
    (mul_le_mul_of_nonneg_left (D.activity_estimate G t ht htu i) hLx)
    (mul_le_mul_of_nonneg_left (C.value_norm G t ht htu i) hLv))

theorem winner_on_path {Lx Lv margin : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (read : D.ReadControl Lx Lv) (error : D.scoreError Lx Lv < margin)
    (w : Fin (N a)) (hout : (E.observed.member a).reads.outputs w = true)
    (deadline : (E.observed.member a).reads.actionBar + margin ≤ D.referenceScore H w)
    (rivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        D.referenceScore t j ≤ (E.observed.member a).reads.actionBar - margin)
    {ω : Ω} (G : CertifiedPath P ω) : ω ∈ C.winner w := by
  apply prefix_first_winner E.observed a false H ω (C.release ω false) w
  · intro hU
    have hstop : (H : WithTop ℝ≥0) ≤ P.endTime ω := by rwa [C.endTime ω]
    have he := (abs_le.mp (D.score_estimate hLx hLv read G H le_rfl hstop w)).1
    rw [FiniteData.action_guard G H ⟨H.coe_nonneg, le_rfl⟩ w, hout]
    simp only [ite_true, Real.toNNReal_coe]
    linarith
  · intro t ht hU j hj
    have hstop : (t.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω := by rwa [C.endTime ω]
    have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have he := (abs_le.mp (D.score_estimate hLx hLv read G t.toNNReal htH hstop j)).2
    rw [Real.coe_toNNReal t ht.1] at he
    rw [FiniteData.action_guard G t ht j]
    split_ifs with hmask
    · linarith [rivals t ht j hj hmask]
    · norm_num

/-- SF1.15--16: source margins and full stream/writer/pulse coefficients
give the native first action. The installed F1 prefix event charges original
rows once and stops only at the first act, so its returned input is not
silently held. No desired native response or successful history is a premise. -/
theorem winner_event [Finite J] (noise : Prefix.Noise P)
    {Lx Lv margin : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (read : D.ReadControl Lx Lv) (error : D.scoreError Lx Lv < margin)
    (w : Fin (N a)) (hout : (E.observed.member a).reads.outputs w = true)
    (deadline : (E.observed.member a).reads.actionBar + margin ≤ D.referenceScore H w)
    (rivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        D.referenceScore t j ≤ (E.observed.member a).reads.actionBar - margin) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - noise.failure ≤ μ.real good ∧
      good ⊆ C.winner w ∧ ∀ ω ∈ good, ∀ t ≤ H,
        (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
        |mindActivity (E.observed.path a t ω) i - C.reference t i| ≤ D.activityError ∧
        |readAtValue (E.observed.member a).reads.output (mindValue (E.observed.path a t ω) i)
          (mindActivity (E.observed.path a t ω) i).toNNReal - D.referenceScore t i| ≤
          D.scoreError Lx Lv := by
  obtain ⟨good, hm, _, hp, hg⟩ := FiniteData.event noise
  refine ⟨good, hm, hp, fun ω hω ↦ ?_, fun ω hω t ht htu i ↦ ?_⟩
  · exact D.winner_on_path hLx hLv read error w hout deadline rivals
      (Classical.choice (hg ω hω))
  · let G := Classical.choice (hg ω hω)
    exact ⟨D.activity_estimate G t ht htu i,
      D.score_estimate hLx hLv read G t ht htu i⟩

theorem winner_probability [Finite J] (noise : Prefix.Noise P)
    {Lx Lv margin : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (read : D.ReadControl Lx Lv) (error : D.scoreError Lx Lv < margin)
    (w : Fin (N a)) (hout : (E.observed.member a).reads.outputs w = true)
    (deadline : (E.observed.member a).reads.actionBar + margin ≤ D.referenceScore H w)
    (rivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        D.referenceScore t j ≤ (E.observed.member a).reads.actionBar - margin) :
    1 - noise.failure ≤ μ.real (C.winner w) := by
  obtain ⟨_, _, hp, hs, _⟩ := D.winner_event noise hLx hLv read error w hout deadline rivals
  exact hp.trans (measureReal_mono hs)

end PulseBudget
end
end MindFormal.A630MenuSearch
