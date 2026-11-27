import MindFormal.Run.A630TwoRaces.FiniteScores
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

def winner (w : Fin (N a)) : Set Ω :=
  {ω | ∃ t, (firstSearch E.observed H ω a false (C.release ω false)).event = some (t, w)}

/-- These are the source's verified signed native-pulse hypotheses. They
do not supply a schedule, activity enclosure, score enclosure or winner. -/
structure PulseControl (P : Prefix.Parameters E a H) where
  bound : ℝ≥0
  lo : ℝ → Fin (N a) → ℝ
  hi : ℝ → Fin (N a) → ℝ
  bounded : ∀ ω (G : CertifiedPath P ω), ∀ t ≤ H,
    (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      |directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ bound
  signed : ∀ ω (G : CertifiedPath P ω), ∀ t ≤ H,
    (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      lo t i ≤ directPulse G.realization.path (unfocusedTarget G.realization.path) i t ∧
      directPulse G.realization.path (unfocusedTarget G.realization.path) i t ≤ hi t i

variable (D : PulseControl P) {Lv : ℝ} (hLv : 0 ≤ Lv)
  (hread : OutputValueControl P Lv) (w : Fin (N a))
  (hout : (E.observed.member a).reads.outputs w = true)
  (hdeadline : (E.observed.member a).reads.actionBar < C.lowerScore D.bound Lv D.lo H w)
  (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
    (E.observed.member a).reads.outputs j = true →
      C.upperScore D.bound Lv D.hi t j < (E.observed.member a).reads.actionBar)

include D hLv hread hout hdeadline hrivals in
theorem winner_on_path {ω : Ω} (G : CertifiedPath P ω) : ω ∈ C.winner w := by
  apply prefix_first_winner E.observed a false H ω (C.release ω false) w
  · intro hU
    have hstop : (H : WithTop ℝ≥0) ≤ P.endTime ω := by rwa [C.endTime ω]
    have he := C.score_envelopes G D.bound.coe_nonneg hLv D.lo D.hi hread
      (D.bounded ω G) (D.signed ω G) H le_rfl hstop w
    rw [action_guard G H ⟨H.coe_nonneg, le_rfl⟩ w, hout]
    simp only [ite_true, Real.toNNReal_coe]
    exact sub_nonneg.mpr (hdeadline.le.trans he.1)
  · intro t ht hU j hj
    have hstop : (t.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω := by rwa [C.endTime ω]
    have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have he := (C.score_envelopes G D.bound.coe_nonneg hLv D.lo D.hi hread
      (D.bounded ω G) (D.signed ω G) t.toNNReal htH hstop j).2
    rw [Real.coe_toNNReal t ht.1] at he
    rw [action_guard G t ht j]
    split_ifs with hmask
    · exact sub_neg.mpr (he.trans_lt (hrivals t ht j hj hmask))
    · norm_num

include D hLv hread hout hdeadline hrivals in
theorem winner_event [Finite J] (Q : Prefix.Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      good ⊆ C.winner w ∧ ∀ ω ∈ good, Nonempty (CertifiedPath P ω) := by
  obtain ⟨good, hm, _, hp, hg⟩ := FiniteData.event Q
  refine ⟨good, hm, hp, ?_, hg⟩
  intro ω hω
  exact C.winner_on_path D hLv hread w hout hdeadline hrivals (Classical.choice (hg ω hω))

include D hLv hread hout hdeadline hrivals in
theorem winner_probability [Finite J] (Q : Prefix.Noise P) :
    1 - Q.failure ≤ μ.real (C.winner w) := by
  obtain ⟨_, _, hp, hs, _⟩ := C.winner_event D hLv hread w hout hdeadline hrivals Q
  exact hp.trans (measureReal_mono hs)

end FiniteData
end
end MindFormal.A630TwoRaces
