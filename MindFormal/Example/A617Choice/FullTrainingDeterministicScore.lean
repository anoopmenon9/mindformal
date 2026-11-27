import MindFormal.Example.A617Choice.FullTrainingQueryPath
import MindFormal.Tools.A617Choice.Held

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d} {reward : Fin 2 → Fin k → ℝ}
  {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ}
  {C : TrainingCertificate P cue reward Q π T}

/-- The native deterministic score comparison pays both value-bank changes
and the original query activity excursion. -/
theorem continued_deterministic_score (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hdata : G.data = P.data)
    (hT : 0 ≤ T) (hp : Continued C S.data G) (ub : Fin (d + 3) → ℝ)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hin : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ S.data.extra)
    (hn : ∀ t ∈ Icc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) -
        G.driver (T + S.data.blank).toNNReal (.inr (.inl i))| ≤ S.data.bxQ) :
    ∀ t ∈ Icc (0 : ℝ) S.data.query, ∀ i,
      |(mindActivity (G.state (T + S.data.blank + t)) i +
          P.γ * mindValue (G.state (T + S.data.blank + t)) i 0 () -
          P.γminus * mindValue (G.state (T + S.data.blank + t)) i 1 () - P.base.action) -
        (held P.base.activity.ν (C.target ub i) t - C.need i)| ≤
          S.data.deterministicError := by
  intro t ht i
  let R := S.data
  let a := T + R.blank
  have ha : 0 ≤ a := add_nonneg hT R.blank.coe_nonneg
  have hv0 := hp.query_banks t ht (.inr (i, 0))
  have hv1 := hp.query_banks t ht (.inr (i, 1))
  have hd : 0 ≤ R.cleared R.blank := by
    have hh := hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ i
    have hphys : PhysicalMindState (G.state a) := (G.realPath a).property
    exact (hphys.1 i).trans hh
  have htarget := continued_target S G hdata hT hp ub hub hin
  have he : 0 ≤ R.targetError := (abs_nonneg _).trans
    (htarget (a + R.query) ⟨lt_add_of_pos_right a R.query_pos, le_rfl⟩ i)
  have hx := deterministic_query_enclosure G ha hd he R.bxQ_pos.le (C.target ub)
    (fun _ ↦ le_max_right _ _)
    (fun j ↦ hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ j) htarget hn t ht i
  rw [hdata] at hx
  change |mindActivity (G.state (a + t)) i -
    (1 - Real.exp (-P.base.activity.ν * t)) * C.target ub i| ≤
    R.cleared R.blank + R.targetError + 2 * R.bxQ at hx
  have hx' : |mindActivity (G.state (a + t)) i -
      held P.base.activity.ν (C.target ub i) t| ≤
        R.cleared R.blank + R.targetError + 2 * R.bxQ := by
    simpa only [held, mul_comm] using hx
  have hγ := P.γ_pos.le
  have hγminus := P.γminus_pos.le
  have hb0 : |P.γ * (mindValue (G.state (a + t)) i 0 () - C.terminal (.inr (i, 0)))| ≤
      P.γ * R.Δv := by
    rw [abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left hv0 hγ
  have hb1 : |P.γminus * (mindValue (G.state (a + t)) i 1 () - C.terminal (.inr (i, 1)))| ≤
      P.γminus * R.Δv := by
    rw [abs_mul, abs_of_nonneg hγminus]
    exact mul_le_mul_of_nonneg_left hv1 hγminus
  have hid :
      (mindActivity (G.state (a + t)) i + P.γ * mindValue (G.state (a + t)) i 0 () -
          P.γminus * mindValue (G.state (a + t)) i 1 () - P.base.action) -
        (held P.base.activity.ν (C.target ub i) t - C.need i) =
      (mindActivity (G.state (a + t)) i - held P.base.activity.ν (C.target ub i) t) +
        P.γ * (mindValue (G.state (a + t)) i 0 () - C.terminal (.inr (i, 0))) -
        P.γminus * (mindValue (G.state (a + t)) i 1 () - C.terminal (.inr (i, 1))) := by
    unfold TrainingCertificate.need
    ring
  change |(mindActivity (G.state (a + t)) i + P.γ * mindValue (G.state (a + t)) i 0 () -
    P.γminus * mindValue (G.state (a + t)) i 1 () - P.base.action) -
      (held P.base.activity.ν (C.target ub i) t - C.need i)| ≤ _
  rw [hid]
  have hh := ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hx' hb0) hb1)
  exact hh.trans (by dsimp [ReadData.deterministicError, ReadData.scoreError]; linarith)

/-- Blank score control retains both moving value banks. -/
theorem continued_blank_score (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hp : Continued C S.data G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S.data.blank) (i : Fin (d + 3)) :
    mindActivity (G.state (T + t)) i + P.γ * mindValue (G.state (T + t)) i 0 () -
      P.γminus * mindValue (G.state (T + t)) i 1 () - P.base.action ≤
        S.data.cleared t + (P.γ + P.γminus) * S.data.Δv - C.need i := by
  let R := S.data
  have hv0 := abs_le.mp (hp.blank_banks t ht (.inr (i, 0)))
  have hv1 := abs_le.mp (hp.blank_banks t ht (.inr (i, 1)))
  change - R.ΔvB ≤ mindValue (G.state (T + t)) i 0 () -
    C.terminal (.inr (i, 0)) ∧ mindValue (G.state (T + t)) i 0 () -
    C.terminal (.inr (i, 0)) ≤ R.ΔvB at hv0
  change - R.ΔvB ≤ mindValue (G.state (T + t)) i 1 () -
    C.terminal (.inr (i, 1)) ∧ mindValue (G.state (T + t)) i 1 () -
    C.terminal (.inr (i, 1)) ≤ R.ΔvB at hv1
  have hx := hp.cleared t ht i
  have hphase := phase_rates_nonneg P C.X_nonneg C.K_pos.le C.V_pos.le
    R.primitive_nonnegative.2.2.1 R.primitive_nonnegative.2.2.2
  have hΔ : R.ΔvB ≤ R.Δv := by
    dsimp [ReadData.Δv]
    linarith [mul_nonneg R.query.coe_nonneg hphase.2, R.bvQ_pos]
  have hm0 := mul_le_mul_of_nonneg_left hv0.2 P.γ_pos.le
  have hm1 := mul_le_mul_of_nonneg_left hv1.1 P.γminus_pos.le
  have hmΔ := mul_le_mul_of_nonneg_left hΔ P.γ_pos.le
  have hmΔminus := mul_le_mul_of_nonneg_left hΔ P.γminus_pos.le
  unfold TrainingCertificate.need
  change _ ≤ R.cleared t + (P.γ + P.γminus) * R.Δv - _
  linarith

end
end MindFormal.A617Choice.FullTraining.Parameters
