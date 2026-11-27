import MindFormal.Example.A617Choice.FullTrainingReadPath
import MindFormal.Example.A617Choice.TrainingNoisyQuery

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d} {reward : Fin 2 → Fin k → ℝ}
  {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ}
  {C : TrainingCertificate P cue reward Q π T} {R : ReadData C}

def TrainingCertificate.target (C : TrainingCertificate P cue reward Q π T) (ub : Fin (d + 3) →
    ℝ) (i : Fin (d + 3)) : ℝ :=
  normalizedTarget P.base.activity.σ P.base.activity.g
    (fun j ↦ ub j * (P.ε₀ + C.terminal (.inr (j, 0)))) i

def TrainingCertificate.need (C : TrainingCertificate P cue reward Q π T)
    (i : Fin (d + 3)) : ℝ :=
  P.base.action - P.γ * C.terminal (.inr (i, 0)) + P.γminus * C.terminal (.inr (i, 1))

theorem continued_target (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hdata : G.data = P.data)
    (hT : 0 ≤ T) (hp : Continued C S.data G) (ub : Fin (d + 3) → ℝ)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hin : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ S.data.extra) :
    ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      |G.target i t - C.target ub i| ≤ S.data.targetError := by
  intro t ht i
  let R := S.data
  have htt : t - (T + R.blank) ∈ Icc (0 : ℝ) R.query :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbank := hp.query_banks (t - (T + R.blank)) htt
  change ∀ c, |slowState (G.state (T + R.blank + (t - (T + R.blank)))) c - C.terminal c| ≤
    slowCeiling R.ΔW R.Δv c at hbank
  simp only [add_sub_cancel] at hbank
  have hΔ : 0 ≤ R.Δv := (abs_nonneg _).trans (hbank (.inr (0, 0)))
  have hphys : PhysicalMindState (G.state t) := (G.realPath t).property
  have he := query_target_error P (G.state t) hphys (G.input t) ub (G.pulse t)
    (fun j ↦ C.terminal (.inr (j, 0))) C.K_pos.le C.X_nonneg hΔ
    R.primitive_nonnegative.1 hub (hin t ht) (G.pulse_mem t)
    (fun j ↦ C.affine_branch T ⟨hT, le_rfl⟩ j)
    (fun j ↦ hbank (.inr (j, 0)))
    (fun j ↦ (le_abs_self _).trans (by
      simpa only [R, add_sub_cancel] using hp.query_activity (t - (T + R.blank)) htt j))
    (fun j k ↦ by
      have hh := hp.query_caps (t - (T + R.blank)) htt (.inl (j, k))
      simpa only [R, add_sub_cancel, slowState, slowCeiling] using hh.le) i
  change |normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) i - C.target ub i| ≤ _
  rw [hdata]
  change |normalizedTarget P.base.activity.σ P.base.activity.g
    (assembledInputs P.data (G.input t) (G.pulse t) (G.state t)) i -
      C.target ub i| ≤ R.targetError
  simpa only [ReadData.targetError, ReadData.blankDrive, TrainingCertificate.target, add_assoc]
    using he

/-- The complete score error includes both bank changes and the carried
blank activity. The offered query reference keeps its original innovation. -/
theorem continued_noisy_score (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hdata : G.data = P.data)
    (hT : 0 ≤ T) (hp : Continued C S.data G) (ub : Fin (d + 3) → ℝ)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hin : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ S.data.extra) :
    let a := T + S.data.blank
    let ha : 0 ≤ a := add_nonneg hT S.data.blank.coe_nonneg
    ∀ t : HorizonTime ((queryHorizon ha S.data.query.coe_nonneg : ℝ) -
        (queryCut ha S.data.query.coe_nonneg : ℝ)), ∀ i,
      |(mindActivity (G.state (a + t)) i +
          P.γ * mindValue (G.state (a + t)) i 0 () -
          P.γminus * mindValue (G.state (a + t)) i 1 () - P.base.action) -
        (noisyQuery G ha S.data.query.coe_nonneg (C.target ub) i t - C.need i)| ≤
          S.data.scoreError := by
  intro a ha t i
  let R := S.data
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) R.query := by
    refine ⟨t.property.1, ?_⟩
    have hh := t.property.2
    change (t : ℝ) ≤ a + R.query - a at hh
    linarith
  have hv0 := hp.query_banks t htt (.inr (i, 0))
  have hv1 := hp.query_banks t htt (.inr (i, 1))
  have hΔ : 0 ≤ R.Δv := (abs_nonneg _).trans hv0
  have hd : 0 ≤ R.cleared R.blank := by
    have hh := hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ i
    have hphys : PhysicalMindState (G.state (T + R.blank)) := (G.realPath _).property
    exact (hphys.1 i).trans hh
  have htarget := continued_target S G hdata hT hp ub hub hin
  have he : 0 ≤ R.targetError := by
    exact (abs_nonneg _).trans (htarget (a + R.query)
      ⟨lt_add_of_pos_right a R.query_pos, le_rfl⟩ i)
  have hx := noisy_query_enclosure G ha R.query.coe_nonneg hd he (C.target ub)
    (fun j ↦ hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ j) htarget t i
  have hγ := P.γ_pos.le
  have hγminus := P.γminus_pos.le
  have hid :
      (mindActivity (G.state (a + t)) i + P.γ * mindValue (G.state (a + t)) i 0 () -
          P.γminus * mindValue (G.state (a + t)) i 1 () - P.base.action) -
        (noisyQuery G ha R.query.coe_nonneg (C.target ub) i t - C.need i) =
      (mindActivity (G.state (a + t)) i - noisyQuery G ha R.query.coe_nonneg (C.target ub) i t) +
        P.γ * (mindValue (G.state (a + t)) i 0 () - C.terminal (.inr (i, 0))) -
        P.γminus * (mindValue (G.state (a + t)) i 1 () - C.terminal (.inr (i, 1))) := by
    unfold TrainingCertificate.need
    ring
  rw [hid]
  have hb0 : |P.γ * (mindValue (G.state (a + t)) i 0 () - C.terminal (.inr (i, 0)))| ≤ P.γ *
    R.Δv := by
    rw [abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left hv0 hγ
  have hb1 : |P.γminus * (mindValue (G.state (a + t)) i 1 () - C.terminal (.inr (i, 1)))| ≤
    P.γminus * R.Δv := by
    rw [abs_mul, abs_of_nonneg hγminus]
    exact mul_le_mul_of_nonneg_left hv1 hγminus
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by dsimp [ReadData.scoreError]; linarith)

end
end MindFormal.A617Choice.FullTraining.Parameters
