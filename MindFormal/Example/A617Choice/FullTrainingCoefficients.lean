import MindFormal.Example.A617Choice.TrainingNativeWriters

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining
noncomputable section
open Set A617Judgment.SupportLearning
open scoped BigOperators

/-- Primitive RT1.8 constants for the conditional finite bill. The two
positive kind rates are arbitrary and distinct; neither rate, horizon nor
signed read coefficient is specialized to the acquisition witness. -/
structure Parameters (d : ℕ) extends TrainingFamily.Parameters d where
  τ : ℝ
  ηminus : ℝ
  γminus : ℝ
  τ_pos : 0 < τ
  ηminus_pos : 0 < ηminus
  γminus_pos : 0 < γminus
  rates_distinct : η ≠ ηminus

variable {d : ℕ} (P : Parameters d)

namespace Parameters

def data : MindDriftData (Fin (d + 3)) 2 Unit Unit :=
  { TrainingFamily.driftData P.toParameters with
    η := fun b ↦ if b = 0 then P.η else P.ηminus
    τ := fun _ ↦ P.τ }

@[simp] theorem data_activity : P.data.activity = P.base.activity := rfl
@[simp] theorem data_rate : P.data.rate () = P.base.rate := rfl

theorem inputs_eq (s : TrainingFamily.State d) (u q : Fin (d + 3) → ℝ) :
    assembledInputs P.data u q s =
      assembledInputs (TrainingFamily.driftData P.toParameters) u q s := rfl

def block (U : ℝ) : Training.Block :=
  ⟨P.base.β, P.base.m, P.data.η, P.τ, P.base.rate, P.ε₀, U⟩

theorem kind_positive (b : Fin 2) : 0 < P.data.η b := by
  dsimp [data]
  split_ifs
  · exact P.η_pos
  · exact P.ηminus_pos

theorem residual_eq (s : TrainingFamily.State d) (hs : PhysicalMindState s)
    (u : Fin (d + 3) → ℝ) (b : Fin 2) :
    assembledResidual P.data u s () b = u (TrainingFamily.primaryPort d b) / P.dp +
      ∑ j, (P.base.rate * (mindActivity s j - mindTrace s j ()) -
        mindTrace s j () / P.τ) * mindValue s j b () := by
  unfold assembledResidual
  rw [show P.data.reward u b = u (TrainingFamily.primaryPort d b) / P.dp from
    TrainingFamily.reward_eq P.toParameters u b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledPresenceRate, data, Fintype.sum_unique,
    TrainingFamily.presence_gradient P.toParameters _ (hs.2 j)]
  simp [TrainingFamily.driftData, canonicalPresenceData, EquationInstance.drift,
    TrainingFamily.mind, PageFamily.presence]

theorem relation_writer (s : TrainingFamily.State d) (u q : Fin (d + 3) → ℝ)
    (i j : Fin (d + 3)) :
    assembledDrift P.data u q s (.inl (i, j)) =
      TrainingFamily.gain P.base.m P.εM
        (fun t b ↦ |assembledResidual P.data u s t b|) / P.base.m *
      relationWriter P.base.β P.base.m
        (fun k ↦ TrainingFamily.drive P.ε₀ P.L P.εF (u k) (q k) (mindValue s k))
        (mindActivity s) (fun k ↦ mindTrace s k ()) (mindRelation s) i j := by
  rw [relationWriter_expanded]
  simp only [assembledDrift, data, TrainingFamily.driftData, canonicalPresenceData,
    EquationInstance.drift, TrainingFamily.mind, Sum.elim, PageFamily.presence,
    Bool.false_eq_true, ite_false]
  field_simp [P.base.m_pos.ne']

theorem value_writer (s : TrainingFamily.State d) (hs : PhysicalMindState s)
    (u q : Fin (d + 3) → ℝ) (i : Fin (d + 3)) (b : Fin 2) :
    assembledDrift P.data u q s (.inr (.inr (.inl (i, b, ())))) =
      valueWriter (P.data.η b) P.base.rate P.τ
        (fun k ↦ u (TrainingFamily.primaryPort d k) / P.dp) (mindActivity s)
        (fun k ↦ mindTrace s k ()) (fun k b ↦ mindValue s k b ()) i b := by
  change mindTrace s i () * P.data.η b * assembledResidual P.data u s () b = _
  rw [residual_eq P s hs]
  simp only [valueWriter, valueCoefficient, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem gain_ratio (s : TrainingFamily.State d) (u : Fin (d + 3) → ℝ) :
    1 ≤ TrainingFamily.gain P.base.m P.εM
        (fun t b ↦ |assembledResidual P.data u s t b|) / P.base.m ∧
      TrainingFamily.gain P.base.m P.εM
        (fun t b ↦ |assembledResidual P.data u s t b|) / P.base.m ≤ 1 + P.εM := by
  have hh := TrainingFamily.gain_bounds P.base.m_pos P.εM_pos.le
    (fun t b ↦ |assembledResidual P.data u s t b|) (fun _ _ ↦ abs_nonneg _)
  constructor
  · exact (le_div_iff₀ P.base.m_pos).2 (by simpa using hh.1)
  · exact (div_le_iff₀ P.base.m_pos).2 (by nlinarith [hh.2])

end Parameters
end
end MindFormal.A617Choice.FullTraining
