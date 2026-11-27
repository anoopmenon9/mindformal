import MindFormal.Chapters.Ch10.WriterBudget
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Run.SupportHistory
set_option linter.style.header false

/-! J1 and the pointwise part of J7. These identities keep the complete
writer, vector residual, actual pulse, returned input and own innovation. -/
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] in
/-- J1's rank-one row expansion at a complete state, with positive or negative
weights alike. It neither freezes the gain nor discards the binding writer. -/
theorem row_rank_one (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) = currentGain d u s *
      (d.presence (mindTrace s j) *
        ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) + d.β * mindActivity s i) -
       ((1 - d.β) * d.presence (mindTrace s j) *
          (∑ l, mindActivity s l * mindRelation s i l) +
        d.β * mindActivity s i * mindRelation s i j)) := by
  rw [relation_drift_eq]
  simp only [structuralBracket]
  rw [show (∑ l, mindActivity s l * mindRelation s i l) =
    ∑ l, mindRelation s i l * mindActivity s l by
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  ring

/-- J1 on the mind's own run: the relation increment is the integral of the
complete rank-one row plus its own innovation, with no drift hold. -/
theorem row_accounting_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin N) :
    let G := E.supportHistory ω
    G.W t i j - G.W 0 i j =
      (∫ s in (0 : ℝ)..t, currentGain G.data (G.input s) (G.state s) *
        (G.p s j * ((1 - G.data.β) * G.e s i + G.data.β * G.x s i) -
          ((1 - G.data.β) * G.p s j * (∑ l, G.x s l * G.W s i l) +
            G.data.β * G.x s i * G.W s i j))) + G.driver t.toNNReal (.inl (i, j)) := by
  let G := E.supportHistory ω
  have h := physicalGlobal_increment G (.inl (i, j)) rfl le_rfl ht
  simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero, row_rank_one,
    PhysicalGlobalData.W, PhysicalGlobalData.x, PhysicalGlobalData.p, PhysicalGlobalData.e,
    PhysicalGlobalData.r, PhysicalGlobalData.v, mindRelation, G] using h

/-- J1's vector writer and D4 presence velocity on the same moving run. All
element-specific learning rates and all residual contributors remain. -/
theorem value_accounting_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) (b : Fin n) (a : T) :
    let G := E.supportHistory ω
    (G.v t i b a - G.v 0 i b a =
      (∫ s in (0 : ℝ)..t, G.p s i * G.data.η b *
        G.data.response (fun b' ↦ G.data.reward (G.input s) b' +
          ∑ j, (G.dp s j - G.p s j / G.data.τ a) * G.v s j b' a) b) +
        G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))) ∧
    (G.dp t i = ∑ l, G.data.presenceDerivative (G.r t i) l *
      G.data.rate l * (G.x t i - G.r t i l)) :=
  ⟨actual_value_accounting (E.supportHistory ω) t ht i b a, rfl⟩

/-- J7's complete pointwise zero-drift test evaluated at the actual state.
This is a test of the coefficients, not an assertion of a stationary law or
of persistence of the current input, pulse, or release clocks. -/
theorem pointwise_balance_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    let G := E.supportHistory ω
    let s := G.state t
    assembledDrift E.mind.drift (G.input t) (G.pulse t) s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift (G.input t) (G.pulse t) s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket E.mind.drift (G.input t) (G.pulse t) s i j = 0) ∧
      (∀ i b a, E.mind.presence (mindTrace s i) * E.mind.response
        (fun b' ↦ E.mind.drift.reward (G.input t) b' - ∑ j,
          E.mind.presence (mindTrace s j) / E.mind.τ a * mindValue s j b' a) b = 0) :=
  drift_zero_iff E.admission _ _ _

/-- J1/J7: positive gain preserves all three signs of the full II bracket
on every state of the own run. No direction of a later judgment is inferred. -/
theorem writer_sign_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (i j : Fin N) :
    let G := E.supportHistory ω
    let B := structuralBracket E.mind.drift (G.input t) (G.pulse t) (G.state t) i j
    let D := assembledDrift E.mind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i, j))
    (0 < D ↔ 0 < B) ∧ (D < 0 ↔ B < 0) ∧ (D = 0 ↔ B = 0) := by
  dsimp only
  rw [relation_drift_eq]
  exact ⟨mul_pos_iff_of_pos_left (currentGain_pos E.admission _ _),
    by constructor
       · intro h; nlinarith [currentGain_pos E.admission
           ((E.supportHistory ω).input t) ((E.supportHistory ω).state t)]
       · exact fun h ↦ mul_neg_of_pos_of_neg (currentGain_pos E.admission _ _) h,
    mul_eq_zero_iff_left (currentGain_pos E.admission _ _).ne'⟩

end
end MindFormal.Judgment
