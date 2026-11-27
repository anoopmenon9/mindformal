import MindFormal.Example.A617PaperConsumers.NORReadbackProbability
import MindFormal.Example.A617PaperConsumers.NORResult
import MindFormal.Example.A617PaperConsumers.NORStrictHeader

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (P : PageBank.Program M n)
  (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)

/-- Literal copying uses one additional actual release block and its
original-noise bill. The decoded marks retain every earlier returned act. -/
theorem readback_accuracy {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hsmall : p ≤ ε / (2 * ((n + 1) + 1)))
    (hH : (1 / 100 : ℝ) + (n + 1) * (1 / 5) ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
      ∀ ω ∈ good, readbackCorrect hN (noiseScale N p) (noiseScale_pos hN hp hp1)
        P G hG H ω H := by
  obtain ⟨_, good, hm, _, _, hb, hc⟩ := readback_guarantee hN P G hG H hp hp1 hH
  exact ⟨good, hm, hb.trans_lt (product_error_lt hN hp hp1 (n + 1) (by simpa only
      [Nat.cast_add, Nat.cast_one] using hsmall)), hc⟩

/-- A single positive constant amplitude is chosen for the complete finite
program and its copying aperture, before any original Brownian path is read. -/
theorem finite_native_implementation {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hH : (1 / 100 : ℝ) + (n + 1) * (1 / 5) ≤ H) :
    ∃ s : ℝ, ∃ hs : 0 < s, InstanceAdmission (mind hN s) ∧
      (∀ z : InstanceArguments N 2 (Fin 2) Unit,
        (∀ i, 0 < (mind hN s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (mind hN s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (mind hN s).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
        ∀ ω ∈ good, readbackCorrect hN s hs P G hG H ω H ∧
          ∀ k ≤ n, PageBank.copiedMarks P (fun j ↦ toGate
            (((((experiment hN s hs P G hG H).supportHistory ω).native H false).search (j.val +
                1)).event.elim (label hN 0) Prod.snd)) k =
                PageBank.idealMarks P k) := by
  let p := ε / (4 * (n + 2))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]; apply (div_lt_iff₀ (by positivity)).2; nlinarith
  have hsmall : p ≤ ε / (2 * ((n + 1) + 1)) := by
    dsimp [p]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  obtain ⟨good, hm, hb, hc⟩ := readback_accuracy hN P G hG H hp hp1 hsmall hH
  refine ⟨noiseScale N p, noiseScale_pos hN hp hp1,
    admitted hN (noiseScale_pos hN hp hp1), noise_positive hN (noiseScale_pos hN hp hp1),
    good, hm, hb, ?_⟩
  intro ω hω
  refine ⟨hc ω hω, ?_⟩
  intro k hk
  exact marks_correct hN _ _ P G hG H ω H (hc ω hω).1 hk

end
end MindFormal.A617PaperConsumers.Moving.NOR
