import MindFormal.Equations.Writing
import MindFormal.Equations.AdmittedMind
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CoholdingCH1
noncomputable section

def fullWriterBracket {C T Λ : Type*} {n : ℕ} [Fintype C]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) (i j : C) : ℝ :=
  writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
    (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k)
    (mindRelation s i j)

/-- Fixed remaining coefficients: increasing gain increases a positive
write and makes a negative write more negative, preserving zero and sign. -/
theorem signed_gain {low high factor : ℝ} (h : low < high) :
    (0 < factor → low*factor < high*factor) ∧
    (factor < 0 → high*factor < low*factor) ∧
    (factor = 0 → low*factor = 0 ∧ high*factor = 0) := by
  exact ⟨fun hf ↦ mul_lt_mul_of_pos_right h hf,
    fun hf ↦ mul_lt_mul_of_neg_right h hf,
    fun hf ↦ by simp [hf]⟩

theorem gain_zero_iff {gain factor : ℝ} (hg : 0 < gain) :
    gain*factor = 0 ↔ factor = 0 := mul_eq_zero_iff_left hg.ne'

theorem gain_sign {gain factor : ℝ} (hg : 0 < gain) :
    (0 < gain*factor ↔ 0 < factor) ∧
    (gain*factor < 0 ↔ factor < 0) ∧
    (gain*factor = 0 ↔ factor = 0) := writer_gain_sign hg

theorem admitted_gain_sign {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    (0 < assembledDrift I.drift u q s (.inl (i,j)) ↔ 0 < fullWriterBracket I.drift u q s i j) ∧
    (assembledDrift I.drift u q s (.inl (i,j)) < 0 ↔ fullWriterBracket I.drift u q s i j < 0) ∧
    (assembledDrift I.drift u q s (.inl (i,j)) = 0 ↔ fullWriterBracket I.drift u q s i j = 0) := by
  have hg := hI.gain_positive (fun a b ↦ |assembledResidual I.drift u s a b|)
    (fun a b ↦ abs_nonneg _)
  have hh := gain_sign (factor := fullWriterBracket I.drift u q s i j) hg
  simpa only [assembledDrift,EquationInstance.drift,Sum.elim_inl,
    fullWriterBracket,writerFactor,mul_comm] using hh

/-- The same signed comparison applies to the upward velocity at a
moving cutoff, with its velocity and all other coefficients fixed. -/
theorem cutoff_gain_direction {low high forcing loss cost velocity : ℝ}
    (h : low < high) :
    (0 < forcing-loss*cost →
      low*(forcing-loss*cost)-velocity < high*(forcing-loss*cost)-velocity) ∧
    (forcing-loss*cost < 0 →
      high*(forcing-loss*cost)-velocity < low*(forcing-loss*cost)-velocity) := by
  have hs := signed_gain (factor := forcing-loss*cost) h
  exact ⟨fun hf ↦ sub_lt_sub_right (hs.1 hf) velocity,
    fun hf ↦ sub_lt_sub_right (hs.2.1 hf) velocity⟩

end
end MindFormal.CoholdingCH1
