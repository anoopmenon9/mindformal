import MindFormal.Example.A617Settling.Native
import MindFormal.Run.A617Settling.Excitation
set_option linter.style.header false

/-! ST10's positive four-unit activity/trace event for the original
settling family, on each member's original source block. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {A : Type} [Fintype A]
variable {Ω : Type*} [MeasurableSpace Ω]

def sourceTube (ε : ℝ) (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (a : A) (s : ℝ≥0) : Set Ω :=
  {ω | ∀ t ≤ (4 : ℝ≥0),
    |ε * (G.brownian (a, .inr (.inl 0)) (s + t) ω -
      G.brownian (a, .inr (.inl 0)) s ω) - 4 * (t : ℝ)| < 1 / 4}

omit [Fintype A] in
theorem sourceTube_positive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (a : A) (s : ℝ≥0) :
    0 < G.μ (sourceTube ε G a s) :=
  four_unit_tube_probability ((G.isBrownian (a, .inr (.inl 0))).shift s) hε

variable [Nonempty A]

/-- The positive source tube forces activity and trace excitation for the
actual finite responsive population, uniformly in every finite preparation
and in every entering bit vector. The same original innovation is used at
all times, and the original II/III, native pulses and returned input remain. -/
theorem sourceTube_native_excitation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s₀ : A → Physical) (bits : A → Bool) (a : A) (s : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ω ∈ sourceTube ε G a s →
      (∀ t ∈ Icc (1 : ℝ) 4,
        1 ≤ activity ((native ε hε G complete s₀ bits a ω).state (s + t))) ∧
      ∀ t ∈ Icc (2 : ℝ) 4,
        1 - Real.exp (-1) ≤ trace ((native ε hε G complete s₀ bits a ω).state (s + t)) := by
  filter_upwards [native_activity_innovation ε hε G complete s₀ bits a] with ω hω he
  apply native_activity_trace_excitation (native ε hε G complete s₀ bits a ω) 0 ()
    rfl rfl s.coe_nonneg
  intro t ht
  rw [hω, hω]
  have hh := (he t.toNNReal (by
    simpa using Real.toNNReal_le_toNNReal ht.2)).le
  rw [Real.toNNReal_add s.coe_nonneg ht.1, Real.toNNReal_coe]
  rw [Real.coe_toNNReal t ht.1] at hh
  simpa only [mul_sub] using hh

end
end MindFormal.A617Settling
