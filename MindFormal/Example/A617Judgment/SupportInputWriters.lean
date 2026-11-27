import MindFormal.Example.A617Judgment.SupportNativeWriters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

/-- III for arbitrary actual input, including the blank and the read.
The two primary deliveries remain separate. -/
theorem native_III_input (u : Port d → ℝ)
    (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z) (i : Port d) (b : Fin 2) :
    assembledDrift (canonicalPresenceData P.mind.drift) u 0 z
      (.inr (.inr (.inl (i,b,()))))=
      valueWriter P.η P.rate P.τ (fun b ↦ P.dp⁻¹*u (primaryPort d b)) (mindActivity z)
        (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b := by
  have hres : assembledResidual (canonicalPresenceData P.mind.drift) u z () b=
      P.dp⁻¹*u (primaryPort d b)+∑ j,
        (P.rate*mindActivity z j-(P.rate+1/P.τ)*mindTrace z j ())*mindValue z j b () := by
    rw [assembledResidual]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hp := P.native_presence_derivative (mindTrace z j) (hz.2 j)
    change ((∑ l : Unit,(canonicalPresenceData P.mind.drift).presenceDerivative
      (mindTrace z j) l*P.rate*(mindActivity z j-mindTrace z j l))-
      mindTrace z j ()/P.τ)*mindValue z j b ()=_
    simp only [Fintype.sum_unique,hp,one_mul]
    ring
  change mindTrace z i ()*P.η*assembledResidual
    (canonicalPresenceData P.mind.drift) u z () b=_
  rw [hres]
  have heq : (∑ j,valueCoefficient P.rate P.τ (mindActivity z)
      (fun j ↦ mindTrace z j ()) i j*mindValue z j b ())=
      mindTrace z i ()*(∑ j,(P.rate*mindActivity z j-
        (P.rate+1/P.τ)*mindTrace z j ())*mindValue z j b ()) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold valueCoefficient
    ring
  unfold valueWriter
  rw [heq]
  ring

theorem native_III_no_primary (u : Port d → ℝ) (hu : ∀ b, u (primaryPort d b) = 0)
    (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z) (i : Port d) (b : Fin 2) :
    assembledDrift (canonicalPresenceData P.mind.drift) u 0 z
      (.inr (.inr (.inl (i,b,()))))=
      valueWriter P.η P.rate P.τ 0 (mindActivity z)
        (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b := by
  rw [P.native_III_input u z hz]
  have he : (fun b ↦ P.dp⁻¹*u (primaryPort d b))=(0 : Fin 2 → ℝ) := by
    funext b
    simp only [hu b,mul_zero,Pi.zero_apply]
  rw [he]

end
end MindFormal.A617Judgment.SupportLearning.Parameters
