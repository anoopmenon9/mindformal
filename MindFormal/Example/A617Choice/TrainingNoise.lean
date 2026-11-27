import MindFormal.Example.A617Choice.TrainingWorld
import MindFormal.Run.OwnLoading

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def trainingAllowance (bx bw bv : ℝ) : PageFamily.Coord (d + 3) → ℝ
  | .inl _ => bw
  | .inr (.inl _) => bx
  | .inr (.inr (.inl _)) => bv
  | .inr (.inr (.inr _)) => 1

def trainingLoading : PageFamily.Coord (d + 3) → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => P.base.s

def trainingNoisePrice (T bx bw bv : ℝ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : PageFamily.Coord (d + 3) ↦ trainingLoading P c ≠ 0),
    2 * Real.exp (-(trainingAllowance bx bw bv c ^ 2 / (2 * trainingLoading P c ^ 2 * T)))

theorem training_loading_sq (z : InstanceArguments (d + 3) 2 Unit Unit)
    (c : PageFamily.Coord (d + 3)) :
    (∑ j, ((mind P).amplitude z c j) ^ 2) = (trainingLoading P c) ^ 2 := by
  rcases c with c|(c|(c|c)) <;> simp [mind, PageFamily.matrix, trainingLoading]

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
  (H : ℝ≥0)

/-- The complete original Brownian family pays the training tube jointly
with the primitive clock event. No independence of the two events is used.
This instance has positive constant independent nontrace loadings. -/
theorem training_noise_event (W : ConstructedWorld (mind P) B)
    (T : ℝ≥0) (hTH : T ≤ H) (Eu : Set Ω) (hEu : MeasurableSet Eu)
    {εu bx bw bv : ℝ} (hEuμ : 1 - εu ≤ B.μ.real Eu)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbv : 0 < bv) :
    let E := experiment B P hB H W
    ∃ S : Set Ω, MeasurableSet S ∧ S ⊆ Eu ∧
      1 - min 1 (εu + trainingNoisePrice P T bx bw bv) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ trainingAllowance bx bw bv c := by
  intro E
  obtain ⟨S, hS, hSE, hgood, hμ, htail⟩ := E.own_allowance_event hTH
    (trainingAllowance bx bw bv) (trainingLoading P)
    (by intro c; rcases c with c|(c|(c|c)) <;>
      first | assumption | norm_num [trainingAllowance]) Eu hEu hEuμ
  refine ⟨S, hS, hSE, hμ, ?_⟩
  intro ω hω
  refine ⟨hgood ω hω, ?_⟩
  have hload : ∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure,
      s ∈ Ioc 0 T → ∀ c, (∑ j, (E.ownLoading ω s c j) ^ 2) ≤ (trainingLoading P c) ^ 2 := by
    exact Eventually.of_forall fun s _ c ↦ by
      change (∑ j, ((mind P).amplitude
        ((E.supportHistory ω).state s, (E.supportHistory ω).input s,
          (E.supportHistory ω).pulse s) c j) ^ 2) ≤ _
      exact (training_loading_sq P _ c).le
  intro t ht c
  exact (htail ω hω T le_rfl hload t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) c).le

end
end MindFormal.A617Choice.TrainingFamily
