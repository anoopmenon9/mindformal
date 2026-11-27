import MindFormal.Example.ReceiptTiming.World
import MindFormal.Run.SupportHistory
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

theorem Preparation.horizon_positive (P : Preparation) : 0 < P.H := by
  unfold Preparation.H Preparation.S Preparation.Hb Preparation.Hw Preparation.Ha
  positivity

theorem loading_sq (ε : ℝ) (c : Coord) :
    ∑ j : Source,(ε*(loading c j : ℝ))^2 ≤ ε^2 := by
  rcases c with ij | (i | (iba | il))
  · have he (j : Source) : (ε*(loading (.inl ij) j : ℝ))^2 =
        if j=.inl ij then ε^2 else 0 := by
      by_cases hj : j=.inl ij <;> simp [loading,hj]
    simp only [he]
    simp
  · have he (j : Source) : (ε*(loading (.inr (.inl i)) j : ℝ))^2 =
        if j=.inr (.inl i) then ε^2 else 0 := by
      by_cases hj : j=.inr (.inl i) <;> simp [loading,hj]
    simp only [he]
    simp
  · have he (j : Source) : (ε*(loading (.inr (.inr (.inl iba))) j : ℝ))^2 =
        if j=.inr (.inr iba) then ε^2 else 0 := by
      by_cases hj : j=.inr (.inr iba) <;> simp [loading,hj]
    simp only [he]
    simp
  · simp [loading,sq_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An actual blank-start native run. The reference and its success are
absent from the constructor inputs. No state or clock is reset at S. -/
def experiment (P : Preparation) (arm : Arm) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) :
    StateExperiment Ω 4 2 Unit Unit Source where
  mind := mind ε
  admission := admission hε
  ground := G
  completed := hG
  world := world P arm hε hγ G
  start := ⟨fun _ ↦ start,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := ⟨P.H,P.horizon_positive.le⟩
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨inputCap ε γ,by
    unfold inputCap
    have := trainingReward_pos
    positivity⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε
  bound_pos := fun _ ↦ hε
  amp_bound := fun c _ _ _ _ ↦ loading_sq ε c

theorem experiment_blank (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment P arm hε hγ G hG).supportHistory ω).state 0 = 0 :=
  physicalGlobal_state_zero _

end
end MindFormal.ReceiptTiming
