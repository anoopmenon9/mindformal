import MindFormal.Example.A695LearningValue.HoldingPresence
import MindFormal.Tools.A695LearningValue.HoldingClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Holding
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq
variable {N S : ℕ} [NeZero N]

def readOn (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N)
    (z : ℝ × (Fin 2 → Unit → ℝ)) : ℝ :=
  HoldingClock.read h choose (fun b ↦ z.2 b ())

theorem readOn_lipschitz (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    ∃ K,LipschitzWith K (readOn h choose) := by
  obtain ⟨K,hK⟩ := HoldingClock.read_lipschitz h choose
  have hp : LipschitzWith 1 (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ fun b ↦ z.2 b ()) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro b
    have hs := (LipschitzWith.prod_snd : LipschitzWith 1
      (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ z.2)).dist_le_mul z w
    simp only [NNReal.coe_one,one_mul] at hs
    exact (dist_le_pi_dist (z.2 b) (w.2 b) ()).trans
      ((dist_le_pi_dist z.2 w.2 b).trans hs)
  exact ⟨_,hK.comp hp⟩

def scoreRead (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    C(NativeReadState 2 Unit,ℝ) :=
  ⟨fun z ↦ readOn h choose z.val,by
    obtain ⟨K,hK⟩ := readOn_lipschitz h choose
    exact hK.continuous.comp continuous_subtype_val⟩

theorem scoreRead_lipschitz (h : Fin (S + 1) → ℝ)
    (choose : Fin (S + 1) → Fin N) : ∃ K,LipschitzWith K (scoreRead h choose) := by
  obtain ⟨K,hK⟩ := readOn_lipschitz h choose
  exact ⟨_,hK.comp (LipschitzWith.subtype_val _)⟩

theorem scoreRead_growth (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ z,|scoreRead h choose z| ≤ K*(1+‖z.val‖) := by
  obtain ⟨K,hK⟩ := readOn_lipschitz h choose
  refine ⟨‖readOn h choose 0‖+K,add_nonneg (norm_nonneg _) K.coe_nonneg,fun z ↦ ?_⟩
  exact primitive_linear_growth hK z.val

theorem scoreRead_value_monotone (h : Fin (S + 1) → ℝ)
    (choose : Fin (S + 1) → Fin N) : ReadValueMonotone (scoreRead h choose) := by
  intro b t
  right
  intro x v a c hac
  apply HoldingClock.read_antitone h choose
  intro j
  cases t
  by_cases hj : j=b
  · subst j
    simpa using hac
  · simp only [Function.update_of_ne hj]
    exact le_rfl

/-- This adapter changes only the declared cubic presence, positive
learning rate, pause and finite antitone read. Its admission is primitive;
no native winner or retention property is assumed. -/
def withClock {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (P k rate rho bar : ℝ) (h : Fin (S + 1) → ℝ)
    (choose : Fin (S + 1) → Fin N) : EquationInstance N 2 Unit Unit J :=
  { I with
    presence := presence P k
    η := fun _ ↦ rate
    pause := fun c ↦ if c then rho else I.pause c
    reads := {I.reads with attention := scoreRead h choose,attentionBar := bar} }

theorem withClock_admitted {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {P k rate rho : ℝ} (hP : 0 ≤ P) (hk : 0 ≤ k) (hr : 0 < rate) (hρ : 0 < rho)
    (bar : ℝ) (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    InstanceAdmission (withClock I P k rate rho bar h choose) := by
  obtain ⟨K,hK⟩ := scoreRead_lipschitz h choose
  refine { A with
    learning_positive := fun _ ↦ hr
    pause_positive := by
      intro c
      cases c
      · exact A.pause_positive false
      · exact hρ
    regular := {A.regular with
      presence := lipschitzOnBalls_of_locallyLipschitz (presence_local P k) _}
    presence_differentiable := fun r _ ↦
      (presence_deriv P k r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular P k
    presence_growth := presence_growth hP k
    presence_nonnegative := fun r _ ↦ (presence_bounds hP k r).1
    presence_monotone := (presence_monotone hP hk).monotoneOn _
    presence_zero := presence_zero P k
    attention_bounded_lipschitz := fun _ _ ↦ ⟨K,hK.lipschitzOnWith⟩
    attention_lipschitz := hK.locallyLipschitz
    attention_growth := scoreRead_growth h choose
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := scoreRead_value_monotone h choose }

end
end MindFormal.A695LearningValue.Holding
