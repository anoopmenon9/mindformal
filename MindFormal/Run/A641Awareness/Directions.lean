import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.Writing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set
open scoped BigOperators

theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [ψ.zero_of_nonpos a ha]
    exact ψ.nonneg b
  · by_cases he : a=b
    · simp [he]
    · exact (ψ.increasing (lt_of_not_ge ha) (lt_of_lt_of_le (lt_of_not_ge ha) hab)
        (lt_of_le_of_ne hab he)).le

theorem own_target_mono {C : Type*} [Fintype C]
    (σ g : ℝ) (hσ : 0 < σ) (S S' : C → ℝ) (hS : ∀ j,0 ≤ S j)
    (hS' : ∀ j,0 ≤ S' j) (i : C) (hi : S i ≤ S' i)
    (hother : ∀ j,j ≠ i → S' j=S j) :
    normalizedTarget σ g S i ≤ normalizedTarget σ g S' i := by
  classical
  let rest := σ+∑ j ∈ Finset.univ.erase i,S j
  have hr : 0 < rest := add_pos_of_pos_of_nonneg hσ
    (Finset.sum_nonneg (fun j _ ↦ hS j))
  have hp : pool σ S=S i+rest := by
    unfold pool rest
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have hp' : pool σ S'=S' i+rest := by
    unfold pool rest
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : (∑ j ∈ Finset.univ.erase i,S' j)=(∑ j ∈ Finset.univ.erase i,S j) :=
      Finset.sum_congr rfl (fun j hj ↦ hother j (Finset.mem_erase.mp hj).1)
    rw [he]
    ring
  unfold normalizedTarget
  rw [hp,hp']
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (hS i) hr)
    (add_pos_of_nonneg_of_pos (hS' i) hr)]
  nlinarith

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  (I : EquationInstance N n T Λ J) (H : InstanceAdmission I)

include H

theorem input_target_direction (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (hq : ∀ j,q j ∈ ({0,1}:Set ℝ)) (i : Fin N)
    {u' : ℝ} (hinc : u i ≤ u') :
    I.drive (u i) (q i) (mindValue s i) ≤ I.drive u' (q i) (mindValue s i) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i ≤
      normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (Function.update u i u') q s) i := by
  have hd := H.drive_input_monotone (q i) (hq i) (mindValue s i)
    (hu i) ((hu i).trans hinc) hinc
  refine ⟨hd,?_⟩
  apply own_target_mono I.activity.σ I.activity.g I.activity.σ_pos _ _
    (fun _ ↦ I.transform.nonneg _) (fun _ ↦ I.transform.nonneg _) i
  · apply transform_monotone
    simp only [rawInput,EquationInstance.drift,Function.update_self]
    linarith
  · intro j hj
    simp only [rawInput,EquationInstance.drift,
      Function.update_of_ne hj]

theorem value_magnitude_direction {u q : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ ({0,1}:Set ℝ)) (v w : Fin n → T → ℝ)
    (hmag : ∀ b t,|v b t| ≤ |w b t|) : I.drive u q v ≤ I.drive u q w :=
  H.drive_magnitude_monotone u hu q hq v w hmag

theorem gain_magnitude_direction (z z' : T → Fin n → ℝ)
    (hz : ∀ a b,|z a b| ≤ |z' a b|) (factor : ℝ) :
    I.gain (fun a b ↦ |z a b|) ≤ I.gain (fun a b ↦ |z' a b|) ∧
    (I.gain (fun a b ↦ |z' a b|)*factor-
      I.gain (fun a b ↦ |z a b|)*factor =
      (I.gain (fun a b ↦ |z' a b|)-I.gain (fun a b ↦ |z a b|))*factor) := by
  exact ⟨H.gain_monotone (fun a b ↦ abs_nonneg _) (fun a b ↦ abs_nonneg _) hz,
    by ring⟩

omit H

omit [Fintype T] [Fintype J] in
theorem value_rate_direction (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (rates : Fin n → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift {I.drift with η:=rates} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))=
      (rates b-I.η b)*I.presence (mindTrace s i)*
        I.response (assembledResidual I.drift u s a) b := by
  change I.presence (mindTrace s i)*rates b*I.response (assembledResidual I.drift u s a) b-
    I.presence (mindTrace s i)*I.η b*I.response (assembledResidual I.drift u s a) b=
      (rates b-I.η b)*I.presence (mindTrace s i)*
        I.response (assembledResidual I.drift u s a) b
  ring

omit [Fintype T] [Fintype J] in
theorem beta_direction (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (β' : ℝ) (i j : Fin N) :
    assembledDrift {I.drift with β:=β'} u q s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j))=
      (β'-I.β)*(mindActivity s i*(I.presence (mindTrace s j)-mindRelation s i j)-
        I.presence (mindTrace s j)*(I.drive (u i) (q i) (mindValue s i)-
          ∑ l,mindRelation s i l*mindActivity s l))*
        I.gain (fun a b ↦ |assembledResidual I.drift u s a b|) := by
  dsimp only [assembledDrift,Sum.elim,EquationInstance.drift,
    assembledResidual,assembledPresenceRate]
  ring

end
end MindFormal.A641Awareness
