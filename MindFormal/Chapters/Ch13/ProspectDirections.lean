import MindFormal.Chapters.Ch13.ProspectFields
import MindFormal.Chapters.Ch12.Directions
import MindFormal.Equations.NativeComparison
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set Filter
open scoped BigOperators Topology NNReal
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

theorem pointwise_balances (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hx : ∀ i, 0 ≤ mindActivity s i) (hr : ∀ i, 0 ≤ mindTrace s i)
    (hu : ∀ i, 0 ≤ u i) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response
        (fun b' ↦ I.drift.reward u b' - ∑ j,
          I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ i, 0 < mindActivity s i →
      ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, mindRelation s i j =
          ((1-I.β)*I.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i) /
          (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)*I.presence (mindTrace s j))) ∧
    (∀ i, mindActivity s i = 0 →
      ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ j, mindRelation s i j * mindActivity s j = I.drive (u i) (q i) (mindValue s i))) ∧
    (assembledDrift I.drift u q s = 0 → ∀ i, 0 < mindActivity s i →
      ∀ j, 0 ≤ mindRelation s i j) ∧
    (∀ (_uniqueZero : ∀ z, I.response z = 0 ↔ z = 0) (a : T) (i : Fin N),
      0 < I.presence (mindTrace s i) →
      ((∀ b, I.presence (mindTrace s i) * I.response
        (fun b' ↦ I.drift.reward u b' - ∑ j,
          I.presence (mindTrace s j)/I.τ a * mindValue s j b' a) b = 0) ↔
        ∀ b, (∑ j, I.presence (mindTrace s j)/I.τ a * mindValue s j b a) = I.drift.reward u b)) := by
  have hL : 0 ≤ presenceLoad I.drift s := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (A.presence_nonnegative _ (hr j)) (hx j)
  have hactive := fun i hi ↦ active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hi hL
  refine ⟨drift_zero_iff A u q s, hactive,
    fun i hi ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hi, ?_, ?_⟩
  · intro h i hi j
    rw [((hactive i hi).mp (((drift_zero_iff A u q s).mp h).2.2.1 i)) j]
    exact mul_nonneg (div_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr A.binding_lt_one.le)
        (A.drive_nonnegative _ (hu i) _ (hq i) _)) (mul_nonneg A.binding_positive.le (hx i)))
      (add_nonneg (mul_nonneg A.binding_positive.le (hx i))
        (mul_nonneg (sub_nonneg.mpr A.binding_lt_one.le) hL)))
      (A.presence_nonnegative _ (hr j))
  · intro uniqueZero a i hp
    constructor
    · intro h
      have hz : I.response (fun b' ↦ I.drift.reward u b' - ∑ j,
          I.presence (mindTrace s j)/I.τ a * mindValue s j b' a) = 0 := by
        funext b
        exact (mul_eq_zero.mp (h b)).resolve_left hp.ne'
      have hz' := (uniqueZero _).mp hz
      intro b
      have hh := congrFun hz' b
      exact (sub_eq_zero.mp hh).symm
    · intro h b
      have hz : (fun b' ↦ I.drift.reward u b' - ∑ j,
          I.presence (mindTrace s j)/I.τ a * mindValue s j b' a) = 0 := by
        funext b'; simp [h b']
      rw [hz, A.response_zero]
      simp

omit [Fintype T] [Fintype J] in
theorem gain_direction (I : EquationInstance N n T Λ J)
    (M2 : (T → Fin n → ℝ) → ℝ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (h_gain : currentGain I.drift u s < M2 (fun a b ↦ |assembledResidual I.drift u s a b|)) :
    let change := assembledDrift (I.withRates M2 I.η).drift u q s (.inl (i,j)) -
      assembledDrift I.drift u q s (.inl (i,j))
    change = (M2 (fun a b ↦ |assembledResidual I.drift u s a b|)-currentGain I.drift u s)*
      structuralBracket I.drift u q s i j ∧
    (0 < change ↔ 0 < structuralBracket I.drift u q s i j) ∧
    (change < 0 ↔ structuralBracket I.drift u q s i j < 0) := by
  dsimp only
  rw [(gain_write_change I M2 u q s).1 i j]
  exact ⟨rfl, mul_pos_iff_of_pos_left (sub_pos.mpr h_gain), by
    simpa using (mul_lt_mul_iff_right₀ (sub_pos.mpr h_gain) :
      _ * structuralBracket I.drift u q s i j < _ * 0 ↔
        structuralBracket I.drift u q s i j < 0)⟩

omit [Fintype T] [Fintype J] in
theorem value_rate_direction (I : EquationInstance N n T Λ J) (η2 : Fin n → ℝ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift (I.withRates I.gain η2).drift u q s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) =
        (η2 b-I.η b)*I.presence (mindTrace s i)*I.response (assembledResidual I.drift u s a) b := by
  rw [valueDrift_eq,valueDrift_eq]
  change I.presence _ * η2 b * I.response (assembledResidual I.drift u s a) b -
    I.presence _ * I.η b * I.response (assembledResidual I.drift u s a) b = _
  ring

theorem magnitude_drive (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (u q : ℝ) (v w : Fin n → T → ℝ) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (h_magnitude : ∀ b a, |v b a| ≤ |w b a|) : I.drive u q v ≤ I.drive u q w :=
  A.drive_magnitude_monotone u hu q hq v w h_magnitude

theorem signed_read_directions (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (b : Fin n) (a : T) :
    (∀ (x : ℝ≥0) (v : Fin n → T → ℝ) (r s : ℝ), r ≤ s →
      I.reads.output ⟨(x,Function.update v b (Function.update (v b) a r)),x.coe_nonneg⟩ ≤
        I.reads.output ⟨(x,Function.update v b (Function.update (v b) a s)),x.coe_nonneg⟩ ∧
      (I.reads.actionBar ≤ I.reads.output ⟨(x,Function.update v b (Function.update (v b) a r)),x.coe_nonneg⟩ →
        I.reads.actionBar ≤ I.reads.output ⟨(x,Function.update v b (Function.update (v b) a s)),x.coe_nonneg⟩)) ∨
    (∀ (x : ℝ≥0) (v : Fin n → T → ℝ) (r s : ℝ), r ≤ s →
      I.reads.output ⟨(x,Function.update v b (Function.update (v b) a s)),x.coe_nonneg⟩ ≤
        I.reads.output ⟨(x,Function.update v b (Function.update (v b) a r)),x.coe_nonneg⟩ ∧
      (I.reads.actionBar ≤ I.reads.output ⟨(x,Function.update v b (Function.update (v b) a s)),x.coe_nonneg⟩ →
        I.reads.actionBar ≤ I.reads.output ⟨(x,Function.update v b (Function.update (v b) a r)),x.coe_nonneg⟩)) := by
  rcases A.output_value_monotone b a with h | h
  · exact Or.inl (fun x v r s hrs ↦ ⟨h x v hrs, fun hq ↦ hq.trans (h x v hrs)⟩)
  · exact Or.inr (fun x v r s hrs ↦ ⟨h x v hrs, fun hq ↦ hq.trans (h x v hrs)⟩)

end
end MindFormal.Prospect
