import MindFormal.Example.A617Choice.TrainingGeneralScaledBudget
import MindFormal.Tools.A617Choice.TrainingFiniteTuning
import MindFormal.Tools.A617Choice.TrainingGeneralValues

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {A ε L σ η γ s t M K V D X : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hs : 0 < s)
    (ht : 0 < t) (ht1 : t < 1)
local notation "P" => parameters (d := d) A ε L σ η γ s t hA hA1 hε hL hσ hη hγ hs ht ht1
local notation "rates" => (fun b : Fin 2 ↦ ite (b = 0) η (2 * η))

/-- The numerical scaling tests instantiate every field of the native
training certificate, including the full computed-reference caps. -/
def certificateOfScaledTests {q : ℝ} (hq : 0 ≤ q)
    (reward : Fin 2 → Fin d → ℝ) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hK : 0 < K) (hV : 0 < V) (hM : 0 ≤ M)
    (hr : ∀ b i, 0 ≤ reward b i ∧ reward b i ≤ D)
    (hx : A + 2 * t ≤ X) (hsat : (d + 3 : ℝ) * K * X * t < ε) (hDL : D / A ≤ L)
    (hc : Training.GeneralTuning.ceiling A ε rates reward (Training.resetGenerator q hq)
      (fun _ ↦ 1 / (d : ℝ)) t ≤ M)
    (hw : M + Training.GeneralTuning.error A ε L σ η D X K V reward
      (Training.resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) t < K)
    (hv : M + Training.GeneralTuning.error A ε L σ η D X K V reward
      (Training.resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) t < V) :
    TrainingCertificate P reward (Training.resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) (1 / t ^
      4) := by
  let Q := Training.resetGenerator q hq (I := Fin d)
  let π : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
  have hκ : (t ^ 2) / (P).dp = t := by dsimp [parameters, scaledParameters]; field_simp
  have he := scaled_error hA hA1 hε hL hσ hη hγ hs ht ht1 reward Q π D X K V
  have hbound (a : ℝ) (ha : a ∈ Icc 0 (1 / t ^ 4)) (c : Slow d) :
      |(block P (1 / t)).reference reward Q π (P).base.activity.ν
        (1 - (P).base.activity.g) a c| ≤ M := by
    apply ((block P (1 / t)).reference_coordinate_bound reward Q π
      (P).base.activity.ν (1 - (P).base.activity.g) (by positivity) ha c).trans
    rw [scaled_reference_ceiling hA hA1 hε hL hσ hη hγ hs ht ht1]
    exact hc
  have hbranch (a : ℝ) (ha : a ∈ Icc 0 (1 / t ^ 4)) (i : Fin (d + 3)) :
      0 ≤ (block P (1 / t)).reference reward Q π (P).base.activity.ν
        (1 - (P).base.activity.g) a (.inr (i, 0)) ∧
      (block P (1 / t)).reference reward Q π (P).base.activity.ν
        (1 - (P).base.activity.g) a (.inr (i, 0)) ≤ L := by
    rw [scaled_block hA hA1 hε hL hσ hη hγ hs ht ht1]
    norm_num only [parameters, scaledParameters, sub_sub_cancel]
    have hh := Training.GeneralTuning.reference_value_bounds hA hq hD ε rates
      (fun b ↦ by split_ifs <;> positivity)
      t reward hr ha.1 i 0
    exact ⟨hh.1, hh.2.trans hDL⟩
  exact {
    U := 1 / t
    D := D
    εA := t ^ 2
    X := X
    K := K
    V := V
    bx := t
    bw := t
    bv := t
    Kbar := M
    Vbar := M
    z := fun _ ↦ t
    U_pos := by positivity
    D_nonneg := hD
    εA_pos := by positivity
    X_nonneg := hX
    K_pos := hK
    V_pos := hV
    bx_pos := ht
    bw_pos := ht
    bv_pos := ht
    Kbar_nonneg := hM
    Vbar_nonneg := hM
    z_pos := fun _ ↦ ht
    reward_bounds := hr
    activity_cap := by norm_num only [parameters, scaledParameters, sub_sub_cancel]; exact hx
    saturation := by
      change (d + 3 : ℝ) * K * X < (1 / t) * ε
      have hh := (lt_div_iff₀ ht).2 hsat
      simpa only [div_eq_mul_inv, mul_comm, mul_one] using hh
    relation_reference := fun a ha i j ↦ hbound a ha (.inl (i, j))
    value_reference := fun a ha i b ↦ hbound a ha (.inr (i, b))
    affine_branch := hbranch
    relation_close := by rw [hκ, he]; exact hw
    value_close := by rw [hκ, he]; exact hv }

end
end MindFormal.A617Choice.TrainingFamily.General
