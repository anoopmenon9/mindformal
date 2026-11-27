import MindFormal.Example.A705SupportPrograms.SharedMind
import MindFormal.Example.A617PaperConsumers.FormationNoise

set_option linter.style.header false
set_option linter.style.longLine false

/-! The shared completion's one original tube: every one of the fifty-four activity, relation and
value innovations stays within `b` through the horizon, on one event of failure at most
`108 exp(-b²/(2s²H))`, charged once. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (Billed billedRow)

/-- The shared completion's constant loadings. -/
def constantNoise (s : ℝ) : ConstantInstanceNoise (mind s) :=
  ⟨fun c j ↦ s * A617PaperConsumers.Formation.loading c j, fun _ ↦ rfl⟩

theorem billed_square (s : ℝ) (d : Billed) :
    loadNormSq ((constantNoise s).matrix (billedRow d)) = s ^ 2 := by
  rcases d with d | (d | d) <;>
    simp [loadNormSq, constantNoise, A617PaperConsumers.Formation.loading, billedRow, apply_ite]

theorem billed_ne_zero {s : ℝ} (hs : 0 < s) (d : Billed) :
    (constantNoise s).matrix (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  rcases d with d | (d | d) <;>
    simp [constantNoise, A617PaperConsumers.Formation.loading, billedRow] at hh <;> linarith

theorem billed_bill (b : ℝ) {s : ℝ} (hs : 0 < s) (H : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed ↦ (constantNoise s).matrix (billedRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq ((constantNoise s).matrix (billedRow d)) * H)))) =
      108 * Real.exp (-(b ^ 2 / (2 * s ^ 2 * H))) := by
  have hf : Finset.univ.filter (fun d : Billed ↦ (constantNoise s).matrix (billedRow d) ≠ 0) =
      Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_ne_zero hs d
  rw [hf]
  simp only [billed_square, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  norm_num
  ring

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (H : ℝ≥0)
  (W : ConstructedWorld (mind amplitude) B)
local notation "E" => experimentWorld amplitude amplitude_pos B hB H W

/-- The one original tube of the shared completion's run, charged once. -/
theorem tube_event {b : ℝ} (hb : 0 < b) (hH : 0 < (H : ℝ)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      B.μ.real goodᶜ ≤ 108 * Real.exp (-(b ^ 2 / (2 * amplitude ^ 2 * H))) ∧
      ∀ ω ∈ good, (E).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ r ∈ Icc (0 : ℝ) H, ∀ d : Billed,
          |((E).supportHistory ω).driver r.toNNReal (billedRow d)| ≤ b := by
  have := B.probability
  let bad := (E).ownExcursion billedRow (fun _ ↦ b) (fun _ ↦ 0) H
  let good := {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∩ badᶜ
  have hτ := isStoppingTime_const B.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂B.μ, (0 : ℝ≥0) + H ≤ (E).horizon :=
    Eventually.of_forall (fun _ ↦ by change (0 : ℝ≥0) + H ≤ H; simp)
  have hbad := (E).ownExcursion_measurable (constantNoise amplitude) billedRow
    (fun _ ↦ b) hτ H hhor
  have hgood : MeasurableSet good :=
    ((B.filtration.le 0) _
      (physicalBrownian_good_measurable (E).own.data.toPhysicalNoiseData)).inter hbad.compl
  have he : goodᶜ =ᵐ[B.μ] bad := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hω
    exact propext (by simp only [good, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
      hω, true_and, not_not])
  have hbd := (E).ownExcursion_probability (constantNoise amplitude) billedRow
    (fun _ ↦ b) (fun _ ↦ hb) hτ H hH hhor
  change B.μ.real bad ≤ ∑ d ∈ Finset.univ.filter (fun d : Billed ↦
    (constantNoise amplitude).matrix (billedRow d) ≠ 0),
    2 * Real.exp (-(b ^ 2 /
      (2 * loadNormSq ((constantNoise amplitude).matrix (billedRow d)) * H))) at hbd
  rw [billed_bill b amplitude_pos H] at hbd
  refine ⟨good, hgood, (measureReal_congr he).trans_le hbd, ?_⟩
  intro ω hω
  refine ⟨hω.1, ?_⟩
  intro r hr d
  have hh := (E).driver_of_no_excursion billedRow (fun _ ↦ b)
    hω.1 hω.2 (by simpa using hr) d
  simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hh

/-- 06.16's bill: at `b = 1/2000` through `49.25` the tube fails with probability below
`6.2·10⁻¹⁶`. -/
theorem runtime_bill :
    108 * Real.exp (-((1 / 2000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (197 / 4)))) < 62 / 10 ^ 17 := by
  have h1 : Real.exp (-((1 / 2000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (197 / 4)))) ≤ Real.exp (-40) :=
    Real.exp_le_exp.mpr (by unfold amplitude; norm_num)
  have h2 : Real.exp (-1) < (3679 / 10000 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have h3 := pow_le_pow_left₀ (Real.exp_pos (-1)).le h2.le 40
  have he : Real.exp (-40) = Real.exp (-1) ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (3679 / 10000 : ℝ) ^ 40 < 62 / 10 ^ 17 / 108 := by norm_num
  rw [he] at h1
  nlinarith

end
end MindFormal.A705SupportPrograms.Shared
