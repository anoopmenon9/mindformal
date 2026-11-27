import MindFormal.Example.A617PaperConsumers.BankMatrixEnclosure
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Billed := (Fin 32 × Fin 32) ⊕ Fin 32
def billedRow : Billed → Coord
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

theorem billed_row_square (s : ℝ) (d : Billed) :
    loadNormSq ((constant_noise s).matrix (billedRow d)) = s ^ 2 := by
  cases d <;> simp [loadNormSq, constant_noise, loading, billedRow, apply_ite]

theorem billed_row_ne_zero {s : ℝ} (hs : 0 < s) (d : Billed) :
    (constant_noise s).matrix (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  cases d <;> simp [constant_noise, loading, billedRow] at hh <;> linarith

theorem billed_price {s : ℝ} (hs : 0 < s) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed ↦
      (constant_noise s).matrix (billedRow d) ≠ 0),
      2 * Real.exp (-(noiseBudget ^ 2 /
        (2 * loadNormSq ((constant_noise s).matrix (billedRow d)) * 25)))) =
      2112 * Real.exp (-(noiseBudget ^ 2 / (50 * s ^ 2))) := by
  have hf : Finset.univ.filter (fun d : Billed ↦
      (constant_noise s).matrix (billedRow d) ≠ 0) = Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_row_ne_zero hs d
  rw [hf]
  simp only [billed_row_square, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show 2 * s ^ 2 * (25 : ℝ) = 50 * s ^ 2 by ring]
  ring

def noiseScale (p : ℝ) : ℝ := noiseBudget / Real.sqrt (50 * Real.log (2112 / p))

theorem noiseScale_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < noiseScale p := by
  have hq : 1 < (2112 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  exact div_pos (by norm_num [noiseBudget]) (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (Real.log_pos hq)))

theorem noiseScale_sq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    noiseScale p ^ 2 = noiseBudget ^ 2 / (50 * Real.log (2112 / p)) := by
  have hq : 1 < (2112 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  rw [noiseScale, div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos hq).le)]

theorem exact_noise_bill {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    2112 * Real.exp (-(noiseBudget ^ 2 / (50 * noiseScale p ^ 2))) = p := by
  have hq : 1 < (2112 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (2112 / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : noiseBudget ^ 2 / (50 * noiseScale p ^ 2) = Real.log (2112 / p) := by
    rw [noiseScale_sq hp hp1]
    have hn : noiseBudget ≠ 0 := by norm_num [noiseBudget]
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2112 / p)]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B)
local notation "E" => experimentWorld noise hs B hB H W

/-- Only activity and relation rows are charged: bounded value effects and
the pathwise gain argument cover every signed value realization. The 2112
factor is twice the 1056 selected original independent nonzero rows. -/
theorem original_budget_event (hH : (25 : ℝ≥0) ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      B.μ.real goodᶜ ≤ 2112 * Real.exp (-(noiseBudget ^ 2 / (50 * noise ^ 2))) ∧
      ∀ ω ∈ good, (E).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ r ∈ Icc (0 : ℝ) 25, ∀ d : Billed,
          |((E).supportHistory ω).driver r.toNNReal (billedRow d)| ≤ noiseBudget := by
  have := B.probability
  let bad := (E).ownExcursion billedRow (fun _ ↦ noiseBudget) (fun _ ↦ 0) 25
  let good := {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∩ badᶜ
  have hτ := isStoppingTime_const B.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂B.μ, (0 : ℝ≥0) + 25 ≤ (E).horizon :=
    Eventually.of_forall (fun _ ↦ by
      change (0 : ℝ≥0) + 25 ≤ H
      simpa only [zero_add] using hH)
  have hbad := (E).ownExcursion_measurable (constant_noise noise) billedRow
    (fun _ ↦ noiseBudget) hτ 25 hhor
  have hgood : MeasurableSet good :=
    ((B.filtration.le 0) _
      (physicalBrownian_good_measurable (E).own.data.toPhysicalNoiseData)).inter hbad.compl
  have he : goodᶜ =ᵐ[B.μ] bad := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hω
    exact propext (by simp only [good, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
      hω, true_and, not_not])
  have hb := (E).ownExcursion_probability (constant_noise noise) billedRow
    (fun _ ↦ noiseBudget) (fun _ ↦ by norm_num [noiseBudget]) hτ 25 (by norm_num) hhor
  change B.μ.real bad ≤ ∑ d ∈ Finset.univ.filter (fun d : Billed ↦
    (constant_noise noise).matrix (billedRow d) ≠ 0),
    2 * Real.exp (-(noiseBudget ^ 2 /
      (2 * loadNormSq ((constant_noise noise).matrix (billedRow d)) * 25))) at hb
  rw [billed_price hs] at hb
  refine ⟨good, hgood, (measureReal_congr he).trans_le hb, ?_⟩
  intro ω hω
  refine ⟨hω.1, ?_⟩
  intro r hr d
  have hh := (E).driver_of_no_excursion billedRow (fun _ ↦ noiseBudget)
    hω.1 hω.2 (by simpa using hr) d
  simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hh

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
