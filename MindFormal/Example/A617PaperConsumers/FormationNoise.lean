import MindFormal.Example.A617PaperConsumers.FormationWorld
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Billed := (Fin 6 × Fin 6) ⊕ (Fin 6 ⊕ (Fin 6 × Fin 2 × Unit))
def billedRow : Billed → Coord
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr ibt) => .inr (.inr (.inl ibt))

theorem billed_row_square (ε s : ℝ) (d : Billed) :
    loadNormSq ((constant_noise ε s).matrix (billedRow d)) = s ^ 2 := by
  rcases d with d | (d | d) <;> simp [loadNormSq, constant_noise, loading, billedRow, apply_ite]

theorem billed_row_ne_zero (ε : ℝ) {s : ℝ} (hs : 0 < s) (d : Billed) :
    (constant_noise ε s).matrix (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  rcases d with d | (d | d) <;> simp [constant_noise, loading, billedRow] at hh <;> linarith

theorem billed_price (ε b : ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed ↦
      (constant_noise ε s).matrix (billedRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 /
        (2 * loadNormSq ((constant_noise ε s).matrix (billedRow d)) * horizon)))) =
      108 * Real.exp (-(b ^ 2 / ((140183 / 5) * s ^ 2))) := by
  have hf : Finset.univ.filter (fun d : Billed ↦
      (constant_noise ε s).matrix (billedRow d) ≠ 0) = Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_row_ne_zero ε hs d
  rw [hf]
  simp only [billed_row_square, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  norm_num [horizon]
  rw [show (2 : ℝ) * s ^ 2 * ((140183 : ℝ) / 10) = (140183 / 5) * s ^ 2 by ring]
  ring

def noiseScale (b p : ℝ) : ℝ := b / Real.sqrt ((140183 / 5) * Real.log (108 / p))

theorem noiseScale_pos {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (hp1 : p < 1) : 0 < noiseScale b p := by
  have hq : 1 < (108 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  exact div_pos hb (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (Real.log_pos hq)))

theorem noiseScale_sq {b p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    noiseScale b p ^ 2 = b ^ 2 / ((140183 / 5) * Real.log (108 / p)) := by
  have hq : 1 < (108 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  rw [noiseScale, div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos hq).le)]

theorem exact_noise_bill {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (hp1 : p < 1) :
    108 * Real.exp (-(b ^ 2 / ((140183 / 5) * noiseScale b p ^ 2))) = p := by
  have hq : 1 < (108 : ℝ) / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (108 / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : b ^ 2 / ((140183 / 5) * noiseScale b p ^ 2) = Real.log (108 / p) := by
    rw [noiseScale_sq hp hp1]
    have hn : b ≠ 0 := hb.ne'
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 108 / p)]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]
  (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (W : ConstructedWorld (mind ε noise) B)
local notation "E" => experimentWorld ε noise hε hs B hB horizon W

/-- The original full 54-row event is charged once per word history.
Both activity and value innovations remain positive, as do all relation rows. -/
theorem original_budget_event {b : ℝ} (hb : 0 < b) :
    ∃ good : Set Ω, MeasurableSet good ∧
      B.μ.real goodᶜ ≤ 108 * Real.exp (-(b ^ 2 / ((140183 / 5) * noise ^ 2))) ∧
      ∀ ω ∈ good, (E).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ r ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
          |((E).supportHistory ω).driver r.toNNReal (billedRow d)| ≤ b := by
  have := B.probability
  let bad := (E).ownExcursion billedRow (fun _ ↦ b) (fun _ ↦ 0) horizon
  let good := {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∩ badᶜ
  have hτ := isStoppingTime_const B.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂B.μ, (0 : ℝ≥0) + horizon ≤ (E).horizon :=
    Eventually.of_forall (fun _ ↦ by change (0 : ℝ≥0) + horizon ≤ horizon; simp)
  have hbad := (E).ownExcursion_measurable (constant_noise ε noise) billedRow
    (fun _ ↦ b) hτ horizon hhor
  have hgood : MeasurableSet good :=
    ((B.filtration.le 0) _
      (physicalBrownian_good_measurable (E).own.data.toPhysicalNoiseData)).inter hbad.compl
  have he : goodᶜ =ᵐ[B.μ] bad := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hω
    exact propext (by simp only [good, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
      hω, true_and, not_not])
  have hb := (E).ownExcursion_probability (constant_noise ε noise) billedRow
    (fun _ ↦ b) (fun _ ↦ hb) hτ horizon (by norm_num [horizon]) hhor
  change B.μ.real bad ≤ ∑ d ∈ Finset.univ.filter (fun d : Billed ↦
    (constant_noise ε noise).matrix (billedRow d) ≠ 0),
    2 * Real.exp (-(b ^ 2 /
      (2 * loadNormSq ((constant_noise ε noise).matrix (billedRow d)) * horizon))) at hb
  rw [billed_price ε b hs] at hb
  refine ⟨good, hgood, (measureReal_congr he).trans_le hb, ?_⟩
  intro ω hω
  refine ⟨hω.1, ?_⟩
  intro r hr d
  have hh := (E).driver_of_no_excursion billedRow (fun _ ↦ b)
    hω.1 hω.2 (by simpa using hr) d
  simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hh

end
end MindFormal.A617PaperConsumers.Formation
