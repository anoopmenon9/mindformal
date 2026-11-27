import MindFormal.Example.A705SupportPrograms.SharedNoise
import MindFormal.Run.A705SupportPrograms.ActivityCells

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's original-noise event `G_H(.00005, .00005)` through `H = 14018.3`: every relation and
value innovation within `.00005` of zero, and every activity innovation within `5·10⁻⁸` of its value
at the start of each of the `1401830` cells of length `1/100`; failure below `3.493·10⁻¹⁴`, charged
once. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The relation and value rows. -/
abbrev RelVal := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 2 × Unit)

def relValRow : RelVal → Coord
  | .inl ij => .inl ij
  | .inr ibt => .inr (.inr (.inl ibt))

def actRow (i : Fin 6) : Coord := .inr (.inl i)

/-- The number of cells through `14018.3`. -/
def cellCount : ℕ := 1401830

theorem relVal_bill (b : ℝ) {s : ℝ} (hs : 0 < s) (H : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : RelVal ↦ (constantNoise s).matrix (relValRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq ((constantNoise s).matrix (relValRow d)) * H)))) =
      96 * Real.exp (-(b ^ 2 / (2 * s ^ 2 * H))) := by
  have hsq (d : RelVal) : loadNormSq ((constantNoise s).matrix (relValRow d)) = s ^ 2 := by
    rcases d with d | d <;>
      simp [loadNormSq, constantNoise, A617PaperConsumers.Formation.loading, relValRow, apply_ite]
  have hne (d : RelVal) : (constantNoise s).matrix (relValRow d) ≠ 0 := by
    intro he
    have hh := congrFun he (relValRow d)
    rcases d with d | d <;>
      simp [constantNoise, A617PaperConsumers.Formation.loading, relValRow] at hh <;> linarith
  have hf : Finset.univ.filter (fun d : RelVal ↦ (constantNoise s).matrix (relValRow d) ≠ 0) =
      Finset.univ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hne d
  rw [hf]
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
  norm_num
  ring

theorem act_bill (b : ℝ) {s : ℝ} (hs : 0 < s) (h : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : Fin 6 ↦ (constantNoise s).matrix (actRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq ((constantNoise s).matrix (actRow d)) * h)))) =
      12 * Real.exp (-(b ^ 2 / (2 * s ^ 2 * h))) := by
  have hsq (d : Fin 6) : loadNormSq ((constantNoise s).matrix (actRow d)) = s ^ 2 := by
    simp [loadNormSq, constantNoise, A617PaperConsumers.Formation.loading, actRow, apply_ite]
  have hne (d : Fin 6) : (constantNoise s).matrix (actRow d) ≠ 0 := by
    intro he
    have hh := congrFun he (actRow d)
    simp [constantNoise, A617PaperConsumers.Formation.loading, actRow] at hh; linarith
  have hf : Finset.univ.filter (fun d : Fin 6 ↦ (constantNoise s).matrix (actRow d) ≠ 0) =
      Finset.univ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hne d
  rw [hf]
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- 06.14's bill: `96e^{-b²/(2ε²H)} + 12·1401830·e^{-50} < 3.493·10⁻¹⁴`. -/
theorem formation_bill :
    96 * Real.exp (-((1 / 20000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (140183 / 10)))) +
      cellCount * (12 * Real.exp (-((5 / 10 ^ 8 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (1 / 100))))) <
      3493 / 10 ^ 17 := by
  have h2 : Real.exp (-1) ≤ (3679 / 10000 : ℝ) := exp_neg_one_le
  have hE (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (3679 / 10000 : ℝ) ^ n := by
    rw [show (-(n : ℝ)) = n * (-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  have hc : Real.exp (-((5 / 10 ^ 8 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (1 / 100)))) = Real.exp (-(50 : ℕ)) := by
    congr 1; unfold amplitude; norm_num
  -- 35.668 > 35.66: split as e^{-35} e^{-0.66}
  have hr : Real.exp (-((1 / 20000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (140183 / 10)))) ≤
      Real.exp (-(35 : ℕ)) * Real.exp (-(66 / 100)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; unfold amplitude; norm_num
  have h66 : Real.exp (-(66 / 100 : ℝ)) ≤ 52 / 100 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h22 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 22 / 100)
    have hcube : Real.exp (66 / 100 : ℝ) = Real.exp (22 / 100) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    have h0 : (0 : ℝ) ≤ 1 + 22 / 100 + (22 / 100) ^ 2 / 2 := by norm_num
    have hc3 := pow_le_pow_left₀ h0 h22 3
    nlinarith
  rw [hc]
  have h35 := hE 35
  have h50 := hE 50
  have hp35 := Real.exp_pos (-(35 : ℕ) : ℝ)
  have hm := mul_le_mul h35 h66 (Real.exp_pos _).le (by positivity)
  have hnum : 96 * ((3679 / 10000 : ℝ) ^ 35 * (52 / 100)) + (1401830 : ℝ) * (12 * (3679 / 10000 : ℝ) ^ 50) <
      3493 / 10 ^ 17 := by norm_num
  unfold cellCount
  push_cast
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (H : ℝ≥0)
  (W : ConstructedWorld (mind amplitude) B)
local notation "E" => experimentWorld amplitude amplitude_pos B hB H W

/-- The event: the solver's set, the relation/value tube and every cell's activity excursion. -/
theorem formation_event (hH : (H : ℝ) = 140183 / 10) :
    ∃ good : Set Ω, MeasurableSet good ∧
      B.μ.real goodᶜ ≤ 96 * Real.exp (-((1 / 20000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (140183 / 10)))) +
        cellCount * (12 * Real.exp (-((5 / 10 ^ 8 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (1 / 100))))) ∧
      ∀ ω ∈ good, (E).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ r ∈ Icc (0 : ℝ) H, ∀ d : RelVal,
          |((E).supportHistory ω).driver r.toNNReal (relValRow d)| ≤ 1 / 20000) ∧
        (∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
          |((E).supportHistory ω).driver r.toNNReal (actRow i) -
            ((E).supportHistory ω).driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8) := by
  have := B.probability
  let tube := (E).ownExcursion relValRow (fun _ ↦ 1 / 20000) (fun _ ↦ 0) H
  let cell (k : ℕ) := (E).ownExcursion actRow (fun _ ↦ 5 / 10 ^ 8) (fun _ ↦ ((k : ℝ) / 100).toNNReal) (1 / 100)
  let good := {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∩ tubeᶜ ∩ ⋂ k ∈ Finset.range cellCount, (cell k)ᶜ
  have hτ0 := isStoppingTime_const B.filtration (0 : ℝ≥0)
  have hhor0 : ∀ᵐ ω ∂B.μ, (0 : ℝ≥0) + H ≤ (E).horizon :=
    Eventually.of_forall (fun _ ↦ by change (0 : ℝ≥0) + H ≤ H; simp)
  have htube_m := (E).ownExcursion_measurable (constantNoise amplitude) relValRow
    (fun _ ↦ 1 / 20000) hτ0 H hhor0
  have hcell_hor (k : ℕ) (hk : k < cellCount) :
      ∀ᵐ ω ∂B.μ, ((k : ℝ) / 100).toNNReal + 1 / 100 ≤ (E).horizon := by
    refine Eventually.of_forall (fun _ ↦ ?_)
    change ((k : ℝ) / 100).toNNReal + 1 / 100 ≤ H
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), hH]
    have : (k : ℝ) + 1 ≤ 1401830 := by exact_mod_cast hk
    linarith
  have hcell_m (k : ℕ) (hk : k < cellCount) := (E).ownExcursion_measurable (constantNoise amplitude) actRow
    (fun _ ↦ 5 / 10 ^ 8) (isStoppingTime_const B.filtration ((k : ℝ) / 100).toNNReal) (1 / 100)
    (hcell_hor k hk)
  have hgood : MeasurableSet good := by
    refine (((B.filtration.le 0) _
      (physicalBrownian_good_measurable (E).own.data.toPhysicalNoiseData)).inter htube_m.compl).inter ?_
    exact Finset.measurableSet_biInter _ (fun k hk ↦ (hcell_m k (Finset.mem_range.mp hk)).compl)
  have hgae : ∀ᵐ ω ∂B.μ, (E).own.data.toPhysicalNoiseData.Good ω :=
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData
  have hsub : goodᶜ ⊆ {ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ ∪ tube ∪
      ⋃ k ∈ Finset.range cellCount, cell k := by
    intro ω hω
    by_contra hn
    apply hω
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_or, not_not,
      not_exists] at hn
    refine ⟨⟨hn.1.1, hn.1.2⟩, ?_⟩
    simp only [mem_iInter, mem_compl_iff]
    exact fun k hk ↦ hn.2 k hk
  have hgood0 : B.μ.real {ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ = 0 := by
    have h0 : B.μ {ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ = 0 := by
      rw [Set.compl_ofPred]; exact ae_iff.mp hgae
    rw [measureReal_def, h0]; rfl
  have hpt := (E).ownExcursion_probability (constantNoise amplitude) relValRow
    (fun _ ↦ 1 / 20000) (fun _ ↦ by norm_num) hτ0 H (by rw [← NNReal.coe_pos, hH]; norm_num) hhor0
  rw [relVal_bill _ amplitude_pos H, hH] at hpt
  have hpc (k : ℕ) (hk : k ∈ Finset.range cellCount) := (E).ownExcursion_probability (constantNoise amplitude) actRow
    (fun _ ↦ 5 / 10 ^ 8) (fun _ ↦ by norm_num)
    (isStoppingTime_const B.filtration ((k : ℝ) / 100).toNNReal) (1 / 100) (by norm_num)
    (hcell_hor k (Finset.mem_range.mp hk))
  refine ⟨good, hgood, ?_, fun ω hω ↦ ?_⟩
  · refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    refine add_le_add ((measureReal_union_le _ _).trans ?_) ?_
    · rw [hgood0, zero_add]; exact hpt
    · refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ k ∈ Finset.range cellCount, B.μ.real (cell k)
          ≤ ∑ _k ∈ Finset.range cellCount,
              12 * Real.exp (-((5 / 10 ^ 8 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (1 / 100)))) :=
            Finset.sum_le_sum fun k hk ↦ by
              have := hpc k hk
              rw [act_bill _ amplitude_pos] at this
              refine this.trans_eq ?_
              norm_num
        _ = _ := by simp
  · obtain ⟨⟨hg, ht⟩, hc⟩ := hω
    simp only [mem_iInter, mem_compl_iff] at hc
    refine ⟨hg, fun r hr d ↦ ?_, fun k hk r hr i ↦ ?_⟩
    · have hh := (E).driver_of_no_excursion relValRow (fun _ ↦ 1 / 20000) hg ht
        (τ := fun _ ↦ 0) (h := H) (r := r) (by simp only [NNReal.coe_zero, zero_add]; exact hr) d
      simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hh
    · have hcell := hc k (Finset.mem_range.mpr hk)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / 100 := by positivity
      have hh := (E).driver_of_no_excursion actRow (fun _ ↦ 5 / 10 ^ 8) hg hcell
        (τ := fun _ ↦ ((k : ℝ) / 100).toNNReal) (h := 1 / 100) (r := r)
        (by
          refine ⟨by rw [Real.coe_toNNReal _ hk0]; exact hr.1, ?_⟩
          push_cast
          rw [Real.coe_toNNReal _ hk0]
          linarith [hr.2]) i
      exact hh

end
end MindFormal.A705SupportPrograms.Shared
